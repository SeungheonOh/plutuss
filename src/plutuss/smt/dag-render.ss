;;; Sharing-aware SMT-LIB renderer.
;;;
;;; Repeated compound nodes are recovered through Scheme object identity and
;;; emitted once through dependency-layered SMT `let` bindings.  This is an
;;; operational rendering optimization only; the checked structural
;;; expression is not rewritten.
(library (plutuss smt dag-render)
  (export
   smt-dag-render-result? smt-dag-render-text smt-dag-render-bindings
   smt-render-expr-dag-result smt-render-expr-dag
   smt-render-command-dag smt-render-script-dag)
  (import (chezscheme) (plutuss smt syntax))

  (define-record-type
    (smt-dag-render-result make-smt-dag-render-result smt-dag-render-result?)
    (fields
     (immutable text smt-dag-render-text)
     (immutable bindings smt-dag-render-bindings)))

  (define (compound? expression)
    (case (smt-expr-tag expression)
      ((app) (pair? (vector-ref expression 2)))
      ((ite) #t)
      (else #f)))
  (define (children expression)
    (case (smt-expr-tag expression)
      ((app) (vector-ref expression 2))
      ((ite) (list (vector-ref expression 1)
                   (vector-ref expression 2)
                   (vector-ref expression 3)))
      (else '())))

  (define (scan root)
    (let ((seen (make-eq-hashtable))
          (references (make-eq-hashtable))
          (used-names (make-hashtable string-hash string=?)))
      (let loop ((work (list root)))
        (if (null? work)
            (values references used-names)
            (let* ((expression (car work))
                   (count (hashtable-ref references expression 0)))
              (hashtable-set! references expression (+ count 1))
              (if (hashtable-ref seen expression #f)
                  (loop (cdr work))
                  (begin
                    (hashtable-set! seen expression #t)
                    (case (smt-expr-tag expression)
                      ((sym)
                       (hashtable-set! used-names
                                       (vector-ref expression 1) #t))
                      ((app)
                       (hashtable-set! used-names
                                       (vector-ref expression 1) #t))
                      (else (void)))
                    (loop (append (children expression) (cdr work))))))))))

  (define (should-bind? references expression)
    (and (compound? expression)
         (> (hashtable-ref references expression 0) 1)))

  (define (join-space strings)
    (if (null? strings) ""
        (fold-left (lambda (result item)
                     (string-append result " " item))
                   (car strings) (cdr strings))))

  ;; SMT-LIB Boolean conjunction/disjunction are variadic.  The compiler IR
  ;; deliberately keeps them binary for local simplification, but preserving
  ;; an unshared binary ladder in text only adds parser nodes and parentheses.
  ;; Stop at a shared child so this rendering-only flattening never duplicates
  ;; a DAG node or changes its let scope.
  (define (flatten-boolean-arguments name arguments references)
    (define (flatten argument)
      (if (and (eq? (smt-expr-tag argument) 'app)
               (string=? (vector-ref argument 1) name)
               (not (should-bind? references argument)))
          (apply append
                 (map flatten (vector-ref argument 2)))
          (list argument)))
    (if (or (string=? name "and") (string=? name "or"))
        (let ((seen (make-eq-hashtable)))
          (filter
           (lambda (argument)
             (if (hashtable-ref seen argument #f)
                 #f
                 (begin
                   (hashtable-set! seen argument #t)
                   #t)))
           (apply append (map flatten arguments))))
        arguments))

  (define (render-shared identifiers references may-reference? expression)
    (if (and may-reference? (should-bind? references expression))
        (let ((name (hashtable-ref identifiers expression #f)))
          (if name name (smt-render-expr expression)))
        (case (smt-expr-tag expression)
          ((app)
           (let ((name (vector-ref expression 1))
                 (arguments
                  (flatten-boolean-arguments
                   (vector-ref expression 1)
                   (vector-ref expression 2)
                   references)))
             (if (null? arguments) name
                 (string-append
                  "(" name " "
                  (join-space
                   (map (lambda (argument)
                          (render-shared identifiers references #t argument))
                        arguments))
                  ")"))))
          ((ite)
           (string-append
            "(ite "
            (render-shared identifiers references #t
                           (vector-ref expression 1)) " "
            (render-shared identifiers references #t
                           (vector-ref expression 2)) " "
            (render-shared identifiers references #t
                           (vector-ref expression 3)) ")"))
          (else (smt-render-expr expression)))))

  (define compact-name-digits
    "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")

  (define (compact-natural value)
    (let ((base (string-length compact-name-digits)))
      (let loop ((remaining value) (digits '()))
        (let* ((quotient (div remaining base))
               (remainder (mod remaining base))
               (next (cons (string-ref compact-name-digits remainder)
                           digits)))
          (if (= quotient 0)
              (list->string next)
              (loop quotient next))))))

  (define (fresh-name used-names next)
    (let loop ((identifier next))
      ;; `$` is a legal SMT-LIB simple-symbol initial character, so `$` plus a
      ;; base-62 counter needs no quoting.  Large generated queries reference
      ;; these names millions of times; keeping the old `|moist.dag.N|` debug
      ;; prefix dominated their serialized size.
      (let ((name (string-append "$" (compact-natural identifier))))
        (if (hashtable-ref used-names name #f)
            (loop (+ identifier 1))
            (begin
              (hashtable-set! used-names name #t)
              (values name (+ identifier 1)))))))

  ;; The right-hand side renderer stops at every shared descendant, so its
  ;; dependency level is one greater than the maximum level of those
  ;; descendants.  Unshared nodes are transparent here, just as they are in
  ;; `render-shared`.
  (define (binding-dependency-level expression identifiers levels references)
    (let loop ((work (children expression)) (maximum -1))
      (if (null? work)
          (+ maximum 1)
          (let ((child (car work)) (rest (cdr work)))
            (if (should-bind? references child)
                (let ((identifier
                       (hashtable-ref identifiers child #f))
                      (level (hashtable-ref levels child #f)))
                  ;; Children are finished before their parent.  Treat a
                  ;; missing entry as an internal renderer invariant failure,
                  ;; rather than silently producing an out-of-scope SMT name.
                  (unless (and identifier (integer? level) (>= level 0))
                    (assertion-violation
                     'binding-dependency-level
                     "shared descendant was not rendered before its parent"
                     child))
                  (loop rest (max maximum level)))
                (loop (append (children child) rest) maximum))))))

  ;; A binding is #(name rendered-rhs dependency-level).
  (define (build-bindings root references used-names)
    (let ((identifiers (make-eq-hashtable))
          (levels (make-eq-hashtable)))
      (let loop ((work (list (vector 'visit root)))
                 (next 0) (reverse-bindings '()))
        (if (null? work)
            (values identifiers (reverse reverse-bindings))
            (let* ((item (car work))
                   (kind (vector-ref item 0))
                   (expression (vector-ref item 1))
                   (rest (cdr work)))
              (case kind
                ((visit)
                 (cond
                  ((not (compound? expression))
                   (loop rest next reverse-bindings))
                  ((hashtable-ref identifiers expression #f)
                   (loop rest next reverse-bindings))
                  ((not (should-bind? references expression))
                   (loop
                    (append
                     (map (lambda (child) (vector 'visit child))
                          (children expression))
                     rest)
                    next reverse-bindings))
                  (else
                   (loop
                    (append
                     (map (lambda (child) (vector 'visit child))
                          (children expression))
                     (cons (vector 'finish expression) rest))
                    next reverse-bindings))))
                ((finish)
                 (if (hashtable-ref identifiers expression #f)
                     (loop rest next reverse-bindings)
                     (let-values (((name next-name)
                                   (fresh-name used-names next)))
                       (let ((right-hand-side
                              (render-shared identifiers references #f
                                             expression))
                             (level
                              (binding-dependency-level
                               expression identifiers levels references)))
                         (hashtable-set! identifiers expression name)
                         (hashtable-set! levels expression level)
                         (loop rest next-name
                               (cons (vector name right-hand-side level)
                                     reverse-bindings))))))))))))

  ;; SMT-LIB `let` bindings in one binder list are simultaneous: a right-hand
  ;; side cannot refer to a sibling.  Bindings with the same dependency level
  ;; are therefore precisely the ones that are safe to put in one list.  The
  ;; old renderer used one nested `let` per binding, even when thousands were
  ;; independent, which added substantial parser-only syntax to large CEK
  ;; queries.
  (define (bindings-by-level bindings)
    (if (null? bindings)
        '()
        (let* ((maximum
                (fold-left
                 (lambda (result binding)
                   (max result (vector-ref binding 2)))
                 0 bindings))
               (buckets (make-vector (+ maximum 1) '())))
          (for-each
           (lambda (binding)
             (let ((level (vector-ref binding 2)))
               (vector-set!
                buckets level (cons binding (vector-ref buckets level)))))
           bindings)
          (map reverse (vector->list buckets)))))

  (define (render-binding-group output bindings)
    (put-string output "(let (")
    (let loop ((remaining bindings) (first? #t))
      (unless (null? remaining)
        (unless first? (put-char output #\space))
        (let ((binding (car remaining)))
          (put-char output #\()
          (put-string output (vector-ref binding 0))
          (put-char output #\space)
          (put-string output (vector-ref binding 1))
          (put-char output #\)))
        (loop (cdr remaining) #f)))
    (put-string output ") "))

  (define (smt-render-expr-dag-result expression)
    (let-values (((references used-names) (scan expression)))
      (let-values (((identifiers bindings)
                    (build-bindings expression references used-names)))
        (let ((output (open-output-string))
              (groups (bindings-by-level bindings)))
          (for-each
           (lambda (group) (render-binding-group output group)) groups)
          (put-string output
                      (render-shared identifiers references #f expression))
          (for-each (lambda (_) (put-char output #\))) groups)
          (make-smt-dag-render-result
           (get-output-string output) (length bindings))))))

  (define (smt-render-expr-dag expression)
    (smt-dag-render-text (smt-render-expr-dag-result expression)))

  (define (smt-render-command-dag command)
    (case (smt-command-tag command)
      ((define-fun)
       ;; Production prelude definitions are structural forms; this case is
       ;; retained for the open/reference syntax API.
       (let ((name (vector-ref command 1))
             (arguments (vector-ref command 2))
             (sort (vector-ref command 3))
             (body (vector-ref command 4)))
         (define (render-binder binder)
           (string-append "(" (car binder) " "
                          (smt-sort-render (cdr binder)) ")"))
         (string-append
          "(define-fun " name " (" (join-space (map render-binder arguments))
          ") " (smt-sort-render sort) " " (smt-render-expr-dag body) ")")))
      ((define-funs-rec)
       (let ((declarations (smt-command-recursive-declarations command))
             (bodies (smt-command-recursive-bodies command)))
         (define (render-binder binder)
           (string-append "(" (car binder) " "
                          (smt-sort-render (cdr binder)) ")"))
         (define (render-declaration declaration)
           (string-append
            "(" (smt-recursive-declaration-name declaration) " ("
            (join-space
             (map render-binder
                  (smt-recursive-declaration-arguments declaration)))
            ") "
            (smt-sort-render (smt-recursive-declaration-sort declaration))
            ")"))
         (string-append
          "(define-funs-rec ("
          (join-space (map render-declaration declarations))
          ;; Do not hoist a recursive call out of the `ite` branch that makes
          ;; structural progress.  Global DAG lets are logically equivalent,
          ;; but Z3's recursive-function unfolding sees the hoisted call even
          ;; on the base case and can diverge during iterative deepening.
          ") (" (join-space (map smt-render-expr bodies)) "))")))
      ((assert)
       (string-append "(assert "
                      (smt-render-expr-dag (vector-ref command 1)) ")"))
      ((get-value)
       (string-append
        "(get-value ("
        (join-space (map smt-render-expr-dag (vector-ref command 1))) "))"))
      (else (smt-render-command command))))

  (define (smt-render-script-dag script)
    (string-append
     (if (null? (smt-script-commands script)) ""
         (fold-left
          (lambda (result command)
            (string-append result "\n" (smt-render-command-dag command)))
          (smt-render-command-dag (car (smt-script-commands script)))
          (cdr (smt-script-commands script))))
     "\n"))
)
