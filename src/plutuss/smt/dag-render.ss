;;; Sharing-aware SMT-LIB renderer.
;;;
;;; Repeated compound nodes are recovered through Scheme object identity and
;;; emitted once through nested SMT `let` bindings.  This is an operational
;;; rendering optimization only; the checked structural expression is not
;;; rewritten.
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

  (define (render-shared identifiers references may-reference? expression)
    (if (and may-reference? (should-bind? references expression))
        (let ((name (hashtable-ref identifiers expression #f)))
          (if name name (smt-render-expr expression)))
        (case (smt-expr-tag expression)
          ((app)
           (let ((name (vector-ref expression 1))
                 (arguments (vector-ref expression 2)))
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

  (define (fresh-name used-names next)
    (let loop ((identifier next))
      (let ((bare (string-append "moist.dag." (number->string identifier)))
            (quoted
             (string-append "|moist.dag." (number->string identifier) "|")))
        (if (or (hashtable-ref used-names bare #f)
                (hashtable-ref used-names quoted #f))
            (loop (+ identifier 1))
            (begin
              (hashtable-set! used-names quoted #t)
              (values quoted (+ identifier 1)))))))

  ;; A binding is (name . rendered-rhs).
  (define (build-bindings root references used-names)
    (let ((identifiers (make-eq-hashtable)))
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
                                             expression)))
                         (hashtable-set! identifiers expression name)
                         (loop rest next-name
                               (cons (cons name right-hand-side)
                                     reverse-bindings))))))))))))

  (define (smt-render-expr-dag-result expression)
    (let-values (((references used-names) (scan expression)))
      (let-values (((identifiers bindings)
                    (build-bindings expression references used-names)))
        (let ((output (open-output-string)))
          (for-each
           (lambda (binding)
             (put-string output "(let ((")
             (put-string output (car binding))
             (put-char output #\space)
             (put-string output (cdr binding))
             (put-string output ")) "))
           bindings)
          (put-string output
                      (render-shared identifiers references #f expression))
          (for-each (lambda (_) (put-char output #\))) bindings)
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
