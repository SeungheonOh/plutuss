;;; (plutuss refine) -- refinement checking over UPLC predicates.
;;;
;;; Predicates are ordinary UPLC terms.  A predicate holds only when symbolic
;;; evaluation succeeds with Bool true; Bool false, UPLC error, timeout, and
;;; non-Bool success are all refinement violations.
(library (plutuss refine)
  (export
   ;; registries and syntax
   current-refinement-fuel clear-refinements!
   define-upred define/refined define-refined define/refined-rec
   refined-call recur verify/refine
   uplc define-uplc-syntax
   lam con builtin constr I B List Map Constr
   integer bytestring bool unit data pair
   register-upred! register-upred-structural! lookup-upred upred?
   register-refined! register-refined-rec! lookup-refined refined-function?
   refined-function-term refined-function-inline-term refined-function-body
   refined-may-fail? refined-fails-when
   ;; predicate evaluation
   eval-predicate eval-predicate-call
   predicate-true-cond predicate-false-cond predicate-error-cond
   predicate-timeout-cond predicate-non-bool-cond predicate-violation-cond
   ;; verification
   check-refinement verify-refined-function
   refinement-verification? refinement-verification-name refinement-verification-ok?
   refinement-verification-obligations refinement-verification-compiled
   refinement-obligation? refinement-obligation-name refinement-obligation-kind
   refinement-obligation-expected refinement-obligation-actual
   refinement-obligation-ok? refinement-obligation-smtlib
   refinement-report display-refinement-report
   ;; utility exposed for advanced callers
   term->debruijn/free normalize-refinement-spec normalize-return-spec)
  (import (chezscheme)
          (plutuss base)
          (plutuss dsl core)
          (plutuss smt)
          (plutuss compile))

  (define current-refinement-fuel (make-parameter 5000))

  (define upreds (make-eq-hashtable))
  (define refined-functions (make-eq-hashtable))
  (define verification-cache (make-eq-hashtable))
  (define upred-body-cache (make-eq-hashtable))
  (define upred-proof-body-cache (make-eq-hashtable))

  (define (clear-refinements!)
    (hashtable-clear! upreds)
    (hashtable-clear! refined-functions)
    (hashtable-clear! verification-cache)
    (hashtable-clear! upred-body-cache)
    (hashtable-clear! upred-proof-body-cache))

  ;;; ---- small helpers ----------------------------------------------------
  (define (filter-map f xs)
    (let loop ((xs xs) (acc '()))
      (cond ((null? xs) (reverse acc))
            ((f (car xs)) => (lambda (v) (loop (cdr xs) (cons v acc))))
            (else (loop (cdr xs) acc)))))
  (define (append-map f xs) (apply append (map f xs)))
  (define (string-join xs sep)
    (cond ((null? xs) "")
          ((null? (cdr xs)) (car xs))
          (else
           (let ((out (open-output-string)))
             (put-string out (car xs))
             (for-each (lambda (x) (put-string out sep) (put-string out x)) (cdr xs))
             (get-output-string out)))))
  (define (->symbol x who)
    (cond ((symbol? x) x)
          ((string? x) (string->symbol x))
          (else (error who "expected a symbol/string name" x))))
  (define (name->string x)
    (cond ((symbol? x) (symbol->string x))
          ((string? x) x)
          (else (error 'name->string "expected symbol/string" x))))
  (define (where-marker? x)
    (and (symbol? x) (string=? (symbol->string x) "where")))
  (define (may-fail-marker? x)
    (and (symbol? x) (string=? (symbol->string x) "may-fail")))
  (define (fails-when-marker? x)
    (and (symbol? x) (string=? (symbol->string x) "fails-when")))
  (define (fuel-marker? x)
    (and (symbol? x) (string=? (symbol->string x) "fuel")))
  (define (decreases-marker? x)
    (and (symbol? x) (string=? (symbol->string x) "decreases")))
  (define (fuel-arg maybe)
    (if (null? maybe) (current-refinement-fuel) (car maybe)))

  ;;; ---- named/free variable conversion ----------------------------------
  ;; Like frontend:name->debruijn, but starts with a caller-supplied free scope.
  ;; Scope order matches the symbolic compiler environment: first name is Var 1.
  (define (term->debruijn/free free-names term)
    (define initial-scope (map name->string free-names))
    (define (index-of name scope)
      (let loop ((s scope) (i 1))
        (cond ((null? s) #f)
              ((string=? (car s) name) i)
              (else (loop (cdr s) (fx+ i 1))))))
    (define (conv t scope)
      (case (vector-ref t 0)
        ((var)
         (let ((v (vector-ref t 1)))
           (cond ((integer? v) t)
                 ((string? v)
                  (let ((idx (index-of v scope)))
                    (unless idx (eval-failure (string-append "free variable: " v)))
                    (vector 'var idx)))
                 (else (error 'term->debruijn/free "bad variable" t)))))
        ((lam)
         (let ((nm (vector-ref t 1)))
           (vector 'lam nm (conv (vector-ref t 2) (cons nm scope)))))
        ((app) (vector 'app (conv (vector-ref t 1) scope) (conv (vector-ref t 2) scope)))
        ((delay) (vector 'delay (conv (vector-ref t 1) scope)))
        ((force) (vector 'force (conv (vector-ref t 1) scope)))
        ((con builtin uerror) t)
        ((case) (vector 'case (conv (vector-ref t 1) scope)
                        (map (lambda (b) (conv b scope)) (vector-ref t 2))))
        ((constr) (vector 'constr (vector-ref t 1)
                          (map (lambda (f) (conv f scope)) (vector-ref t 2))))
        ((assumption-call)
         (make-assumption-call (vector-ref t 1)
                               (vector-ref t 2)
                               (vector-ref t 3)
                               (map (lambda (a) (conv a scope)) (vector-ref t 4))))
        (else (error 'term->debruijn/free "bad node" t))))
    (conv term initial-scope))

  (define (wrap-named-lams names body)
    (let loop ((names (reverse names)) (body body))
      (if (null? names)
          body
          (loop (cdr names) (vector 'lam (name->string (car names)) body)))))

  ;;; ---- specs ------------------------------------------------------------
  (define (make-rspec name kind preds) (vector 'rspec name kind preds))
  (define (rspec-name s)  (vector-ref s 1))
  (define (rspec-kind s)  (vector-ref s 2))
  (define (rspec-preds s) (vector-ref s 3))

  (define (normalize-pred-call p)
    (unless (and (pair? p) (symbol? (car p)))
      (error 'normalize-pred-call "predicate call must be (name arg ...)" p))
    p)

  (define (parse-pred-rest rest)
    (let loop ((xs rest) (acc '()))
      (cond
       ((null? xs) (reverse acc))
       ((where-marker? (car xs))
        (when (null? (cdr xs)) (error 'normalize-refinement-spec "missing predicate after #:where"))
        (loop (cddr xs) (cons (normalize-pred-call (cadr xs)) acc)))
       ((pair? (car xs))
        (loop (cdr xs) (cons (normalize-pred-call (car xs)) acc)))
       (else (error 'normalize-refinement-spec "expected #:where or predicate call" (car xs))))))

  (define (normalize-refinement-spec spec)
    (unless (and (pair? spec) (pair? (cdr spec)))
      (error 'normalize-refinement-spec "expected (name kind ...)" spec))
    (make-rspec (->symbol (car spec) 'normalize-refinement-spec)
                (cadr spec)
                (parse-pred-rest (cddr spec))))

  (define normalize-return-spec normalize-refinement-spec)
  (define (normalize-specs specs) (map normalize-refinement-spec specs))
  (define (spec-names specs) (map rspec-name specs))
  (define (find-spec specs name)
    (find (lambda (spec) (eq? (rspec-name spec) name)) specs))
  (define (spec-inputs specs)
    (map (lambda (s) (cons (symbol->string (rspec-name s)) (rspec-kind s))) specs))

  ;;; ---- records ----------------------------------------------------------
  (define (make-upred name args body fuel decreases)
    (vector 'upred name args body fuel decreases))
  (define (upred? x) (and (vector? x) (eq? (vector-ref x 0) 'upred)))
  (define (upred-name p)       (vector-ref p 1))
  (define (upred-args p)       (vector-ref p 2))
  (define (upred-body p)       (vector-ref p 3))
  (define (upred-fuel p)       (vector-ref p 4))
  (define (upred-decreases p)  (vector-ref p 5))
  (define (register-upred! name arg-specs body . maybe-fuel)
    (let* ((nm (->symbol name 'register-upred!))
           (args (normalize-specs arg-specs))
           (fuel (fuel-arg maybe-fuel))
           (p (make-upred nm args body fuel #f)))
      (hashtable-set! upreds nm p)
      (hashtable-clear! verification-cache)
      ;; A newly registered predicate may satisfy a forward reference in any
      ;; previously registered predicate body.
      (hashtable-clear! upred-body-cache)
      (hashtable-clear! upred-proof-body-cache)
      p))

  (define (register-upred-structural! name arg-specs body decreases . maybe-fuel)
    (let* ((nm (->symbol name 'register-upred-structural!))
           (args (normalize-specs arg-specs))
           (dec (->symbol decreases 'register-upred-structural!))
           (fuel (fuel-arg maybe-fuel)))
      (unless (find-spec args dec)
        (error 'register-upred-structural!
               "decreasing argument is not a predicate argument" dec))
      (unless (eq? (rspec-kind (find-spec args dec)) 'list)
        (error 'register-upred-structural!
               "structural predicate decrease currently requires a list argument"
               dec))
      (let ((p (make-upred nm args body fuel dec)))
        (hashtable-set! upreds nm p)
        (hashtable-clear! verification-cache)
        (hashtable-clear! upred-body-cache)
        (hashtable-clear! upred-proof-body-cache)
        (validate-structural-upred! p)
        p)))

  (define (lookup-upred name)
    (let ((p (hashtable-ref upreds (->symbol name 'lookup-upred) #f)))
      (unless p (error 'lookup-upred "unknown refinement predicate" name))
      p))

  (define (lookup-upred/maybe name)
    (and (or (symbol? name) (string? name))
         (hashtable-ref upreds (->symbol name 'lookup-upred/maybe) #f)))

  (define (origin-ref origins name)
    (let ((p (and (string? name) (assoc name origins))))
      (and p (cdr p))))

  (define (origin-remove origins name)
    (filter (lambda (p) (not (and (string? name) (string=? (car p) name)))) origins))

  (define (origin-set origins name depth)
    (cons (cons name depth) (origin-remove origins name)))

  (define (simple-var-name term)
    (and (vector? term)
         (= (vector-length term) 2)
         (eq? (vector-ref term 0) 'var)
         (string? (vector-ref term 1))
         (vector-ref term 1)))

  (define (list-cons-branch-info branch)
    (and (vector? branch)
         (= (vector-length branch) 3)
         (eq? (vector-ref branch 0) 'lam)
         (let ((inner (vector-ref branch 2)))
           (and (vector? inner)
                (= (vector-length inner) 3)
                (eq? (vector-ref inner 0) 'lam)
                (list (vector-ref branch 1)
                      (vector-ref inner 1)
                      (vector-ref inner 2))))))

  (define (structural-call-smaller? measure-index call-args origins)
    (and (< measure-index (length call-args))
         (let* ((arg (list-ref call-args measure-index))
                (name (simple-var-name arg))
                (depth (and name (origin-ref origins name))))
           (and depth (> depth 0)))))

  (define (split-upred-call term)
    (let loop ((head term) (args '()))
      (if (and (vector? head)
               (> (vector-length head) 0)
               (eq? (vector-ref head 0) 'app))
          (loop (vector-ref head 1) (cons (vector-ref head 2) args))
          (values head args))))

  (define (validate-structural-upred! pred)
    (let* ((measure (upred-decreases pred))
           (names (spec-names (upred-args pred)))
           (measure-index
            (let loop ((xs names) (i 0))
              (cond ((null? xs) (error 'validate-structural-upred!
                                       "missing decreasing argument" measure))
                    ((eq? (car xs) measure) i)
                    (else (loop (cdr xs) (+ i 1)))))))
      (letrec
          ((walk
            (lambda (term origins)
              (call-with-values
               (lambda () (split-upred-call term))
               (lambda (head call-args)
                 (let ((head-name (simple-var-name head)))
                   (if (and head-name
                            (string=? head-name
                                      (symbol->string (upred-name pred))))
                       (begin
                         (unless (= (length call-args) (length names))
                           (error 'validate-structural-upred!
                                  "recursive predicate call has wrong arity"
                                  (upred-name pred)))
                         (unless (structural-call-smaller?
                                  measure-index call-args origins)
                           (error 'validate-structural-upred!
                                  "recursive predicate call is not on a structural tail"
                                  (upred-name pred) measure))
                         (for-each (lambda (arg) (walk arg origins)) call-args))
                       (case (vector-ref term 0)
                         ((var con builtin uerror) (void))
                         ((lam)
                          (walk (vector-ref term 2)
                                (origin-remove origins (vector-ref term 1))))
                         ((app)
                          (walk (vector-ref term 1) origins)
                          (walk (vector-ref term 2) origins))
                         ((delay force) (walk (vector-ref term 1) origins))
                         ((constr)
                          (for-each (lambda (x) (walk x origins))
                                    (vector-ref term 2)))
                         ((case)
                          (let* ((scrut (vector-ref term 1))
                                 (alts (vector-ref term 2))
                                 (scrut-name (simple-var-name scrut))
                                 (depth (and scrut-name
                                             (origin-ref origins scrut-name))))
                            (walk scrut origins)
                            (let loop ((as alts) (i 0))
                              (unless (null? as)
                                (let ((info
                                       (and (= i 0) depth
                                            (list-cons-branch-info (car as)))))
                                  (if info
                                      (let* ((head-binder (car info))
                                             (tail-binder (cadr info))
                                             (body (caddr info))
                                             (inner-origins
                                              (origin-set
                                               (origin-remove origins head-binder)
                                               tail-binder (+ depth 1))))
                                        (walk body inner-origins))
                                      (walk (car as) origins)))
                                (loop (cdr as) (+ i 1))))))
                         ((assumption-call)
                          (for-each (lambda (x) (walk x origins))
                                    (vector-ref term 4)))
                         (else
                          (error 'validate-structural-upred!
                                 "bad UPLC node" term))))))))))
        (walk (upred-body pred)
              (list (cons (symbol->string measure) 0))))))

  ;;; ---- recursive predicate calls -----------------------------------------
  ;; Predicate bodies are named UPLC ASTs.  A free, fully-applied identifier
  ;; that names a registered predicate is a predicate call; arguments and UPLC
  ;; lambda binders shadow registry names.  Calls are lowered to compiler-only
  ;; assumption-call nodes whose handlers evaluate the callee with the symbolic
  ;; evaluator's remaining fuel.  This supports self and mutual recursion while
  ;; retaining the ordinary predicate semantics (argument kind checks and
  ;; false/error/timeout/non-Bool outcomes).
  (define (bound-upred-name? name bound)
    (and (string? name)
         (exists (lambda (b) (and (string? b) (string=? name b))) bound)))

  (define (make-upred-call-handler pred)
    (lambda (args ignored-result ignored-fresh-input)
      (let ((fuel (current-assumption-fuel)))
        (unless fuel
          (error 'recursive-predicate
                 "predicate call evaluated outside symbolic compilation"
                 (upred-name pred)))
        (eval-predicate pred args fuel))))

  (define (make-upred-atomic-handler pred)
    (lambda (args ignored-result ignored-fresh-input)
      (eval-predicate-proof-atom pred args)))

  (define (lower-upred-calls owner body . maybe-mode)
    (define mode (if (null? maybe-mode) 'evaluate (car maybe-mode)))
    (define initial-bound (map name->string (spec-names (upred-args owner))))
    (define (walk term bound)
      (call-with-values
       (lambda () (split-upred-call term))
       (lambda (head call-args)
         (let* ((head-var
                 (and (vector? head)
                      (= (vector-length head) 2)
                      (eq? (vector-ref head 0) 'var)
                      (vector-ref head 1)))
                (callee
                 (and (string? head-var)
                      (not (bound-upred-name? head-var bound))
                      (lookup-upred/maybe head-var))))
           (if callee
               (let ((expected (length (upred-args callee)))
                     (actual (length call-args)))
                 (unless (= expected actual)
                   (error 'lower-upred-calls
                          "predicate calls must be fully applied"
                          (upred-name callee) expected actual))
                 ;; The handler returns the predicate's actual Bool outcomes,
                 ;; so no fresh summary result is needed.
                 (make-assumption-call
                  (string-append "$predicate." (symbol->string (upred-name callee)))
                  #f
                  (if (and (eq? mode 'atomic) (upred-decreases callee))
                      (make-upred-atomic-handler callee)
                      (make-upred-call-handler callee))
                  (map (lambda (arg) (walk arg bound)) call-args)))
               (case (vector-ref term 0)
                 ((var con builtin uerror) term)
                 ((lam)
                  (let ((binder (vector-ref term 1)))
                    (vector 'lam binder
                            (walk (vector-ref term 2) (cons binder bound)))))
                 ((app) (vector 'app (walk (vector-ref term 1) bound)
                                (walk (vector-ref term 2) bound)))
                 ((delay) (vector 'delay (walk (vector-ref term 1) bound)))
                 ((force) (vector 'force (walk (vector-ref term 1) bound)))
                 ((case) (vector 'case (walk (vector-ref term 1) bound)
                                 (map (lambda (branch) (walk branch bound))
                                      (vector-ref term 2))))
                 ((constr) (vector 'constr (vector-ref term 1)
                                   (map (lambda (field) (walk field bound))
                                        (vector-ref term 2))))
                 ((assumption-call)
                  (make-assumption-call
                   (vector-ref term 1)
                   (vector-ref term 2)
                   (vector-ref term 3)
                   (map (lambda (arg) (walk arg bound)) (vector-ref term 4))))
                 (else (error 'lower-upred-calls "bad UPLC node" term))))))))
    (walk body initial-bound))

  (define (structural-upred-callees owner)
    (let ((found '())
          (initial-bound (map name->string (spec-names (upred-args owner)))))
      (define (record! callee)
        (when (and (upred-decreases callee)
                   (not (eq? callee owner))
                   (not (memq callee found)))
          (set! found (cons callee found))))
      (define (walk term bound)
        (call-with-values
         (lambda () (split-upred-call term))
         (lambda (head call-args)
           (let* ((head-name (simple-var-name head))
                  (callee
                   (and head-name
                        (not (bound-upred-name? head-name bound))
                        (lookup-upred/maybe head-name))))
             (if callee
                 (begin
                   (record! callee)
                   (for-each (lambda (arg) (walk arg bound)) call-args))
                 (case (vector-ref term 0)
                   ((var con builtin uerror) (void))
                   ((lam)
                    (let ((binder (vector-ref term 1)))
                      (walk (vector-ref term 2) (cons binder bound))))
                   ((app)
                    (walk (vector-ref term 1) bound)
                    (walk (vector-ref term 2) bound))
                   ((delay force) (walk (vector-ref term 1) bound))
                   ((case)
                    (walk (vector-ref term 1) bound)
                    (for-each (lambda (branch) (walk branch bound))
                              (vector-ref term 2)))
                   ((constr)
                    (for-each (lambda (field) (walk field bound))
                              (vector-ref term 2)))
                   ((assumption-call)
                    (for-each (lambda (arg) (walk arg bound))
                              (vector-ref term 4)))
                   (else
                    (error 'structural-upred-callees "bad UPLC node" term))))))))
      (walk (upred-body owner) initial-bound)
      found))

  (define (validate-structural-upred-dependencies! root)
    ;; Self recursion is checked by validate-structural-upred!.  Helper
    ;; predicates may form a dependency DAG, but mutually recursive structural
    ;; groups are rejected until a joint termination checker is available.
    (let ((done '()))
      (define (visit pred path)
        (unless (memq pred done)
          (for-each
           (lambda (callee)
             (when (memq callee path)
               (error 'structural-predicate
                      "mutually recursive structural predicates are unsupported"
                      (upred-name pred) (upred-name callee)))
             (visit callee (cons callee path)))
           (structural-upred-callees pred))
          (set! done (cons pred done))))
      (visit root (list root))))

  (define (upred-body-db p)
    (or (hashtable-ref upred-body-cache p #f)
        (let ((body-db
               (term->debruijn/free (spec-names (upred-args p))
                                    (lower-upred-calls p (upred-body p)))))
          (hashtable-set! upred-body-cache p body-db)
          body-db)))

  (define (upred-proof-body-db p)
    (or (hashtable-ref upred-proof-body-cache p #f)
        (let ((ignored
               (and (upred-decreases p)
                    (validate-structural-upred-dependencies! p)))
              (body-db
               (term->debruijn/free
                (spec-names (upred-args p))
                (lower-upred-calls p (upred-body p) 'atomic))))
          (hashtable-set! upred-proof-body-cache p body-db)
          body-db)))

  (define (make-refined name inputs ret body fuel may-fail? fails-when decreases)
    (vector 'refined name inputs ret body fuel may-fail? fails-when decreases))
  (define (refined-function? x) (and (vector? x) (eq? (vector-ref x 0) 'refined)))
  (define (refined-name f)       (vector-ref f 1))
  (define (refined-inputs f)     (vector-ref f 2))
  (define (refined-return f)     (vector-ref f 3))
  (define (refined-function-body f) (vector-ref f 4))
  (define (refined-fuel f)       (vector-ref f 5))
  (define (refined-may-fail? f)  (vector-ref f 6))
  (define (refined-fails-when f) (vector-ref f 7))
  (define (refined-decreases f)  (vector-ref f 8))

  (define refined-marker-prefix "$plutuss.refined:")
  (define refined-zero-marker-prefix "$plutuss.refined-zero:")
  (define refined-value-marker-prefix "$plutuss.refined-value:")

  (define (refined-marker name)
    (string-append refined-marker-prefix (symbol->string name)))

  (define (refined-zero-marker name)
    (string-append refined-zero-marker-prefix (symbol->string name)))

  (define (refined-value-marker name)
    (string-append refined-value-marker-prefix (symbol->string name)))

  (define (apply-named fn args)
    (fold-left (lambda (f arg) (vector 'app f arg)) fn args))

  (define (replace-recur-with-self term self-name)
    (case (vector-ref term 0)
      ((recur)
       (apply-named
        (vector 'var self-name)
        (map (lambda (arg) (replace-recur-with-self arg self-name))
             (vector-ref term 1))))
      ((var con builtin uerror) term)
      ((lam)
       (vector 'lam (vector-ref term 1)
               (replace-recur-with-self (vector-ref term 2) self-name)))
      ((app)
       (vector 'app
               (replace-recur-with-self (vector-ref term 1) self-name)
               (replace-recur-with-self (vector-ref term 2) self-name)))
      ((delay force)
       (vector (vector-ref term 0)
               (replace-recur-with-self (vector-ref term 1) self-name)))
      ((case)
       (vector 'case
               (replace-recur-with-self (vector-ref term 1) self-name)
               (map (lambda (branch)
                      (replace-recur-with-self branch self-name))
                    (vector-ref term 2))))
      ((constr)
       (vector 'constr (vector-ref term 1)
               (map (lambda (field)
                      (replace-recur-with-self field self-name))
                    (vector-ref term 2))))
      ((assumption-call)
       (make-assumption-call
        (vector-ref term 1) (vector-ref term 2) (vector-ref term 3)
        (map (lambda (arg) (replace-recur-with-self arg self-name))
             (vector-ref term 4))))
      (else (error 'replace-recur-with-self "bad UPLC node" term))))

  (define (recursive-executable-term rf)
    (let* ((name (symbol->string (refined-name rf)))
           (arity (length (refined-inputs rf)))
           (self-name (string-append "$plutuss.self." name))
           (fix-name (string-append "$plutuss.fix." name))
           (helper-name (string-append "$plutuss.helper." name))
           (arg-names
            (let loop ((i 0) (acc '()))
              (if (= i arity)
                  (reverse acc)
                  (loop (+ i 1)
                        (cons (string-append "$plutuss.arg." (number->string i))
                              acc)))))
           (self-proxy
            (wrap-named-lams
             arg-names
             (apply-named
              (vector 'app (vector 'var helper-name) (vector 'var helper-name))
              (map (lambda (arg) (vector 'var arg)) arg-names))))
           (half
            (vector 'lam helper-name
                    (vector 'app (vector 'var fix-name) self-proxy)))
           (zfix (vector 'lam fix-name (vector 'app half half)))
           (function-body
            (vector 'lam self-name
                    (wrap-named-lams
                     (spec-names (refined-inputs rf))
                     (replace-recur-with-self
                      (refined-function-body rf) self-name)))))
      (vector 'app zfix function-body)))

  (define (refined-function-inline-term f)
    (let ((rf (if (refined-function? f) f (lookup-refined f))))
      (if (refined-decreases rf)
          (recursive-executable-term rf)
          (wrap-named-lams (spec-names (refined-inputs rf))
                           (refined-function-body rf)))))

  (define (rename-bound-variable term old new)
    (case (vector-ref term 0)
      ((var)
       (if (and (string? (vector-ref term 1))
                (string=? (vector-ref term 1) old))
           (vector 'var new)
           term))
      ((lam)
       (if (string=? (vector-ref term 1) old)
           term
           (vector 'lam (vector-ref term 1)
                   (rename-bound-variable (vector-ref term 2) old new))))
      ((app) (vector 'app
                     (rename-bound-variable (vector-ref term 1) old new)
                     (rename-bound-variable (vector-ref term 2) old new)))
      ((delay) (vector 'delay (rename-bound-variable (vector-ref term 1) old new)))
      ((force) (vector 'force (rename-bound-variable (vector-ref term 1) old new)))
      ((case) (vector 'case
                      (rename-bound-variable (vector-ref term 1) old new)
                      (map (lambda (b) (rename-bound-variable b old new))
                           (vector-ref term 2))))
      ((constr) (vector 'constr
                        (vector-ref term 1)
                        (map (lambda (field) (rename-bound-variable field old new))
                             (vector-ref term 2))))
      ((recur)
       (vector 'recur
               (map (lambda (arg) (rename-bound-variable arg old new))
                    (vector-ref term 1))))
      ((assumption-call)
       (make-assumption-call
        (vector-ref term 1) (vector-ref term 2) (vector-ref term 3)
        (map (lambda (arg) (rename-bound-variable arg old new))
             (vector-ref term 4))))
      ((con builtin uerror) term)
      (else (error 'rename-bound-variable "bad UPLC node" term))))

  (define (refined-function-term f)
    (let* ((rf (if (refined-function? f) f (lookup-refined f)))
           (names (spec-names (refined-inputs rf))))
      (cond
       ((refined-decreases rf)
        (let ((marker (refined-value-marker (refined-name rf))))
          (vector 'app
                  (vector 'lam marker (vector 'var marker))
                  (recursive-executable-term rf))))
       ((null? names)
          (let ((marker (refined-zero-marker (refined-name rf))))
            (vector 'app
                    (vector 'lam marker (refined-function-body rf))
                    (vector 'con (cons 'unit '())))))
       (else
        (let* ((original (name->string (car names)))
               (marker (refined-marker (refined-name rf)))
               (inner (wrap-named-lams (cdr names) (refined-function-body rf))))
          ;; Binder names disappear during de Bruijn conversion, so this
          ;; marker has no runtime or costing effect.
          (vector 'lam marker (rename-bound-variable inner original marker)))))))

  (define (parse-refined-options opts)
    (let loop ((xs opts) (may-fail? #f) (fails '()))
      (cond
       ((null? xs) (cons may-fail? (reverse fails)))
       ((may-fail-marker? (car xs))
        (loop (cdr xs) #t fails))
       ((fails-when-marker? (car xs))
        (when (null? (cdr xs)) (error 'register-refined! "missing predicate after #:fails-when"))
        (loop (cddr xs) may-fail? (cons (normalize-pred-call (cadr xs)) fails)))
       (else (error 'register-refined! "unknown refined-function option" (car xs))))))

  (define (parse-refined-extra maybe)
    (let loop ((xs maybe) (opts '()) (fuel (current-refinement-fuel)))
      (cond
       ((null? xs) (cons opts fuel))
       ((number? (car xs)) (loop (cdr xs) opts (car xs)))
       ((list? (car xs)) (loop (cdr xs) (append opts (car xs)) fuel))
       (else (error 'register-refined! "bad optional argument" (car xs))))))

  (define (register-refined! name input-specs return-spec body . maybe)
    (let* ((nm (->symbol name 'register-refined!))
           (inputs (normalize-specs input-specs))
           (ret (normalize-return-spec return-spec))
           (extra (parse-refined-extra maybe))
           (effect (parse-refined-options (car extra)))
           (fuel (cdr extra))
           (f (make-refined nm inputs ret body fuel (car effect) (cdr effect) #f)))
      (hashtable-set! refined-functions nm f)
      (hashtable-clear! verification-cache)
      f))

  (define (register-refined-rec! name input-specs return-spec body decreases . maybe)
    (let* ((nm (->symbol name 'register-refined-rec!))
           (inputs (normalize-specs input-specs))
           (ret (normalize-return-spec return-spec))
           (dec (->symbol decreases 'register-refined-rec!))
           (extra (parse-refined-extra maybe))
           (effect (parse-refined-options (car extra)))
           (fuel (cdr extra)))
      (unless (find-spec inputs dec)
        (error 'register-refined-rec!
               "decreasing argument is not a refined-function input" dec))
      (unless (eq? (rspec-kind (find-spec inputs dec)) 'list)
        (error 'register-refined-rec!
               "structural recursion currently requires a list argument"
               dec))
      (let ((f (make-refined nm inputs ret body fuel
                             (car effect) (cdr effect) dec)))
        (hashtable-set! refined-functions nm f)
        (hashtable-clear! verification-cache)
        f)))

  (define (lookup-refined name)
    (let ((f (hashtable-ref refined-functions (->symbol name 'lookup-refined) #f)))
      (unless f (error 'lookup-refined "unknown refined function" name))
      f))

  (define (lookup-refined/maybe name)
    (and (or (symbol? name) (string? name))
         (hashtable-ref refined-functions
                        (->symbol name 'lookup-refined/maybe) #f)))

  ;;; ---- macro front-end --------------------------------------------------
  (define-syntax define-upred
    (syntax-rules ()
      ((_ name ((arg kind) ...) first-option first-value second-option second-value body)
       (define name
         (cond
          ((and (fuel-marker? 'first-option)
                (decreases-marker? 'second-option))
           (register-upred-structural!
            'name '((arg kind) ...) (uplc body) 'second-value first-value))
          ((and (decreases-marker? 'first-option)
                (fuel-marker? 'second-option))
           (register-upred-structural!
            'name '((arg kind) ...) (uplc body) 'first-value second-value))
          (else
           (error 'define-upred
                  "expected one #:fuel and one #:decreases option")))))
      ((_ name ((arg kind) ...) option value body)
       (define name
         (cond
          ((fuel-marker? 'option)
           (register-upred! 'name '((arg kind) ...) (uplc body) value))
          ((decreases-marker? 'option)
           (register-upred-structural!
            'name '((arg kind) ...) (uplc body) 'value))
          (else (error 'define-upred "expected #:fuel or #:decreases" 'option)))))
      ((_ name ((arg kind) ...) body)
       (define name
         (register-upred! 'name '((arg kind) ...) (uplc body))))))

  (define-syntax define/refined
    (syntax-rules ()
      ((_ name (spec ...) returns ret opts ... body)
       (define name
         (register-refined! 'name '(spec ...) 'ret (uplc body) '(opts ...))))))

  (define-syntax define-refined
    (syntax-rules ()
      ((_ . rest) (define/refined . rest))))

  (define-syntax define/refined-rec
    (syntax-rules ()
      ((_ name (spec ...) decreases-option decreases returns ret opts ... body)
       (define name
         (begin
           (unless (decreases-marker? 'decreases-option)
             (error 'define/refined-rec "expected #:decreases" 'decreases-option))
           (register-refined-rec!
            'name '(spec ...) 'ret (uplc body) 'decreases '(opts ...)))))))

  (%define-uplc-transformer recur
    (lambda (stx)
      (syntax-case stx ()
        ((_ arg ...)
         #'(vector 'recur (list (uplc arg) ...))))))

  (%define-uplc-transformer refined-call
    (lambda (stx)
      (define (option=? id expected)
        (let ((datum (syntax->datum id)))
          (and (symbol? datum)
               (string=? (symbol->string datum) expected))))
      (define (explicit-call parts inline?)
        (syntax-case parts ()
          ((name arg ...)
           (if inline?
               #'(uplc [(unquote (refined-function-inline-term 'name)) arg ...])
               #'(uplc [(unquote (refined-function-term 'name)) arg ...])))
          (_ (syntax-error stx "refined-call option requires a function name"))))
      (syntax-case stx ()
        ((_ head rest ...)
         (cond ((option=? #'head "inline")
                (explicit-call #'(rest ...) #t))
               ((option=? #'head "summary")
                (explicit-call #'(rest ...) #f))
               (else
                #'(uplc [(unquote (refined-function-inline-term 'head)) rest ...])))))))

  (define-syntax verify/refine
    (syntax-rules ()
      ((_ f) (verify-refined-function f))))

  ;;; ---- symbolic env -----------------------------------------------------
  (define (syminput-value i)  (vector-ref i 0))
  (define (syminput-consts i) (vector-ref i 1))
  (define (syminput-sides i)  (vector-ref i 2))

  (define (symbolic-env specs)
    (let* ((seeded (map (lambda (s) (mk-input (symbol->string (rspec-name s)) (rspec-kind s))) specs))
           (entries (map cons (spec-names specs) (map syminput-value seeded))))
      entries))

  (define (env-ref env name)
    (let ((p (assq (->symbol name 'env-ref) env)))
      (unless p (error 'env-ref "unknown symbolic variable" name))
      (cdr p)))

  (define (literal->symval x)
    (cond ((integer? x) (sv-const (sc-integer (s-int x))))
          ((boolean? x) (sv-const (sc-bool (s-bool x))))
          ((string? x) (sv-const (sc-string (s-str x))))
          (else #f)))

  (define (resolve-predicate-arg env x)
    (cond ((symbol? x) (env-ref env x))
          ((literal->symval x) => (lambda (v) v))
          (else (error 'resolve-predicate-arg "unsupported predicate argument" x))))

  ;;; ---- predicate evaluation --------------------------------------------
  ;; Structural predicates are represented by compact SMT Boolean functions in
  ;; proof obligations.  Their UPLC bodies are still the executable semantics;
  ;; proof mode evaluates one body layer and leaves recursive calls as atoms.
  (define current-predicate-uf-decls (make-parameter #f))

  (define (predicate-uf-name pred)
    (sanitize (string-append "$upred." (symbol->string (upred-name pred)))))

  (define (kind->smt-sort kind)
    (case kind
      ((integer) 'int)
      ((bool) 'bool)
      ((bytes bytestring) 'bytes)
      ((string str) 'string)
      ((data) 'data)
      ((list array) 'valList)
      ((dataList) 'dataList)
      ((pairDataList dataPairList) 'dataPairList)
      ((anyV val) 'val)
      (else (error 'kind->smt-sort "unsupported logical predicate kind" kind))))

  (define (predicate-arg-expr arg kind)
    (case kind
      ((integer) (proj-val* (as-int arg)))
      ((bool) (proj-val* (as-bool arg)))
      ((bytes bytestring) (proj-val* (as-bytes arg)))
      ((string str) (proj-val* (as-string arg)))
      ((data) (proj-val* (as-data arg)))
      ((list) (proj-val* (as-const-list arg)))
      ((dataList) (proj-val* (as-data-list arg)))
      ((pairDataList dataPairList) (proj-val* (as-pair-data-list arg)))
      ((array) (proj-val* (as-array arg)))
      ((anyV val)
       (or (encode-val? arg)
           (error 'predicate-arg-expr "cannot encode logical Val argument" arg)))
      (else (error 'predicate-arg-expr "unsupported logical predicate kind" kind))))

  (define (register-predicate-uf! pred)
    (let ((registry (current-predicate-uf-decls)))
      (unless registry
        (error 'register-predicate-uf!
               "logical predicate used outside refinement verification"
               (upred-name pred)))
      (let* ((name (predicate-uf-name pred))
             (sorts (map (lambda (s) (kind->smt-sort (rspec-kind s)))
                         (upred-args pred)))
             (decl
              (string-append
               "(declare-fun " name " ("
               (string-join (map ssort-render sorts) " ")
               ") Bool)")))
        (hashtable-set! registry name decl)
        name)))

  (define (predicate-atom pred args)
    (let ((name (register-predicate-uf! pred)))
      (s-app name
             (map (lambda (spec arg)
                    (predicate-arg-expr arg (rspec-kind spec)))
                  (upred-args pred) args))))

  (define (predicate-types pred args)
    (sAll
     (map (lambda (spec arg)
            (value-kind-guard arg (rspec-kind spec)))
          (upred-args pred) args)))

  (define (known-structural-list-argument pred args)
    (let ((measure (upred-decreases pred)))
      (and measure
           (let loop ((specs (upred-args pred)) (actuals args))
             (and (pair? specs)
                  (if (eq? (rspec-name (car specs)) measure)
                      (and (eq? (rspec-kind (car specs)) 'list)
                           (let* ((projection (as-const-list (car actuals)))
                                  (e (proj-val* projection)))
                             (and (s-beq (proj-guard* projection) (s-bool #t))
                                  (vector? e)
                                  (eq? (s-tag e) 's-app)
                                  (let ((head (vector-ref e 1))
                                        (fields (vector-ref e 2)))
                                    (and
                                     (or (and (string=? head "VNil")
                                              (null? fields))
                                         (and (string=? head "VCons")
                                              (= (length fields) 2)))
                                     e)))))
                      (loop (cdr specs) (cdr actuals))))))))

  (define (eval-predicate-atomic pred args)
    (let ((types (predicate-types pred args)))
      (append
       (map-pc types (ok (sv-const (sc-bool (predicate-atom pred args)))))
       (map-pc (sNot types) err))))

  (define (eval-predicate-proof-atom pred args)
    ;; Normalize recursive calls through a constructor prefix that the body
    ;; just built, then stop at the first symbolic tail.  This is bounded by
    ;; the syntax of the current function branch, not by the input length.
    (let ((known (known-structural-list-argument pred args)))
      (if known
          (eval-predicate-unfold pred args)
          (eval-predicate-atomic pred args))))

  (define (eval-predicate-unfold pred args)
    (let ((types (predicate-types pred args)))
      (append (map-pc types
                      (eval-sym (upred-fuel pred) args (upred-proof-body-db pred)))
              (map-pc (sNot types) err))))

  (define (eval-predicate pred args . maybe-fuel)
    (let* ((p (if (upred? pred) pred (lookup-upred pred)))
           (fuel (if (null? maybe-fuel) (upred-fuel p) (car maybe-fuel))))
      (unless (= (length args) (length (upred-args p)))
        (error 'eval-predicate "predicate arity mismatch" (upred-name p)))
      (let* ((types (predicate-types p args))
             (outs (eval-sym fuel args (upred-body-db p))))
        (append (map-pc types outs)
                (map-pc (sNot types) err)))))

  (define (eval-predicate-call call env . maybe-fuel)
    (let* ((p (lookup-upred (car call)))
           (args (map (lambda (a) (resolve-predicate-arg env a)) (cdr call)))
           (fuel (if (null? maybe-fuel) (upred-fuel p) (car maybe-fuel))))
      (eval-predicate p args fuel)))

  (define (eval-predicate-call/proof call env mode)
    (let* ((p (lookup-upred (car call)))
           (args (map (lambda (a) (resolve-predicate-arg env a)) (cdr call))))
      (if (upred-decreases p)
          (case mode
            ((contract) (eval-predicate-atomic p args))
            ((atomic) (eval-predicate-proof-atom p args))
            ((unfold) (eval-predicate-unfold p args))
            (else (error 'eval-predicate-call/proof "bad proof mode" mode)))
          (eval-predicate p args (upred-fuel p)))))

  (define (proj-guard* p) (vector-ref p 1))
  (define (proj-val* p) (vector-ref p 2))

  (define (predicate-true-cond outs) (okBoolCond outs #t))
  (define (predicate-false-cond outs) (okBoolCond outs #f))
  (define predicate-error-cond errorCond)
  (define predicate-timeout-cond timeoutCond)
  (define (predicate-non-bool-cond outs)
    (sAny
     (filter-map
      (lambda (o)
        (and (eq? (outcome-tag o) 'ok)
             (let ((b (as-bool (outcome-val o))))
               (sAll (list (outcome-pc o) (sNot (proj-guard* b)))))))
      outs)))
  (define (predicate-violation-cond outs)
    (sAny (list (predicate-false-cond outs)
                (predicate-error-cond outs)
                (predicate-timeout-cond outs)
                (predicate-non-bool-cond outs))))

  (define (predicate-proof-assumption-cond call env)
    (let ((p (lookup-upred (car call))))
      (if (upred-decreases p)
          (sAll
           (list
            (predicate-true-cond (eval-predicate-call/proof call env 'atomic))
            (predicate-true-cond (eval-predicate-call/proof call env 'unfold))))
          (predicate-true-cond (eval-predicate-call call env)))))

  (define (predicate-proof-contract-cond call env)
    (let ((p (lookup-upred (car call))))
      (if (upred-decreases p)
          (predicate-true-cond
           (eval-predicate-call/proof call env 'contract))
          (predicate-true-cond (eval-predicate-call call env)))))

  (define (predicate-proof-violation-cond call env)
    (let ((p (lookup-upred (car call))))
      (if (upred-decreases p)
          (sAny
           (list
            (predicate-violation-cond
             (eval-predicate-call/proof call env 'atomic))
            (predicate-violation-cond
             (eval-predicate-call/proof call env 'unfold))))
          (predicate-violation-cond (eval-predicate-call call env)))))

  (define (okCond outs)
    (sAny (filter-map (lambda (o) (and (eq? (outcome-tag o) 'ok) (outcome-pc o))) outs)))

  (define (input-assumptions inputs env)
    (append-map
     (lambda (s)
       (map (lambda (call)
              (predicate-proof-assumption-cond call env))
            (rspec-preds s)))
     inputs))

  ;;; ---- type checks ------------------------------------------------------
  (define (const-unit? v)
    (and (eq? (symv-tag v) 'const)
         (eq? (vector-ref (vector-ref v 1) 0) 'unit)))

  (define (value-kind-guard v kind)
    (case kind
      ((integer) (proj-guard* (as-int v)))
      ((bool) (proj-guard* (as-bool v)))
      ((bytes bytestring) (proj-guard* (as-bytes v)))
      ((string str) (proj-guard* (as-string v)))
      ((data) (proj-guard* (as-data v)))
      ((list) (proj-guard* (as-const-list v)))
      ((dataList) (proj-guard* (as-data-list v)))
      ((pairDataList dataPairList) (proj-guard* (as-pair-data-list v)))
      ((array) (proj-guard* (as-array v)))
      ((unit)
       (cond ((const-unit? v) (s-bool #t))
             ((eq? (symv-tag v) 'dyn) (v-is-con "VUnit" (vector-ref v 1)))
             (else (s-bool #f))))
      ((anyV val)
       (if (encode-val? v) (s-bool #t) (s-bool #f)))
      (else (error 'value-kind-guard "unsupported refinement kind" kind))))

  (define (return-type-violation outs ret)
    (sAny
     (filter-map
      (lambda (o)
        (and (eq? (outcome-tag o) 'ok)
             (sAll (list (outcome-pc o)
                         (sNot (value-kind-guard (outcome-val o) (rspec-kind ret)))))))
      outs)))

  (define (return-predicate-violation outs input-env ret)
    (let ((rname (rspec-name ret)))
      (sAny
       (append-map
        (lambda (call)
          (filter-map
           (lambda (o)
             (and (eq? (outcome-tag o) 'ok)
                  (let ((result-env
                         (cons (cons rname (outcome-val o)) input-env)))
                    (sAll
                     (list
                      (outcome-pc o)
                      (predicate-proof-violation-cond call result-env))))))
           outs))
        (rspec-preds ret)))))

  ;;; ---- modular refined calls -------------------------------------------
  (define (predicate-assumptions specs env)
    (append-map
     (lambda (spec)
       (map (lambda (call)
              (predicate-proof-contract-cond call env))
            (rspec-preds spec)))
     specs))

  (define (typed-assumptions specs env)
    (map (lambda (spec)
           (value-kind-guard (env-ref env (rspec-name spec)) (rspec-kind spec)))
         specs))

  (define (make-refined-summary-handler rf)
    (lambda (args result fresh-input)
      (let* ((inputs (refined-inputs rf))
             (ret (refined-return rf))
             (env (map cons (spec-names inputs) args))
             (pre (sAll (append (typed-assumptions inputs env)
                                (predicate-assumptions inputs env))))
             (fails (sAny
                     (map (lambda (call)
                            (predicate-proof-assumption-cond call env))
                          (refined-fails-when rf))))
             (result-env (cons (cons (rspec-name ret) result) env))
             (post (sAll
                    (cons (value-kind-guard result (rspec-kind ret))
                          (map (lambda (call)
                                 (predicate-proof-assumption-cond call result-env))
                               (rspec-preds ret)))))
             (arbitrary-failure
              (if (refined-may-fail? rf)
                  (let ((p (as-bool
                            (fresh-input
                             (string-append "$call." (symbol->string (refined-name rf))
                                            ".may-fail")
                             'bool))))
                    (sAll (list (proj-guard* p) (proj-val* p))))
                  (s-bool #f)))
             (fails? (sOr fails arbitrary-failure))
             (success (sAll (list pre (sNot fails?) post)))
             (failure (sOr (sNot pre) (sAnd pre fails?))))
        (append (map-pc success (ok result))
                (map-pc failure err)))))

  (define (string-prefix? prefix s)
    (let ((n (string-length prefix)))
      (and (<= n (string-length s))
           (string=? prefix (substring s 0 n)))))

  (define (term-tag-is? term tag)
    (and (vector? term)
         (> (vector-length term) 0)
         (eq? (vector-ref term 0) tag)))

  (define (refined-marker-term-name term)
    (define (binder-name binder prefix)
      (and (string? binder)
           (string-prefix? prefix binder)
           (let ((suffix
                  (substring binder (string-length prefix) (string-length binder))))
             (and (> (string-length suffix) 0)
                  (string->symbol suffix)))))
    (cond
     ((term-tag-is? term 'lam)
      (binder-name (vector-ref term 1) refined-marker-prefix))
     ((term-tag-is? term 'app)
      (let ((fn (vector-ref term 1)) (arg (vector-ref term 2)))
        (and
         (term-tag-is? fn 'lam)
         (or
          (and (term-tag-is? arg 'con)
               (eq? (car (vector-ref arg 1)) 'unit)
               (binder-name (vector-ref fn 1) refined-zero-marker-prefix))
          (let ((binder (vector-ref fn 1))
                (body (vector-ref fn 2)))
            (and (term-tag-is? body 'var)
                 (string? binder)
                 (string? (vector-ref body 1))
                 (string=? binder (vector-ref body 1))
                 (binder-name binder refined-value-marker-prefix)))))))
     (else #f)))

  (define (split-refined-call term)
    (let loop ((head term) (args '()))
      (cond ((refined-marker-term-name head)
             => (lambda (name) (values name args)))
            ((term-tag-is? head 'app)
             (loop (vector-ref head 1) (cons (vector-ref head 2) args)))
            (else (values #f #f)))))

  ;; Free refined-function identifiers are ordinary exact UPLC references.
  ;; Link them only after all definitions have been registered, which permits
  ;; forward references while preserving lexical shadowing.  Explicit
  ;; refined-call markers are left for the modular-summary pass below.
  (define (link-direct-refined-references caller body initial-bound)
    (define initial-stack
      (if (lookup-refined/maybe caller) (list (->symbol caller 'link-direct)) '()))
    (define (bound-name? name bound)
      (exists (lambda (item) (and (string? item) (string=? item name))) bound))
    (define (walk term bound stack)
      (case (vector-ref term 0)
        ((var)
         (let* ((name (vector-ref term 1))
                (rf (and (string? name)
                         (not (bound-name? name bound))
                         (lookup-refined/maybe name))))
           (if rf
               (let ((callee (refined-name rf)))
                 (when (memq callee stack)
                   (error 'lower-refined-calls
                          "recursive direct refined-function reference; use define/refined-rec and recur"
                          callee))
                 (walk (refined-function-inline-term rf)
                       '()
                       (cons callee stack)))
               term)))
        ((lam)
         (let ((binder (vector-ref term 1)))
           (vector 'lam binder
                   (walk (vector-ref term 2) (cons binder bound) stack))))
        ((app) (vector 'app (walk (vector-ref term 1) bound stack)
                        (walk (vector-ref term 2) bound stack)))
        ((delay) (vector 'delay (walk (vector-ref term 1) bound stack)))
        ((force) (vector 'force (walk (vector-ref term 1) bound stack)))
        ((case) (vector 'case (walk (vector-ref term 1) bound stack)
                         (map (lambda (branch) (walk branch bound stack))
                              (vector-ref term 2))))
        ((constr) (vector 'constr (vector-ref term 1)
                           (map (lambda (field) (walk field bound stack))
                                (vector-ref term 2))))
        ((recur)
         (vector 'recur
                 (map (lambda (arg) (walk arg bound stack))
                      (vector-ref term 1))))
        ((assumption-call)
         (make-assumption-call
          (vector-ref term 1) (vector-ref term 2) (vector-ref term 3)
          (map (lambda (arg) (walk arg bound stack)) (vector-ref term 4))))
        ((con builtin uerror) term)
        (else (error 'link-direct-refined-references "bad UPLC node" term))))
    (walk body (map name->string initial-bound) initial-stack))

  (define (lower-refined-calls caller body)
    (let* ((dependencies '())
           (caller-rf (hashtable-ref refined-functions caller #f))
           (measure (and caller-rf (refined-decreases caller-rf)))
           (measure-index
            (and measure
                 (let loop ((names (spec-names (refined-inputs caller-rf))) (i 0))
                   (cond ((null? names)
                          (error 'lower-refined-calls
                                 "missing decreasing argument" caller measure))
                         ((eq? (car names) measure) i)
                         (else (loop (cdr names) (+ i 1))))))))
      (define (record-dependency! rf)
        (unless (memq rf dependencies)
          (set! dependencies (cons rf dependencies))))
      (define (lower-summary-call rf call-args origins recursive?)
        (let ((expected (length (refined-inputs rf)))
              (actual (length call-args)))
          (unless (= actual expected)
            (error 'lower-refined-calls
                   (if recursive?
                       "recursive calls must be fully applied"
                       "refined calls must be fully applied")
                   (refined-name rf) expected actual))
          (when recursive?
            (unless (and measure-index
                         (structural-call-smaller?
                          measure-index call-args origins))
              (error 'lower-refined-calls
                     "recursive call is not on a structural tail"
                     caller measure)))
          (unless recursive? (record-dependency! rf))
          (make-assumption-call
           (string-append
            (if recursive? "$recursive." "$call.")
            (symbol->string caller) "."
            (symbol->string (refined-name rf)) ".result")
           (rspec-kind (refined-return rf))
           (make-refined-summary-handler rf)
           (map (lambda (arg) (walk arg origins)) call-args))))
      (define (walk-list-alt alt index depth origins)
        (let ((info (and (= index 0) depth (list-cons-branch-info alt))))
          (if info
              (let* ((head-binder (car info))
                     (tail-binder (cadr info))
                     (alt-body (caddr info))
                     (inner-origins
                      (origin-set
                       (origin-remove origins head-binder)
                       tail-binder (+ depth 1))))
                (vector 'lam head-binder
                        (vector 'lam tail-binder
                                (walk alt-body inner-origins))))
              (walk alt origins))))
      (define (walk term origins)
        (call-with-values
         (lambda () (split-refined-call term))
         (lambda (callee-name call-args)
           (if callee-name
               (lower-summary-call (lookup-refined callee-name)
                                   call-args origins #f)
               (case (vector-ref term 0)
                 ((var con builtin uerror) term)
                 ((recur)
                  (unless measure
                    (error 'lower-refined-calls
                           "recur used outside define/refined-rec" caller))
                  (lower-summary-call caller-rf (vector-ref term 1)
                                      origins #t))
                 ((lam)
                  (vector 'lam (vector-ref term 1)
                          (walk (vector-ref term 2)
                                (origin-remove origins (vector-ref term 1)))))
                 ((app) (vector 'app (walk (vector-ref term 1) origins)
                                (walk (vector-ref term 2) origins)))
                 ((delay) (vector 'delay (walk (vector-ref term 1) origins)))
                 ((force) (vector 'force (walk (vector-ref term 1) origins)))
                 ((case)
                  (let* ((scrut (vector-ref term 1))
                         (alts (vector-ref term 2))
                         (scrut-name (simple-var-name scrut))
                         (depth (and scrut-name (origin-ref origins scrut-name))))
                    (vector
                     'case
                     (walk scrut origins)
                     (let loop ((as alts) (i 0) (acc '()))
                       (if (null? as)
                           (reverse acc)
                           (loop (cdr as) (+ i 1)
                                 (cons (walk-list-alt (car as) i depth origins)
                                       acc)))))))
                 ((constr) (vector 'constr (vector-ref term 1)
                                   (map (lambda (x) (walk x origins))
                                        (vector-ref term 2))))
                 ((assumption-call)
                  (make-assumption-call
                   (vector-ref term 1) (vector-ref term 2) (vector-ref term 3)
                   (map (lambda (x) (walk x origins)) (vector-ref term 4))))
                 (else (error 'lower-refined-calls "bad UPLC node" term)))))))
      (let ((lowered
             (walk (link-direct-refined-references
                    caller body
                    (if caller-rf (spec-names (refined-inputs caller-rf)) '()))
                   (if measure
                       (list (cons (symbol->string measure) 0))
                       '()))))
        (values lowered (reverse dependencies)))))

  ;;; ---- obligations ------------------------------------------------------
  (define (make-obligation name kind expected actual smtlib)
    (vector 'refinement-obligation name kind expected actual smtlib))
  (define (refinement-obligation? x)
    (and (vector? x) (eq? (vector-ref x 0) 'refinement-obligation)))
  (define (refinement-obligation-name o)     (vector-ref o 1))
  (define (refinement-obligation-kind o)     (vector-ref o 2))
  (define (refinement-obligation-expected o) (vector-ref o 3))
  (define (refinement-obligation-actual o)   (vector-ref o 4))
  (define (refinement-obligation-smtlib o)   (vector-ref o 5))
  (define (refinement-obligation-ok? o)
    (eq? (refinement-obligation-expected o) (refinement-obligation-actual o)))

  (define (make-verification name ok? obligations compiled)
    (vector 'refinement-verification name ok? obligations compiled))
  (define (refinement-verification? x)
    (and (vector? x) (eq? (vector-ref x 0) 'refinement-verification)))
  (define (refinement-verification-name v)        (vector-ref v 1))
  (define (refinement-verification-ok? v)         (vector-ref v 2))
  (define (refinement-verification-obligations v) (vector-ref v 3))
  (define (refinement-verification-compiled v)    (vector-ref v 4))

  (define verification-stack (make-parameter '()))

  (define (cyclic-verification name)
    (let ((obligation
           (make-obligation
            (string-append "callee-" (symbol->string name) "-verified")
            'dependency 'verified 'cyclic "")))
      (make-verification name #f (list obligation) #f)))

  (define (dependency-obligations dependencies results)
    (map (lambda (rf result)
           (make-obligation
            (string-append "callee-" (symbol->string (refined-name rf)) "-verified")
            'dependency
            'verified
            (if (refinement-verification-ok? result) 'verified 'failed)
            ""))
         dependencies results))

  (define (labeled name cond) (cons name cond))
  (define (query-smtlib c label cond)
    (smt-script->smtlib
     (let ((registry (current-predicate-uf-decls)))
       (make-smt-script/decls
        (compiled-consts c)
        (compiled-sides c)
        (list (labeled label cond))
        (if registry (vector->list (hashtable-values registry)) '())))))
  (define (run-obligation c name kind expected cond)
    (let* ((smtlib (query-smtlib c name cond))
           (actual (z3-check smtlib)))
      (make-obligation name kind expected actual smtlib)))

  (define (with-assumptions assumptions cond)
    (sAll (append assumptions (list cond))))

  (define (predicate-call-label call)
    (symbol->string (car call)))

  (define (fail-conditions env calls)
    (map (lambda (call)
           (cons (predicate-call-label call)
                 (predicate-proof-assumption-cond call env)))
         calls))

  (define (safety-obligations c assumptions outs may-fail? fail-conds)
    (if may-fail?
        '()
        (let* ((fail-union (sAny (map cdr fail-conds)))
               (outside-fails (if (null? fail-conds) (s-bool #t) (sNot fail-union)))
               (label (if (null? fail-conds)
                          "body-does-not-error"
                          "body-does-not-error-outside-fails")))
          (list
           (run-obligation c label 'safety 'unsat
                           (with-assumptions assumptions
                             (sAll (list outside-fails (errorCond outs)))))))))

  (define (must-fail-obligations c assumptions outs fail-conds)
    (append-map
     (lambda (fc)
       (let ((label (car fc)) (cond (cdr fc)))
         (list
          (run-obligation c (string-append "fails-when-" label "-satisfiable")
                          'failure-domain 'sat
                          (with-assumptions assumptions cond))
          (run-obligation c (string-append "fails-when-" label "-error-reachable")
                          'must-fail 'sat
                          (with-assumptions assumptions (sAll (list cond (errorCond outs)))))
          (run-obligation c (string-append "fails-when-" label "-no-success")
                          'must-fail 'unsat
                          (with-assumptions assumptions (sAll (list cond (okCond outs))))))))
     fail-conds))

  (define (run-refinement-check name inputs ret body fuel may-fail? fail-calls dependencies)
    (let ((predicate-decls (make-hashtable string-hash string=?)))
      (parameterize ((current-predicate-uf-decls predicate-decls))
        (let* ((body-db (term->debruijn/free (spec-names inputs) body))
               (c (uplc-symbolic-compile fuel (spec-inputs inputs) body-db))
               (outs (compiled-result c))
               (env (symbolic-env inputs))
               (assumptions (input-assumptions inputs env))
               (assume-cond (sAll assumptions))
               (fail-conds (fail-conditions env fail-calls)))
          (let ((obligations
                 (append
                  dependencies
                  (list (run-obligation c "assumptions-satisfiable" 'vacuity 'sat assume-cond))
                  (safety-obligations c assumptions outs may-fail? fail-conds)
                  (list
                   (run-obligation c "body-does-not-timeout" 'fuel 'unsat
                                   (with-assumptions assumptions (timeoutCond outs)))
                   (run-obligation c "return-has-declared-type" 'return-type 'unsat
                                   (with-assumptions assumptions (return-type-violation outs ret)))
                   (run-obligation c "return-predicates-hold" 'return-refinement 'unsat
                                   (with-assumptions assumptions
                                     (return-predicate-violation outs env ret))))
                  (must-fail-obligations c assumptions outs fail-conds))))
            (make-verification name
                               (andmap refinement-obligation-ok? obligations)
                               obligations
                               c))))))

  (define (check-refinement name input-specs return-spec body . maybe-fuel)
    (let* ((nm (->symbol name 'check-refinement))
           (inputs (normalize-specs input-specs))
           (ret (normalize-return-spec return-spec))
           (fuel (fuel-arg maybe-fuel)))
      (parameterize ((verification-stack (cons nm (verification-stack))))
        (call-with-values
         (lambda () (lower-refined-calls nm body))
         (lambda (lowered dependencies)
           (let ((results (map verify-refined-function dependencies)))
             (run-refinement-check nm inputs ret lowered fuel #f '()
                                   (dependency-obligations dependencies results))))))))

  (define (verify-refined-function f)
    (let* ((rf (if (refined-function? f) f (lookup-refined f)))
           (name (refined-name rf))
           (cached (hashtable-ref verification-cache name #f)))
      (cond
       (cached cached)
       ((memq name (verification-stack)) (cyclic-verification name))
       (else
        (parameterize ((verification-stack (cons name (verification-stack))))
          (let ((result
                 (call-with-values
                  (lambda () (lower-refined-calls name (refined-function-body rf)))
                  (lambda (lowered dependencies)
                    (let ((results (map verify-refined-function dependencies)))
                      (run-refinement-check
                       name
                       (refined-inputs rf)
                       (refined-return rf)
                       lowered
                       (refined-fuel rf)
                       (refined-may-fail? rf)
                       (refined-fails-when rf)
                       (dependency-obligations dependencies results)))))))
            (hashtable-set! verification-cache name result)
            result))))))

  ;;; ---- reporting --------------------------------------------------------
  (define (obligation-line o)
    (string-append
     "  [" (if (refinement-obligation-ok? o) " ok " "FAIL") "] "
     (refinement-obligation-name o)
     " expected " (symbol->string (refinement-obligation-expected o))
     ", got " (symbol->string (refinement-obligation-actual o))))

  (define (refinement-report v)
    (let ((lines
           (cons
            (string-append
             "refinement " (symbol->string (refinement-verification-name v))
             ": " (if (refinement-verification-ok? v) "ok" "failed"))
            (map obligation-line (refinement-verification-obligations v)))))
      (string-append (string-join lines "\n") "\n")))

  (define (display-refinement-report v)
    (display (refinement-report v))))
