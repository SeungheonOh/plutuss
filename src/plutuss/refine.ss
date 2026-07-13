;;; (plutuss refine) -- refinement checking over UPLC predicates.
;;;
;;; Predicates are ordinary UPLC terms.  A predicate holds only when symbolic
;;; evaluation succeeds with Bool true; Bool false, UPLC error, timeout, and
;;; non-Bool success are all refinement violations.
(library (plutuss refine)
  (export
   ;; registries and syntax
   current-refinement-fuel clear-refinements!
   define-upred define/refined define-refined refined-call verify/refine
   uplc define-uplc-syntax
   lam con builtin constr I B List Map Constr
   integer bytestring bool unit data pair
   register-upred! lookup-upred upred?
   register-refined! lookup-refined refined-function?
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

  (define (clear-refinements!)
    (hashtable-clear! upreds)
    (hashtable-clear! refined-functions)
    (hashtable-clear! verification-cache))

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
  (define (spec-inputs specs)
    (map (lambda (s) (cons (symbol->string (rspec-name s)) (rspec-kind s))) specs))

  ;;; ---- records ----------------------------------------------------------
  (define (make-upred name args body fuel)
    (vector 'upred name args body fuel))
  (define (upred? x) (and (vector? x) (eq? (vector-ref x 0) 'upred)))
  (define (upred-name p)       (vector-ref p 1))
  (define (upred-args p)       (vector-ref p 2))
  (define (upred-body p)       (vector-ref p 3))
  (define (upred-fuel p)       (vector-ref p 4))
  (define (upred-body-db p)
    (term->debruijn/free (spec-names (upred-args p)) (upred-body p)))

  (define (register-upred! name arg-specs body . maybe-fuel)
    (let* ((nm (->symbol name 'register-upred!))
           (args (normalize-specs arg-specs))
           (fuel (fuel-arg maybe-fuel))
           (p (make-upred nm args body fuel)))
      (hashtable-set! upreds nm p)
      (hashtable-clear! verification-cache)
      p))

  (define (lookup-upred name)
    (let ((p (hashtable-ref upreds (->symbol name 'lookup-upred) #f)))
      (unless p (error 'lookup-upred "unknown refinement predicate" name))
      p))

  (define (make-refined name inputs ret body fuel may-fail? fails-when)
    (vector 'refined name inputs ret body fuel may-fail? fails-when))
  (define (refined-function? x) (and (vector? x) (eq? (vector-ref x 0) 'refined)))
  (define (refined-name f)       (vector-ref f 1))
  (define (refined-inputs f)     (vector-ref f 2))
  (define (refined-return f)     (vector-ref f 3))
  (define (refined-function-body f) (vector-ref f 4))
  (define (refined-fuel f)       (vector-ref f 5))
  (define (refined-may-fail? f)  (vector-ref f 6))
  (define (refined-fails-when f) (vector-ref f 7))

  (define refined-marker-prefix "$plutuss.refined:")
  (define refined-zero-marker-prefix "$plutuss.refined-zero:")

  (define (refined-marker name)
    (string-append refined-marker-prefix (symbol->string name)))

  (define (refined-zero-marker name)
    (string-append refined-zero-marker-prefix (symbol->string name)))

  (define (refined-function-inline-term f)
    (let ((rf (if (refined-function? f) f (lookup-refined f))))
      (wrap-named-lams (spec-names (refined-inputs rf))
                       (refined-function-body rf))))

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
      ((con builtin uerror) term)
      (else (error 'rename-bound-variable "bad UPLC node" term))))

  (define (refined-function-term f)
    (let* ((rf (if (refined-function? f) f (lookup-refined f)))
           (names (spec-names (refined-inputs rf))))
      (if (null? names)
          (let ((marker (refined-zero-marker (refined-name rf))))
            (vector 'app
                    (vector 'lam marker (refined-function-body rf))
                    (vector 'con (cons 'unit '()))))
          (let* ((original (name->string (car names)))
                 (marker (refined-marker (refined-name rf)))
                 (inner (wrap-named-lams (cdr names) (refined-function-body rf))))
            ;; Binder names disappear during de Bruijn conversion, so this
            ;; marker has no runtime or costing effect.
            (vector 'lam marker (rename-bound-variable inner original marker))))))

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
           (f (make-refined nm inputs ret body fuel (car effect) (cdr effect))))
      (hashtable-set! refined-functions nm f)
      (hashtable-clear! verification-cache)
      f))

  (define (lookup-refined name)
    (let ((f (hashtable-ref refined-functions (->symbol name 'lookup-refined) #f)))
      (unless f (error 'lookup-refined "unknown refined function" name))
      f))

  ;;; ---- macro front-end --------------------------------------------------
  (define-syntax define-upred
    (syntax-rules ()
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
  (define (eval-predicate pred args . maybe-fuel)
    (let* ((p (if (upred? pred) pred (lookup-upred pred)))
           (fuel (if (null? maybe-fuel) (upred-fuel p) (car maybe-fuel))))
      (unless (= (length args) (length (upred-args p)))
        (error 'eval-predicate "predicate arity mismatch" (upred-name p)))
      (let* ((types (sAll
                     (map (lambda (spec arg)
                            (value-kind-guard arg (rspec-kind spec)))
                          (upred-args p) args)))
             (outs (eval-sym fuel args (upred-body-db p))))
        (append (map-pc types outs)
                (map-pc (sNot types) err)))))

  (define (eval-predicate-call call env . maybe-fuel)
    (let* ((p (lookup-upred (car call)))
           (args (map (lambda (a) (resolve-predicate-arg env a)) (cdr call)))
           (fuel (if (null? maybe-fuel) (upred-fuel p) (car maybe-fuel))))
      (eval-predicate p args fuel)))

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

  (define (okCond outs)
    (sAny (filter-map (lambda (o) (and (eq? (outcome-tag o) 'ok) (outcome-pc o))) outs)))

  (define (input-assumptions inputs env)
    (append-map
     (lambda (s)
       (map (lambda (call)
              (predicate-true-cond (eval-predicate-call call env)))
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
                  (predicate-violation-cond
                   (map-pc (outcome-pc o)
                           (eval-predicate-call call
                                                (cons (cons rname (outcome-val o)) input-env))))))
           outs))
        (rspec-preds ret)))))

  ;;; ---- modular refined calls -------------------------------------------
  (define (predicate-assumptions specs env)
    (append-map
     (lambda (spec)
       (map (lambda (call)
              (predicate-true-cond (eval-predicate-call call env)))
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
                            (predicate-true-cond (eval-predicate-call call env)))
                          (refined-fails-when rf))))
             (result-env (cons (cons (rspec-name ret) result) env))
             (post (sAll
                    (cons (value-kind-guard result (rspec-kind ret))
                          (map (lambda (call)
                                 (predicate-true-cond
                                  (eval-predicate-call call result-env)))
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
        (and (term-tag-is? fn 'lam)
             (term-tag-is? arg 'con)
             (eq? (car (vector-ref arg 1)) 'unit)
             (binder-name (vector-ref fn 1) refined-zero-marker-prefix))))
     (else #f)))

  (define (split-refined-call term)
    (let loop ((head term) (args '()))
      (cond ((refined-marker-term-name head)
             => (lambda (name) (values name args)))
            ((term-tag-is? head 'app)
             (loop (vector-ref head 1) (cons (vector-ref head 2) args)))
            (else (values #f #f)))))

  (define (lower-refined-calls caller body)
    (let ((dependencies '()))
      (define (record-dependency! rf)
        (unless (memq rf dependencies)
          (set! dependencies (cons rf dependencies))))
      (define (walk term)
        (call-with-values
         (lambda () (split-refined-call term))
         (lambda (callee-name call-args)
           (if callee-name
               (let* ((rf (lookup-refined callee-name))
                      (expected (length (refined-inputs rf)))
                      (actual (length call-args)))
                 (unless (= actual expected)
                   (error 'lower-refined-calls
                          "refined calls must be fully applied"
                          callee-name expected actual))
                 (record-dependency! rf)
                 (make-assumption-call
                  (string-append "$call." (symbol->string caller) "."
                                 (symbol->string callee-name) ".result")
                  (rspec-kind (refined-return rf))
                  (make-refined-summary-handler rf)
                  (map walk call-args)))
               (case (vector-ref term 0)
                 ((var con builtin uerror) term)
                 ((lam) (vector 'lam (vector-ref term 1) (walk (vector-ref term 2))))
                 ((app) (vector 'app (walk (vector-ref term 1))
                                (walk (vector-ref term 2))))
                 ((delay) (vector 'delay (walk (vector-ref term 1))))
                 ((force) (vector 'force (walk (vector-ref term 1))))
                 ((case) (vector 'case (walk (vector-ref term 1))
                                 (map walk (vector-ref term 2))))
                 ((constr) (vector 'constr (vector-ref term 1)
                                   (map walk (vector-ref term 2))))
                 (else (error 'lower-refined-calls "bad UPLC node" term)))))))
      (let ((lowered (walk body)))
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
     (make-smt-script (compiled-consts c)
                      (compiled-sides c)
                      (list (labeled label cond)))))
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
                 (predicate-true-cond (eval-predicate-call call env))))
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
                           c))))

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
