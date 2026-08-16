(import (chezscheme)
        (plutuss dsl)
        (plutuss smt compiler)
        (only (plutuss smt compiler checked)
              compile-uplc-query-unresolved-diagnostic)
        (plutuss smt syntax))

(z3-command "z3 -T:30 -smt2 -in")

(define checks 0)
(define failures 0)

(define (status expectation fuel declarations term)
  (let ((compiled (smt-compile expectation fuel declarations term)))
    (and compiled
         (let ((result (solve-compiled-query compiled)))
           (and result (z3-result-status result))))))

(define (unresolved-status fuel declarations term)
  (let* ((query
          (smt-normalize-query
           (asserted-term-succeeds (asserted-term-of term))))
         (compiled
          (and query
               (compile-uplc-query-unresolved-diagnostic
                fuel declarations query))))
    (and compiled
         (let ((result (solve-compiled-query compiled)))
           (and result (z3-result-status result))))))

(define (check name expected actual)
  (set! checks (+ checks 1))
  (unless (eq? expected actual)
    (set! failures (+ failures 1))
    (printf "FAIL ~a: expected ~s, got ~s\n" name expected actual)))

(define true-term (uplc (con bool #t)))
(define false-term (uplc (con bool #f)))
(define int-term (uplc (con integer 7)))

(check "zero-fuel execution is unresolved" 'sat
       (unresolved-status 0 '() true-term))
(check "a completed value is resolved" 'unsat
       (unresolved-status 4 '() true-term))
(check "unresolved is not forgeable as a public CEK expectation" #f
       (status (immutable-vector 'unresolved) 0 '() true-term))
(check "unresolved is not accepted inside a source UPLC assertion" #t
       (guard (condition (else #t))
         (assertion-expecting
          0 (immutable-vector 'unresolved) true-term)
         #f))
(check "standalone compiler facade does not export unresolved expectation" #t
       (not
        (memq 'expectation-unresolved
              (environment-symbols
               (environment '(plutuss smt compiler))))))
(check "aggregate facade does not export unresolved expectation" #t
       (not
        (memq 'expectation-unresolved
              (environment-symbols (environment '(plutuss))))))
(check "aggregate facade excludes the legacy unresolved compiler" #t
       (let ((exports (environment-symbols (environment '(plutuss)))))
         (for-all (lambda (name) (not (memq name exports)))
                  '(timeoutCond goal-indeterminate uplc-symbolic-compile
                    compiled->smtlib))))

(define kind-cases
  (list
   (list 'integer int-term)
   (list 'bool true-term)
   (list 'bytestring (uplc (con bytestring "0102")))
   (list 'string (uplc (con string "hello")))
   (list 'unit (uplc (con unit ())))
   (list 'data (uplc (con data (I 12))))
   (list 'list (uplc (con (list integer) (1 2))))
   (list 'data-list (uplc (con (list data) ((I 1) (B "02")))))
   (list 'pair-data-list
         (uplc [(builtin unMapData)
                (con data (Map ((I 1) (I 2))))]))
   (list 'pair (uplc (con (pair integer bool) (3 #t))))
   (list 'pair-data (uplc (con (pair data data) ((I 1) (I 2)))))
   (list 'array (vector 'con (cons '(array integer) '(1 2 3))))
   (list 'constructor (uplc (constr 3 (con integer 1))))
   (list 'any int-term)))

(for-each
 (lambda (entry)
   (let ((kind (car entry)) (term (cadr entry)))
     (check (format "~a positive kind" kind) 'sat
            (status (expectation-kind kind) 20 '() term))
     (check (format "~a negative kind" kind) 'unsat
            (status (expectation-not-kind kind) 20 '() term))))
 kind-cases)

(check "integer is not bytestring" 'sat
       (status (expectation-not-kind 'bytestring) 10 '() int-term))
(check "integer does not have bytestring kind" 'unsat
       (status (expectation-kind 'bytestring) 10 '() int-term))
(check "a lambda is outside first-order any" 'sat
       (status (expectation-not-kind 'any) 10 '() (uplc (lam x x))))

(define constructor-containing-lambda
  (uplc (constr 0 (lam x x))))
(check "constructor with closure is not a first-order constructor" 'unsat
       (status (expectation-kind 'constructor) 20 '()
               constructor-containing-lambda))
(check "constructor with closure is in the constructor complement" 'sat
       (status (expectation-not-kind 'constructor) 20 '()
               constructor-containing-lambda))
(check "constructor with closure is outside first-order any" 'sat
       (status (expectation-not-kind 'any) 20 '()
               constructor-containing-lambda))

(define dynamic (list (symbolic-value "v")))
(check "dynamic Val can be integer" 'sat
       (status (expectation-kind 'integer) 10 dynamic (smt-parameter 1)))
(check "dynamic Val can be non-integer" 'sat
       (status (expectation-not-kind 'integer) 10 dynamic (smt-parameter 1)))

;; A PairDataList can become a dynamic Val after passing through a generic
;; outer list.  Case must still observe its specialized nil/cons structure.
(define (nested-map-entries data-term)
  (uplc
   [(force (builtin headList))
    [(force (builtin mkCons))
     [(builtin unMapData) ,data-term]
     (con (list (list (pair data data))) ())]]))

(define (case-nested-map-entries data-term)
  (uplc
   (case ,(nested-map-entries data-term)
     (lam entry
       (lam rest
         [(force (builtin ifThenElse))
          [(builtin equalsInteger)
           [(builtin unIData)
            [(force (force (builtin fstPair))) entry]]
           (con integer 1)]
          [(force (builtin nullList)) rest]
          (con bool #f)]))
     (con bool #t))))

(define (fixed-data name data)
  (let* ((declaration (symbolic-data name))
         (symbol (smt-sym (symbolic-declaration-name declaration))))
    (symbolic-declaration-with-assumptions
     declaration (list (smt-eq symbol (smt-data-lit data))))))

(define empty-map-data (list 'Map '()))
(define singleton-map-data
  (list 'Map (list (cons (list 'I 1) (list 'I 2)))))
(define empty-map-case
  (case-nested-map-entries (uplc (con data (Map)))))
(define singleton-map-case
  (case-nested-map-entries
   (uplc (con data (Map ((I 1) (I 2)))))))
(define symbolic-map-case
  (case-nested-map-entries (smt-parameter 1)))

(check "CEK cases on a dynamically boxed empty map-entry list" #t
       (equal? (uplc-eval empty-map-case) true-term))
(check "CEK cases on a dynamically boxed map-entry cons" #t
       (equal? (uplc-eval singleton-map-case) true-term))
(check "SMT cases on a dynamically boxed empty map-entry list" 'sat
       (status (expectation-bool #t) 80
               (list (fixed-data "empty_map" empty-map-data))
               symbolic-map-case))
(check "dynamic empty map-entry list does not become an error" 'unsat
       (status expectation-error 80
               (list (fixed-data "empty_map_error" empty-map-data))
               symbolic-map-case))
(check "SMT preserves dynamic map-entry head and tail" 'sat
       (status (expectation-bool #t) 80
               (list (fixed-data "singleton_map" singleton-map-data))
               symbolic-map-case))
(check "dynamic map-entry cons does not become an error" 'unsat
       (status expectation-error 80
               (list (fixed-data "singleton_map_error" singleton-map-data))
               symbolic-map-case))

;; Regression for the two independent resources used by dynamic constructor
;; case dispatch.  CEK applyList reuses semantic fuel for every field.  The
;; compiler may stop unfolding an arbitrarily long SMT ValList, but at that
;; frontier it must still retain an error from applying the next field rather
;; than replacing it with a synthetic unresolved result.
(define two-fields
  (smt-app
   "VCons"
   (list
    (smt-app "VInt" (list (smt-int 1)))
    (smt-app
     "VCons"
     (list (smt-app "VInt" (list (smt-int 2)))
           (smt-app "VNil" '()))))))
(define dynamic-constructor
  (let* ((raw (symbolic-value "dynamic_constructor"))
         (name (symbolic-declaration-name raw)))
    (symbolic-declaration-with-assumptions
     raw
     (list
      (smt-eq
       (smt-sym name)
       (smt-app "VConstr" (list (smt-int 0) two-fields)))))))
(define errors-on-second-field
  (uplc
   (case ,(smt-parameter 1)
     (lam first (lam second (error))))))
(check "dynamic constructor preserves CEK error at unfold frontier" 'sat
       (status expectation-error 3 (list dynamic-constructor)
               errors-on-second-field))
(check "real frontier application error is not relabeled unresolved" 'unsat
       (unresolved-status 3 (list dynamic-constructor)
                          errors-on-second-field))

(printf "general-observations-z3: ~a checks, ~a failures\n"
        checks failures)
(when (> failures 0) (exit 1))
