#!/usr/bin/env chez --script
(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        (plutuss refine core)
        (plutuss refine syntax)
        (plutuss refine lower)
        (plutuss refine backend)
        (plutuss smt compiler))

(define checks 0)
(define failures 0)

(define (check name condition)
  (set! checks (+ checks 1))
  (unless condition
    (set! failures (+ failures 1))
    (printf "FAIL: ~a\n" name)))

(define (opaque-record? value)
  (guard (condition (else #t))
    (record-rtd value)
    #f))

;; Refinement syntax must extend the existing UPLC DSL, including user-defined
;; syntax, rather than maintaining a second term parser with a similar surface.
(define-uplc-syntax (increment x)
  [(builtin addInteger) x (con integer 1)])

(define-refinement (positive? (x integer))
  [(builtin lessThanInteger) (con integer 0) x])

(define-refinement (same? (x integer) (y integer))
  [(builtin equalsInteger) x y])

(define-refinement (increment-is-positive? (x integer))
  [(builtin lessThanInteger) (con integer 0) (increment x)])

(define-refinement (zero-argument-true?)
  (con bool #t))

(define/refined (identity-positive (x integer))
  #:requires ((positive? x))
  #:returns (result integer)
  #:ensures ((same? result x))
  #:total
  x)

;; Omitting the effect is the only defaulted contract option.
(define/refined (default-total (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  x)

(define/refined (zero-argument-unit)
  #:requires ()
  #:returns (result unit)
  #:ensures ()
  (con unit ()))

(define/refined (caller (x integer))
  #:requires ((positive? x))
  #:returns (result integer)
  #:ensures ((same? result x))
  #:total
  (refined-call identity-positive x))

;; Exact refined calls are ordinary DSL syntax in every refinement term
;; position, not only in a refined function body.
(define-refinement (identity-call-is-positive? (x integer))
  [(builtin lessThanInteger)
   (con integer 0)
   (refined-call identity-positive x)])

(define/refined (call-in-clause-argument (x integer))
  #:requires ((positive? (refined-call identity-positive x)))
  #:returns (result integer)
  #:ensures ()
  #:total
  x)

(define/refined (shared-dsl-syntax (x integer))
  #:requires ((increment-is-positive? x))
  #:returns (result integer)
  #:ensures ((same? result (increment x)))
  #:total
  (increment x))

(define/refined (explicit-function-fuel (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:total
  #:fuel 321
  x)

(define/refined (explicit-error-partition-fuel (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:errors-when (positive? x)
  #:fuel 654
  (error))

(check "predicate descriptor" (refinement-predicate? positive?))
(check "definition descriptor" (refined-definition? identity-positive))
(check "omitted effect defaults exactly to total"
       (eq?
        (refinement-effect-tag
         (refinement-contract-effect
          (refined-definition-contract default-total)))
        'total))
(check "zero-argument predicate is closed ordinary UPLC"
       (and (null? (refinement-predicate-bindings zero-argument-true?))
            (null? (uplc-term-free-names
                    (refinement-predicate-term zero-argument-true?)))))
(check "zero-argument refined function deploys through CEK"
       (and
        (null?
         (refinement-contract-inputs
          (refined-definition-contract zero-argument-unit)))
        (equal? (uplc-eval (refined-apply zero-argument-unit '()))
                (vector 'con (cons 'unit '())))))
(let ((exports (environment-symbols (environment '(plutuss refine))))
      (removed
       '(define-upred define-refined define/refined-rec recur verify/refine
         clear-refinements!
         register-upred! register-upred-structural! lookup-upred upred?
         register-refined! register-refined-rec! lookup-refined
         refined-function? refined-function-inline-term refined-function-body
         refined-may-fail? refined-fails-when
         eval-predicate eval-predicate-call
         predicate-true-cond predicate-false-cond predicate-error-cond
         predicate-timeout-cond predicate-non-bool-cond
         predicate-violation-cond check-refinement verify-refined-function
         refinement-verification-name refinement-verification-ok?
         refinement-verification-compiled refinement-obligation-smtlib
         term->debruijn/free normalize-refinement-spec
         normalize-return-spec)))
  (check "removed refinement API is absent from the public environment"
         (for-all (lambda (name) (not (memq name exports))) removed)))
(let ((backend-exports
       (environment-symbols (environment '(plutuss refine backend))))
      (diagnostic-exports
       (environment-symbols (environment '(plutuss refine diagnostics)))))
  (check "verification result constructors remain private to the verifier"
         (and (not (memq 'make-refinement-obligation backend-exports))
              (not (memq 'make-refinement-verification backend-exports))
              (not (memq 'make-refinement-obligation diagnostic-exports))
              (not (memq 'make-refinement-verification
                         diagnostic-exports)))))
(let ((exposed-kinds refinement-kinds))
  (set-car! exposed-kinds 'attacker-kind)
  (check "mutating exported kind list cannot change validation"
         (and (refinement-kind? 'integer)
              (not (refinement-kind? 'attacker-kind))
              (eq? (car refinement-kinds) 'integer))))
(check "predicate descriptor is reflection-opaque"
       (opaque-record? positive?))
(check "definition descriptor is reflection-opaque"
       (opaque-record? identity-positive))
(check "contract descriptor is reflection-opaque"
       (opaque-record? (refined-definition-contract identity-positive)))
(check "verifier capability is reflection-opaque"
       (opaque-record? (make-refinement-verifier)))
(check "explicit total-function fuel is captured"
       (= (refined-definition-fuel explicit-function-fuel) 321))
(check "explicit error-partition fuel is captured"
       (= (refined-definition-fuel explicit-error-partition-fuel) 654))
(check "error-domain clause is publicly inspectable"
       (refinement-clause?
        (refinement-effect-error-clause
         (refinement-contract-effect
          (refined-definition-contract explicit-error-partition-fuel)))))

(let* ((descriptor (builtin-lookup "addInteger"))
       (predicate
        (make-refinement-predicate
         'canonical-builtin '() (vector 'builtin descriptor)))
       (stored (refinement-predicate-term predicate)))
  (check "mutable runtime builtin descriptor is canonicalized in snapshots"
         (and (eq? (vector-ref stored 0) 'builtin)
              (eq? (vector-ref stored 1) 'addInteger))))
(check "closed predicate"
       (null? (uplc-term-free-names
               (refinement-predicate-term positive?))))
(check "closed function"
       (null? (uplc-term-free-names
               (refined-definition-term identity-positive))))
(check "refined-call is ordinary UPLC in a direct DSL context"
       (let ((term
              (uplc (refined-call identity-positive (con integer 9)))))
         (and (vector? term)
              (equal? (uplc-eval term)
                      (vector 'con (cons 'integer 9))))))
(check "call lowers to ordinary closed UPLC"
       (null? (uplc-term-free-names
               (refined-definition-term caller))))
(check "exact target normalizes through checked compiler facade"
       (and (smt-normalize-term (refined-target-term caller)) #t))
(check "result consumer normalizes through checked compiler facade"
       (and (smt-normalize-term (result-consumer-term caller)) #t))
(check "exact call in predicate lowers to ordinary closed UPLC"
       (and (smt-normalize-term
             (refinement-predicate-term identity-call-is-positive?))
            #t))
(check "exact call in clause argument is ordinary before symbolic substitution"
       (let* ((clause
               (car
                (refinement-contract-requires
                 (refined-definition-contract call-in-clause-argument))))
              (term
               (clause-application-with-environment
                clause
                (refined-input-environment call-in-clause-argument))))
         (and (smt-normalize-term term) #t)))
(check "user-defined UPLC syntax expands in refinement predicates"
       (and (smt-normalize-term
             (refinement-predicate-term increment-is-positive?))
            #t))
(check "user-defined UPLC syntax expands in refinement bodies and clauses"
       (and (smt-normalize-term (refined-definition-term shared-dsl-syntax))
            (for-all
             (lambda (clause)
               (and (clause-application clause) #t))
             (refinement-contract-ensures
              (refined-definition-contract shared-dsl-syntax)))
            #t))
(check "ordinary and refined code share user-defined UPLC syntax"
       (equal?
        (uplc-eval
         (refined-apply shared-dsl-syntax
                        (list (uplc (con integer 4)))))
        (uplc-eval (uplc (increment (con integer 4))))))
(check "deployable refined term runs through the ordinary DSL CEK path"
       (equal?
        (uplc-eval
         (refined-apply identity-positive
                        (list (uplc (con integer 9)))))
        (vector 'con (cons 'integer 9))))

;; The stored term is a snapshot and accessors return another snapshot.
(let* ((copy (refined-definition-term identity-positive))
       (before (refined-definition-fingerprint identity-positive)))
  (guard (condition (else (void)))
    (vector-set! copy 0 'uerror))
  (check "mutation cannot change fingerprint"
         (string=? before
                   (refined-definition-fingerprint identity-positive)))
  (check "mutation cannot change stored lambda"
         (eq? (vector-ref (refined-definition-term identity-positive) 0)
              'lam)))

(let ((predicate-copy (refinement-predicate-fingerprint positive?))
      (definition-copy (refined-definition-fingerprint identity-positive)))
  (guard (condition (else (void)))
    (string-set! predicate-copy 0 #\x))
  (guard (condition (else (void)))
    (string-set! definition-copy 0 #\x))
  (check "predicate fingerprint accessor cannot mutate stored identity"
         (not (char=?
               (string-ref (refinement-predicate-fingerprint positive?) 0)
               #\x)))
  (check "definition fingerprint accessor cannot mutate stored identity"
         (not (char=?
               (string-ref
                (refined-definition-fingerprint identity-positive) 0)
               #\x))))

(guard (condition
        (else (check "arity mismatch fails closed" #t)))
  (make-refinement-clause positive? '())
  (check "arity mismatch fails closed" #f))

(guard (condition
        (else (check "free function variable fails closed" #t)))
  (let* ((input (make-refinement-binding 'x 'integer))
         (result (make-refinement-binding 'r 'integer))
         (contract
          (make-refinement-contract
           (list input) '() result '() refinement-effect-total)))
    (make-refined-definition
     'bad contract (vector 'var "not-an-input")))
  (check "free function variable fails closed" #f))

(guard (condition
        (else (check "free numeric de Bruijn variable fails closed" #t)))
  (let* ((input (make-refinement-binding 'x 'integer))
         (result (make-refinement-binding 'r 'integer))
         (contract
          (make-refinement-contract
           (list input) '() result '() refinement-effect-total)))
    ;; This would denote the outer symbolic declaration during SMT
    ;; compilation but is out of scope after deploying the closed function.
    (make-refined-definition 'bad-index contract (vector 'var 2)))
  (check "free numeric de Bruijn variable fails closed" #f))

(guard (condition
        (else (check "legacy kind aliases are rejected" #t)))
  (make-refinement-binding 'x 'anyV)
  (check "legacy kind aliases are rejected" #f))

(guard (condition
        (else (check "nonpositive default fuel is rejected" #t)))
  (parameterize ((current-refinement-fuel 0))
    (make-refinement-predicate
     'bad-default-fuel '() (uplc (con bool #t))))
  (check "nonpositive default fuel is rejected" #f))

(guard (condition
        (else (check "misordered contract options are rejected" #t)))
  (eval
   '(define/refined (bad-option-order (x integer))
      #:returns (result integer)
      #:requires ()
      #:ensures ()
      x)
   (environment '(chezscheme) '(plutuss dsl) '(plutuss refine)))
  (check "misordered contract options are rejected" #f))

;; Public collection accessors return fresh spines. Mutating one observation
;; must not alter the sealed descriptor used by later compilation.
(let* ((contract (refined-definition-contract identity-positive))
       (inputs (refinement-contract-inputs contract))
       (requires (refinement-contract-requires contract))
       (predicate-bindings (refinement-predicate-bindings positive?)))
  (set-car! inputs (make-refinement-binding 'attacker 'bool))
  (set-car! requires
            (make-refinement-clause positive? (list (uplc (con integer 1)))))
  (set-car! predicate-bindings (make-refinement-binding 'attacker 'bool))
  (check "mutating collection accessors cannot alter sealed descriptors"
         (and
          (eq? (refinement-binding-name
                (car (refinement-contract-inputs contract)))
               'x)
          (eq? (refinement-predicate-name
                (refinement-clause-predicate
                 (car (refinement-contract-requires contract))))
               'positive?)
          (eq? (refinement-binding-name
                (car (refinement-predicate-bindings positive?)))
               'x))))

(guard (condition
        (else (check "locally bound raw de Bruijn variable fails closed" #t)))
  (make-refinement-predicate
   'mixed-representation '()
   (vector 'lam "z" (vector 'var 1)))
  (check "locally bound raw de Bruijn variable fails closed" #f))

(let* ((payload (bytevector 1 2 3))
       (predicate
        (make-refinement-predicate
         'snapshotted-bytes '()
         (vector 'con (cons 'bytestring payload))))
       (before (refinement-predicate-term predicate)))
  (bytevector-u8-set! payload 0 99)
  (check "caller-owned nested bytevector is snapshotted"
         (equal? before (refinement-predicate-term predicate))))

(guard (condition
        (else (check "cyclic UPLC descriptor fails closed" #t)))
  (let* ((cycle (vector 'delay #f))
         (result (make-refinement-binding 'r 'unit))
         (contract
          (make-refinement-contract
           '() '() result '() refinement-effect-total)))
    (vector-set! cycle 1 cycle)
    (make-refined-definition 'cyclic contract cycle))
  (check "cyclic UPLC descriptor fails closed" #f))

(printf "refinement-frontend: ~a checks, ~a failures\n" checks failures)
(when (> failures 0) (exit 1))
