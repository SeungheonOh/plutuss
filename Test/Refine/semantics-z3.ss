(import (chezscheme)
        (plutuss dsl)
        (plutuss refine)
        (plutuss smt compiler))

(z3-command "z3 -T:30 -smt2 -in")

(define checks 0)
(define failures 0)

(define (check-status name definition expected verifier)
  (set! checks (+ checks 1))
  (let* ((verification (verify-refined definition verifier))
         (actual (refinement-verification-status verification)))
    (unless (eq? expected actual)
      (set! failures (+ failures 1))
      (printf "FAIL ~a: expected ~s, got ~s\n" name expected actual)
      (display-refinement-report verification))
    verification))

(define (check-exact-obligation name verification obligation-name
                                expected-kind expected expected-actual)
  (set! checks (+ checks 1))
  (let ((matches
         (filter
          (lambda (obligation)
            (string=? (refinement-obligation-name obligation)
                      obligation-name))
          (refinement-verification-obligations verification))))
    (unless
     (and (= (length matches) 1)
          (let ((obligation (car matches)))
            (and (eq? (refinement-obligation-kind obligation) expected-kind)
                 (eq? (refinement-obligation-expected obligation) expected)
                 (eq? (refinement-obligation-actual obligation)
                      expected-actual)
                 (compiled-smt-query?
                  (refinement-obligation-query obligation)))))
     (set! failures (+ failures 1))
     (printf "FAIL ~a: missing or incorrect obligation ~s\n"
             name obligation-name)
     (display-refinement-report verification))))

(define-refinement (always-true? (x any))
  (con bool #t))

(define-refinement (always-false? (x integer))
  (con bool #f))

(define-refinement (not-a-boolean? (x integer))
  (con integer 1))

(define-refinement (same-int? (x integer) (y integer))
  [(builtin equalsInteger) x y])

(define-refinement (positive-int? (x integer))
  [(builtin lessThanInteger) (con integer 0) x])

(define-refinement (positive-tight? (x integer)) #:fuel 11
  [(builtin lessThanInteger) (con integer 0) x])

(define deep-effect-argument
  (uplc
   (force
    [[[(force (builtin ifThenElse))
       [(builtin equalsInteger) x (con integer 0)]]
      (delay (con integer 1))]
     (delay
      [(builtin addInteger)
       [(builtin addInteger)
        [(builtin addInteger)
         [(builtin addInteger) x (con integer 0)]
         (con integer 0)]
        (con integer 0)]
       (con integer 0)])])))

(define/refined (list-identity (xs list))
  #:requires ()
  #:returns (result list)
  #:ensures ()
  #:total
  xs)

(define/refined (list-to-integer (xs list))
  #:requires ()
  #:returns (result list)
  #:ensures ()
  #:total
  (con integer 0))

(define/refined (vacuous (x integer))
  #:requires ((always-false? x))
  #:returns (result integer)
  #:ensures ()
  #:total
  x)

(define/refined (bad-predicate-dependency (x integer))
  #:requires ((not-a-boolean? x))
  #:returns (result integer)
  #:ensures ()
  #:total
  x)

(define/refined (wrong-relation (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ((same-int? result x))
  #:total
  [(builtin addInteger) x (con integer 1)])

(define/refined (explicit-error (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:total
  (error))

(define/refined (higher-order-is-not-any (x integer))
  #:requires ()
  #:returns (result any)
  #:ensures ()
  #:total
  (lam y y))

(define/refined (non-first-order-constructor (x integer))
  #:requires ()
  #:returns (result constructor)
  #:ensures ()
  #:total
  (constr 0 (lam y y)))

(define/refined (unsupported (x bytestring))
  #:requires ()
  #:returns (result bytestring)
  #:ensures ()
  #:total
  [(builtin sha2_256) x])

;; The effect predicate is total only on integers, but the call site passes an
;; arbitrary first-order value.  Non-integers make both the effect predicate
;; and the body error.  Without a use-site argument-kind obligation those
;; inputs disappear from both the true and false error-domain partitions.
(define/refined (ill-typed-error-partition (x any))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:errors-when (positive-int? x)
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanInteger) (con integer 0) x]]
     (delay (error))]
    (delay (con integer 0))]))

;; Even when the function input kind matches, the expression passed to the
;; effect predicate can itself fail.  At x=0, both this argument and the body
;; error; a kind-only use-site check would again leave that input unclassified.
(define/refined (partial-error-domain-argument (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:errors-when
  (positive-int? [[(builtin divideInteger) (con integer 1)] x])
  [[(builtin divideInteger) (con integer 1)] x])

(define/refined (divide-may-error (x integer) (y integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:may-error
  [[(builtin divideInteger) x] y])

(define/refined (wrong-success-kind-may-error (x integer) (y integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:may-error
  (force
   [[[(force (builtin ifThenElse))
      [(builtin equalsInteger) y (con integer 0)]]
     (delay (error))]
    (delay (con bool #t))]))

(define/refined (partial-relational-postcondition (x integer) (y integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ((same-int? result x))
  #:may-error
  [[(builtin divideInteger) x] y])

(define/refined (empty-error-domain (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:errors-when (always-false? x)
  x)

(define/refined (clause-application-fuel-hole (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:errors-when (positive-tight? ,deep-effect-argument)
  (error))

(define verifier (make-refinement-verifier))

(check-status "exact list kind awaits universal coverage" list-identity
              'inconclusive verifier)
(check-status "wrong result kind is rejected" list-to-integer
              'counterexample verifier)
(check-status "empty input domain is not universal without coverage" vacuous
              'inconclusive verifier)
(check-status "non-Boolean predicate cannot become an assumption"
              bad-predicate-dependency 'dependency-failed verifier)
(check-status "relational postcondition counterexample" wrong-relation
              'counterexample verifier)
(check-status "runtime error violates total effect" explicit-error
              'counterexample verifier)
(check-status "higher-order result is outside first-order any"
              higher-order-is-not-any 'counterexample verifier)
(check-status "constructor fields must all be first-order"
              non-first-order-constructor 'counterexample verifier)
(check-status "unsupported builtin is compiler rejection" unsupported
              'invalid verifier)
(check-status "effect predicate cannot leave an untyped partition hole"
              ill-typed-error-partition 'counterexample verifier)
(check-status "effect predicate argument must be total"
              partial-error-domain-argument 'counterexample verifier)
(check-status "may-error permits errors and checks successful result kind"
              divide-may-error 'inconclusive verifier)
(check-status "may-error still rejects a wrong successful result kind"
              wrong-success-kind-may-error 'counterexample verifier)
(check-status "partial relational postconditions require proved consumer"
              partial-relational-postcondition 'invalid verifier)
(check-status "an empty exact error domain is a valid total specialization"
              empty-error-domain 'inconclusive verifier)
(define clause-application-fuel-verification
  (check-status "whole predicate application fuel is checked"
                clause-application-fuel-hole 'inconclusive verifier))
(check-exact-obligation
 "whole predicate application exposes its conservative frontier"
 clause-application-fuel-verification
 "error-domain positive-tight? application is fully resolved"
 'fuel 'unsat 'sat)

(printf "refinement-semantics-z3: ~a checks, ~a failures\n" checks failures)
(when (> failures 0) (exit 1))
