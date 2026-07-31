;;; Decoded treasury withdrawal kernel with reusable refinement inventories.
;;;
;;; This example assumes that an enclosing validator has already decoded and
;;; authenticated every scalar below.  It is not a Cardano validator,
;;; transaction model, or deployment artifact.  In particular it does not
;;; establish Datum/Redeemer/ScriptContext/Value/CBOR decoding; authentic
;;; signers, intervals, or output selection; continuing-output existence,
;;; state-thread tokens, mint/burn rules, fees, or multi-asset conservation;
;;; unique consumption, absence of double satisfaction, UTxO continuity,
;;; cross-validator execution, or whole-protocol safety; artifact, solver,
;;; cost-model, budget, proof, or deployment identity; model replay, liveness,
;;; stability, production readiness, or release readiness.
;;;
;;; `continuing-balance` is one decoded integer equality, not Cardano Value
;;; conservation.  `current-slot` is one decoded representative point, not a
;;; proof of ledger validity-interval containment.  Workflow aggregation
;;; verifies the two definitions independently; it does not prove that the
;;; preparation result reaches the commit input.
;;;
;;; Run from the repository root:
;;;   chez --script example-refinement-workflow.ss

(import (chezscheme))
(library-directories (cons "src" (library-directories)))
(import (plutuss base)
        (plutuss dsl)
        (plutuss refine)
        (plutuss smt compiler))

(z3-command "z3 -T:30 -smt2 -in")

(define-uplc-syntax (bool-and left right)
  (force
   [[[(force (builtin ifThenElse)) left]
     (delay right)]
    (delay (con bool #f))]))

(define-uplc-syntax (bool-not value)
  (force
   [[[(force (builtin ifThenElse)) value]
     (delay (con bool #f))]
    (delay (con bool #t))]))

(define-uplc-syntax (non-negative value)
  [[(builtin lessThanEqualsInteger) (con integer 0)] value])

(define-uplc-syntax (positive value)
  [[(builtin lessThanInteger) (con integer 0)] value])

(define-uplc-syntax (treasury-plan-domain available payout)
  (bool-and
   (non-negative payout)
   [[(builtin lessThanEqualsInteger) payout] available]))

(define-uplc-syntax
    (treasury-balance-conserved expected available payout)
  [[(builtin equalsInteger) expected]
   [[(builtin subtractInteger) available] payout]])

(define-uplc-syntax
    (treasury-commit-domain
     approvals threshold current valid-from valid-until
     available payout continuing)
  (bool-and
   (non-negative approvals)
   (bool-and
    (positive threshold)
    (bool-and
     (non-negative current)
     (bool-and
      (non-negative valid-from)
      (bool-and
       (non-negative valid-until)
       (bool-and
        (non-negative available)
        (bool-and
         (non-negative payout)
         (bool-and
          (non-negative continuing)
          (bool-and
           [[(builtin lessThanEqualsInteger) valid-from] valid-until]
           [[(builtin lessThanEqualsInteger) payout] available]))))))))))

(define-uplc-syntax
    (treasury-accepted
     approvals threshold current valid-from valid-until
     available payout continuing)
  (bool-and
   [[(builtin lessThanEqualsInteger) threshold] approvals]
   (bool-and
    [[(builtin lessThanEqualsInteger) valid-from] current]
    (bool-and
     [[(builtin lessThanEqualsInteger) current] valid-until]
     (treasury-balance-conserved
      continuing available payout)))))

(define-uplc-syntax
    (treasury-rejected
     approvals threshold current valid-from valid-until
     available payout continuing)
  (bool-not
   (treasury-accepted
    approvals threshold current valid-from valid-until
    available payout continuing)))

(define-refinement
    (treasury-plan-domain?
     (available-balance integer)
     (payout integer))
  (treasury-plan-domain available-balance payout))

(define-refinement
    (treasury-balance-conserved?
     (expected-continuing-balance integer)
     (available-balance integer)
     (payout integer))
  (treasury-balance-conserved
   expected-continuing-balance available-balance payout))

(define-refinement
    (treasury-commit-domain?
     (approvals integer)
     (threshold integer)
     (current-slot integer)
     (valid-from integer)
     (valid-until integer)
     (available-balance integer)
     (payout integer)
     (continuing-balance integer))
  (treasury-commit-domain
   approvals threshold current-slot valid-from valid-until
   available-balance payout continuing-balance))

(define-refinement
    (treasury-rejected?
     (approvals integer)
     (threshold integer)
     (current-slot integer)
     (valid-from integer)
     (valid-until integer)
     (available-balance integer)
     (payout integer)
     (continuing-balance integer))
  (treasury-rejected
   approvals threshold current-slot valid-from valid-until
   available-balance payout continuing-balance))

(define/refined
    (prepare-treasury-balance
     (available-balance integer)
     (payout integer))
  #:requires
  ((treasury-plan-domain? available-balance payout))
  #:returns (expected-continuing-balance integer)
  #:ensures
  ((treasury-balance-conserved?
    expected-continuing-balance available-balance payout))
  #:total
  [[(builtin subtractInteger) available-balance] payout])

(define/refined
    (commit-treasury-withdrawal
     (approvals integer)
     (threshold integer)
     (current-slot integer)
     (valid-from integer)
     (valid-until integer)
     (available-balance integer)
     (payout integer)
     (continuing-balance integer))
  #:requires
  ((treasury-commit-domain?
    approvals threshold current-slot valid-from valid-until
    available-balance payout continuing-balance))
  #:returns (accepted unit)
  #:ensures ()
  #:errors-when
  (treasury-rejected?
   approvals threshold current-slot valid-from valid-until
   available-balance payout continuing-balance)
  (force
   [[[(force (builtin ifThenElse))
      (treasury-rejected
       approvals threshold current-slot valid-from valid-until
       available-balance payout continuing-balance)]
     (delay (error))]
    (delay (con unit ()))]))

(define treasury-plan-domain-invariants
  (make-refinement-invariant-bundle
   'treasury-plan-domain-invariants
   (list treasury-plan-domain?)))

(define treasury-conservation-invariants
  (make-refinement-invariant-bundle
   'treasury-conservation-invariants
   (list treasury-balance-conserved?)))

(define treasury-commit-domain-invariants
  (make-refinement-invariant-bundle
   'treasury-commit-domain-invariants
   (list treasury-commit-domain?)))

(define treasury-rejection-invariants
  (make-refinement-invariant-bundle
   'treasury-rejection-invariants
   (list treasury-rejected?)))

(define prepare-balance-case
  (make-refinement-case
   'prepare-balance-case
   prepare-treasury-balance
   (list
    (make-refinement-invariant-use
     'requires treasury-plan-domain-invariants)
    (make-refinement-invariant-use
     'ensures treasury-conservation-invariants))))

(define commit-withdrawal-case
  (make-refinement-case
   'commit-withdrawal-case
   commit-treasury-withdrawal
   (list
    (make-refinement-invariant-use
     'requires treasury-commit-domain-invariants)
    (make-refinement-invariant-use
     'errors-when treasury-rejection-invariants))))

(define treasury-withdrawal-workflow
  (make-refinement-workflow
   'treasury-withdrawal-workflow
   (list prepare-balance-case commit-withdrawal-case)))

(define verifier (make-refinement-verifier))
(define verification
  (verify-refinement-workflow
   treasury-withdrawal-workflow verifier))
(define child-verifications
  (refinement-workflow-verification-cases verification))

(unless
 (and
  (= (length child-verifications) 2)
  (for-all
   (lambda (child)
     (eq?
      (refinement-verification-status
       (refinement-case-verification-result child))
      'inconclusive))
   child-verifications)
  (eq?
   (refinement-workflow-verification-status verification)
   'inconclusive))
 (write-refinement-evidence verification)
 (error 'example-refinement-workflow
        "expected two inconclusive independent cases"))

(define (field name fields)
  (let ((entry (assq name fields)))
    (and entry (cadr entry))))

(define evidence (refinement-evidence-sexp verification))
(define evidence-fields (cdr evidence))

(unless
 (and
  (eq? (field 'subject evidence-fields) 'workflow)
  (eq? (field 'verification-scope evidence-fields)
       'independent-case-aggregation)
  (memq
   'cross-case-properties-not-proved
   (field 'limitations evidence-fields)))
 (error 'example-refinement-workflow
        "workflow evidence overstated independent verification"))

(define (integer-application definition values)
  (refined-apply
   definition
   (map
    (lambda (value) (uplc (con integer ,value)))
    values)))

;; The caller constructs `term` before entering this guard.  The guard wraps
;; only concrete CEK evaluation and accepts only the CEK's eval-fail condition.
(define (concrete-cek-error? term)
  (guard
   (condition
    ((eval-fail? condition) #t)
    (else (raise condition)))
   (uplc-eval term)
   #f))

(define prepared
  (uplc-eval
   (integer-application
    prepare-treasury-balance '(1000 250))))

(unless
 (equal? prepared (vector 'con (cons 'integer 750)))
 (error 'example-refinement-workflow
        "unexpected prepared continuing balance" prepared))

(define accepted-inputs
  '(2 2 100 90 100 1000 250 750))
(define accepted
  (uplc-eval
   (integer-application
    commit-treasury-withdrawal accepted-inputs)))

(unless
 (equal? accepted (vector 'con (cons 'unit '())))
 (error 'example-refinement-workflow
        "inclusive treasury boundary should return Unit" accepted))

(unless
 (concrete-cek-error?
  (integer-application
   commit-treasury-withdrawal
   '(2 2 100 90 100 1000 250 751)))
 (error 'example-refinement-workflow
        "continuing balance +1 should fail"))

(unless
 (concrete-cek-error?
  (integer-application
   commit-treasury-withdrawal
   '(1 2 100 90 100 1000 250 750)))
 (error 'example-refinement-workflow
        "insufficient approval should fail"))

(unless
 (concrete-cek-error?
  (integer-application
   commit-treasury-withdrawal
   '(2 2 101 90 100 1000 250 750)))
 (error 'example-refinement-workflow
        "slot above the inclusive upper bound should fail"))

(printf "treasury workflow: ~s (two independent cases)\n"
        (refinement-workflow-verification-status verification))
(display
 "treasury concrete checks: prepare=750, boundary=Unit, balance/approval/time=error\n")
