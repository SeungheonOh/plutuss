;;; Decoded batched-order routing and settlement kernel.
;;;
;;; This example assumes that an enclosing validator has already decoded and
;;; authenticated every scalar and credential below.  It is not a Cardano
;;; validator, transaction model, or deployment artifact.  In particular it
;;; does not establish Datum/Redeemer/ScriptContext/Value/CBOR decoding;
;;; authentic signers, credentials, validity intervals, indices, or output
;;; selection; continuing outputs, state-thread tokens, mint/burn rules, fees,
;;; value conservation, or multi-asset accounting; unique input consumption,
;;; absence of double satisfaction, UTxO continuity, cross-validator
;;; execution, or whole-protocol safety; artifact, solver-session, cost-model,
;;; budget, proof, or deployment identity; decoded/replayed models, liveness,
;;; stability, production readiness, or release readiness.
;;;
;;; Credential bytes are assumed authentic.  Their names do not connect them
;;; to a ScriptContext.  The interface check below covers only logical
;;; entailment between declared scalar contracts.  Its adversarial model is
;;; deliberately retained as an unreplayed `interface-gap-model`, not a
;;; runtime or Cardano transaction counterexample.
;;;
;;; Run from the repository root:
;;;   chez --script example-refinement-batched-order.ss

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

(define-uplc-syntax (bool-or left right)
  (force
   [[[(force (builtin ifThenElse)) left]
     (delay (con bool #t))]
    (delay right)]))

(define-uplc-syntax (bool-not value)
  (force
   [[[(force (builtin ifThenElse)) value]
     (delay (con bool #f))]
    (delay (con bool #t))]))

(define-uplc-syntax (non-negative value)
  [[(builtin lessThanEqualsInteger) (con integer 0)] value])

(define-uplc-syntax
    (route-request
     order-index redeemer-index expected-pool expected-batcher)
  (bool-and
   (non-negative order-index)
   (bool-and
    (non-negative redeemer-index)
    (bool-and
     [[(builtin equalsInteger) order-index] redeemer-index]
     (bool-not
      [[(builtin equalsByteString) expected-pool]
       expected-batcher])))))

(define-uplc-syntax
    (settlement-domain actual minimum current expiry)
  (bool-and
   (non-negative actual)
   (bool-and
    (non-negative minimum)
    (bool-and
     (non-negative current)
     (non-negative expiry)))))

(define-uplc-syntax
    (resolved-route
     selected-pool required-pool batcher
     resolved-index declared-index)
  (bool-and
   [[(builtin equalsByteString) selected-pool] required-pool]
   (bool-and
    (bool-not
     [[(builtin equalsByteString) required-pool] batcher])
    [[(builtin equalsInteger) resolved-index] declared-index])))

(define-uplc-syntax
    (settlement-rejected actual minimum current expiry)
  (bool-or
   [[(builtin lessThanInteger) actual] minimum]
   [[(builtin lessThanInteger) expiry] current]))

(define-refinement
    (route-request?
     (order-index integer)
     (redeemer-index integer)
     (expected-pool bytestring)
     (expected-batcher bytestring))
  (route-request
   order-index redeemer-index expected-pool expected-batcher))

(define-refinement
    (settlement-domain?
     (actual-return integer)
     (minimum-return integer)
     (current-slot integer)
     (expiry-slot integer))
  (settlement-domain
   actual-return minimum-return current-slot expiry-slot))

(define-refinement
    (resolved-route?
     (selected-pool bytestring)
     (required-pool bytestring)
     (batcher-credential bytestring)
     (resolved-index integer)
     (declared-index integer))
  (resolved-route
   selected-pool required-pool batcher-credential
   resolved-index declared-index))

(define-refinement
    (settlement-rejected?
     (actual-return integer)
     (minimum-return integer)
     (current-slot integer)
     (expiry-slot integer))
  (settlement-rejected
   actual-return minimum-return current-slot expiry-slot))

(define/refined
    (resolve-order-route
     (order-index integer)
     (redeemer-index integer)
     (expected-pool bytestring)
     (expected-batcher bytestring)
     (actual-return integer)
     (minimum-return integer)
     (current-slot integer)
     (expiry-slot integer))
  #:requires
  ((route-request?
    order-index redeemer-index expected-pool expected-batcher)
   (settlement-domain?
    actual-return minimum-return current-slot expiry-slot))
  #:returns (resolved-pool bytestring)
  #:ensures
  ((resolved-route?
    resolved-pool expected-pool expected-batcher
    redeemer-index order-index))
  #:total
  expected-pool)

(define/refined
    (settle-batched-order
     (selected-pool bytestring)
     (required-pool bytestring)
     (batcher-credential bytestring)
     (resolved-index integer)
     (declared-index integer)
     (actual-return integer)
     (minimum-return integer)
     (current-slot integer)
     (expiry-slot integer))
  #:requires
  ((resolved-route?
    selected-pool required-pool batcher-credential
    resolved-index declared-index)
   (settlement-domain?
    actual-return minimum-return current-slot expiry-slot))
  #:returns (accepted unit)
  #:ensures ()
  #:errors-when
  (settlement-rejected?
   actual-return minimum-return current-slot expiry-slot)
  (force
   [[[(force (builtin ifThenElse))
      (settlement-rejected
       actual-return minimum-return current-slot expiry-slot)]
     (delay (error))]
    (delay (con unit ()))]))

(define route-request-invariants
  (make-refinement-invariant-bundle
   'route-request-invariants
   (list route-request?)))

(define settlement-domain-invariants
  (make-refinement-invariant-bundle
   'settlement-domain-invariants
   (list settlement-domain?)))

(define resolved-route-invariants
  (make-refinement-invariant-bundle
   'resolved-route-invariants
   (list resolved-route?)))

(define settlement-rejection-invariants
  (make-refinement-invariant-bundle
   'settlement-rejection-invariants
   (list settlement-rejected?)))

(define route-source-domain-invariants
  (compose-refinement-invariant-bundles
   'route-source-domain-invariants
   (list
    route-request-invariants
    settlement-domain-invariants)))

(define settlement-input-invariants
  (compose-refinement-invariant-bundles
   'settlement-input-invariants
   (list
    resolved-route-invariants
    settlement-domain-invariants)))

(define resolve-route-case
  (make-refinement-case
   'resolve-route-case
   resolve-order-route
   (list
    (make-refinement-invariant-use
     'requires route-source-domain-invariants)
    (make-refinement-invariant-use
     'ensures resolved-route-invariants))))

(define settle-order-case
  (make-refinement-case
   'settle-order-case
   settle-batched-order
   (list
    (make-refinement-invariant-use
     'requires settlement-input-invariants)
    (make-refinement-invariant-use
     'errors-when settlement-rejection-invariants))))

(define batched-order-workflow
  (make-refinement-workflow
   'batched-order-workflow
   (list resolve-route-case settle-order-case)))

(define verifier (make-refinement-verifier))
(define workflow-verification
  (verify-refinement-workflow batched-order-workflow verifier))
(define workflow-children
  (refinement-workflow-verification-cases workflow-verification))

(unless
 (and
  (= (length workflow-children) 2)
  (for-all
   (lambda (child)
     (eq?
      (refinement-verification-status
       (refinement-case-verification-result child))
      'inconclusive))
   workflow-children)
  (eq?
   (refinement-workflow-verification-status workflow-verification)
   'inconclusive))
 (write-refinement-evidence workflow-verification)
 (error 'example-refinement-batched-order
        "expected two inconclusive workflow cases"))

(define honest-wiring
  '((selected-pool . resolved-pool)
    (required-pool . expected-pool)
    (batcher-credential . expected-batcher)
    (resolved-index . redeemer-index)
    (declared-index . order-index)
    (actual-return . actual-return)
    (minimum-return . minimum-return)
    (current-slot . current-slot)
    (expiry-slot . expiry-slot)))

(define honest-interface
  (make-refinement-interface-entailment
   'honest-batched-order-route
   batched-order-workflow
   resolve-route-case
   settle-order-case
   honest-wiring))

(define honest-verification
  (verify-refinement-interface-entailment
   honest-interface workflow-verification verifier))
(define honest-bridge
  (refinement-interface-entailment-verification-bridge
   honest-verification))
(define honest-evidence
  (refinement-evidence-sexp honest-verification))

(define (contains-symbol? datum target)
  (cond
   ((symbol? datum) (eq? datum target))
   ((pair? datum)
    (or
     (contains-symbol? (car datum) target)
     (contains-symbol? (cdr datum) target)))
   ((vector? datum)
    (exists
     (lambda (item) (contains-symbol? item target))
     (vector->list datum)))
   (else #f)))

(unless
 (and
  (eq? (refinement-verification-status honest-bridge)
       'inconclusive)
  (eq?
   (refinement-interface-entailment-verification-status
    honest-verification)
   'inconclusive)
  (eq?
   (refinement-interface-entailment-verification-non-vacuity-actual
    honest-verification)
   'sat)
  (not (contains-symbol? honest-evidence 'interface-gap-model)))
 (write-refinement-evidence honest-verification)
 (error 'example-refinement-batched-order
        "honest route should be SAT and coverage-gated without a gap"))

;; Only the selected pool and batcher source slots are exchanged.  This
;; descriptor remains complete, injective, result-using, and kind-correct.
(define credential-swap-wiring
  '((selected-pool . expected-batcher)
    (required-pool . expected-pool)
    (batcher-credential . resolved-pool)
    (resolved-index . redeemer-index)
    (declared-index . order-index)
    (actual-return . actual-return)
    (minimum-return . minimum-return)
    (current-slot . current-slot)
    (expiry-slot . expiry-slot)))

(define credential-swap-interface
  (make-refinement-interface-entailment
   'credential-swapped-batched-order-route
   batched-order-workflow
   resolve-route-case
   settle-order-case
   credential-swap-wiring))

(define credential-swap-verification
  (verify-refinement-interface-entailment
   credential-swap-interface workflow-verification verifier))
(define credential-swap-bridge
  (refinement-interface-entailment-verification-bridge
   credential-swap-verification))
(define credential-swap-evidence
  (refinement-evidence-sexp credential-swap-verification))

(define (field name fields)
  (let ((entry (assq name fields)))
    (and entry (cadr entry))))

(define credential-swap-fields
  (cdr credential-swap-evidence))
(define credential-swap-bridge-evidence
  (field 'bridge credential-swap-fields))
(define credential-swap-bridge-definition
  (field 'definition credential-swap-bridge-evidence))
(define credential-swap-obligations
  (field 'obligations credential-swap-bridge-definition))
(define target-gap-obligation
  (find
   (lambda (obligation)
     (and
      (eq? (field 'origin obligation)
           'target-interface-consequent)
      (eq? (field 'model-role obligation)
           'interface-gap-model)
      (eq? (field 'expected obligation) 'unsat)
      (eq? (field 'actual obligation) 'sat)
      (string? (field 'model obligation))
      (> (string-length (field 'model obligation)) 0)))
   credential-swap-obligations))

(unless
 (and
  (eq? (refinement-verification-status credential-swap-bridge)
       'counterexample)
  (eq?
   (refinement-interface-entailment-verification-status
    credential-swap-verification)
   'counterexample)
  (eq?
   (refinement-interface-entailment-verification-non-vacuity-actual
    credential-swap-verification)
   'sat)
  (eq? (field 'evidence-kind credential-swap-fields)
       'interface-gap-model)
  (eq?
   (field 'claim credential-swap-fields)
   'declared-source-interface-does-not-entail-target-precondition)
  (eq? (field 'replay-status credential-swap-fields) 'not-run)
  target-gap-obligation
  (not
   (contains-symbol?
    credential-swap-evidence
    'interface-assumption-invalid-model))
  (not
   (contains-symbol?
    credential-swap-evidence 'runtime-counterexample))
  (not
   (contains-symbol?
    credential-swap-evidence
    'cardano-transaction-counterexample)))
 (write-refinement-evidence credential-swap-verification)
 (error 'example-refinement-batched-order
        "credential swap was not an unreplayed target-interface gap"))

(define pool-credential (->bytes "aa"))
(define batcher-credential (->bytes "bb"))

(define (integer-term value)
  (uplc (con integer ,value)))

(define
  (settlement-application
   selected required batcher
   resolved-index declared-index
   actual minimum current expiry)
  (refined-apply
   settle-batched-order
   (list
    (uplc (con bytestring ,selected))
    (uplc (con bytestring ,required))
    (uplc (con bytestring ,batcher))
    (integer-term resolved-index)
    (integer-term declared-index)
    (integer-term actual)
    (integer-term minimum)
    (integer-term current)
    (integer-term expiry))))

;; The caller constructs `term` before entering this guard.  The guard wraps
;; only concrete CEK evaluation and accepts only the CEK's eval-fail condition.
(define (concrete-cek-error? term)
  (guard
   (condition
    ((eval-fail? condition) #t)
    (else (raise condition)))
   (uplc-eval term)
   #f))

(define exact-boundary-result
  (uplc-eval
   (settlement-application
    pool-credential pool-credential batcher-credential
    7 7 100 100 50 50)))

(unless
 (equal? exact-boundary-result
         (vector 'con (cons 'unit '())))
 (error 'example-refinement-batched-order
        "exact amount/time boundaries should return Unit"
        exact-boundary-result))

(unless
 (concrete-cek-error?
  (settlement-application
   pool-credential pool-credential batcher-credential
   7 7 99 100 50 50))
 (error 'example-refinement-batched-order
        "return below the declared minimum should fail"))

(unless
 (concrete-cek-error?
  (settlement-application
   pool-credential pool-credential batcher-credential
   7 7 100 100 51 50))
 (error 'example-refinement-batched-order
        "settlement after expiry should fail"))

(printf
 "batched order: workflow=~s honest=~s swapped=~s\n"
 (refinement-workflow-verification-status workflow-verification)
 (refinement-interface-entailment-verification-status
  honest-verification)
 (refinement-interface-entailment-verification-status
  credential-swap-verification))
(display
 "batched-order concrete checks: exact boundaries=Unit, minimum/expiry=error\n")
(display
 "credential swap evidence: interface-gap-model, replay=not-run\n")
