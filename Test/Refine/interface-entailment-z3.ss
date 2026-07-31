#!/usr/bin/env chez --script
(import (chezscheme)
        (plutuss))

(z3-command "z3 -T:30 -smt2 -in")

(define checks 0)

(define (check name condition)
  (set! checks (+ checks 1))
  (unless condition
    (error 'interface-entailment-z3 name)))

(define (rejected? thunk)
  (guard (condition (else #t))
    (thunk)
    #f))

(define (field name fields)
  (let ((entry (assq name fields)))
    (and entry (cadr entry))))

(define (contains-symbol? datum target)
  (cond
   ((symbol? datum) (eq? datum target))
   ((pair? datum)
    (or (contains-symbol? (car datum) target)
        (contains-symbol? (cdr datum) target)))
   ((vector? datum)
    (exists
     (lambda (item) (contains-symbol? item target))
     (vector->list datum)))
   (else #f)))

(define-uplc-syntax (bool-not value)
  (force
   [[[(force (builtin ifThenElse)) value]
     (delay (con bool #f))]
    (delay (con bool #t))]))

(define-refinement (same? (left integer) (right integer))
  [(builtin equalsInteger) left right])

(define-refinement (different? (left integer) (right integer))
  (bool-not [(builtin equalsInteger) left right]))

(define-refinement (positive? (value integer))
  [(builtin lessThanInteger) (con integer 0) value])

(define-refinement (always-integer? (value integer))
  (con bool #t))

(define-refinement (accept-any? (value any))
  (con bool #t))

(define-refinement (accept-bytes? (value bytestring))
  (con bool #t))

(define/refined (produce-state (old integer) (config integer))
  #:requires ()
  #:returns (next integer)
  #:ensures ((same? next config))
  #:total
  config)

(define/refined (consume-state (state integer) (required-config integer))
  ;; The inner binder deliberately collides with the source result name.
  ;; Lexical bridge application must not capture the wired `next` value.
  #:requires
  ((same? [(lam next state) (con integer 0)] required-config))
  #:returns (accepted unit)
  #:ensures ()
  #:total
  (con unit ()))

(define same-bundle
  (make-refinement-invariant-bundle 'same-integer (list same?)))
(define source-case
  (make-refinement-case
   'produce-state-case produce-state
   (list
    (make-refinement-invariant-use 'ensures same-bundle))))
(define target-case
  (make-refinement-case
   'consume-state-case consume-state
   (list
    (make-refinement-invariant-use 'requires same-bundle))))
(define workflow
  (make-refinement-workflow
   'state-handoff (list source-case target-case)))

;; Caller order is reversed. The descriptor must store target declaration
;; order and must isolate itself from subsequent list mutation.
(define requested-good-wiring
  (list (cons 'required-config 'config)
        (cons 'state 'next)))
(define compatible
  (make-refinement-interface-entailment
   'compatible-state-handoff
   workflow source-case target-case requested-good-wiring))
(set-car! requested-good-wiring (cons 'attacker 'attacker))

(define verifier (make-refinement-verifier))
(define workflow-result
  (verify-refinement-workflow workflow verifier))
(define compatible-result
  (verify-refinement-interface-entailment
   compatible workflow-result verifier))
(define compatible-bridge
  (refinement-interface-entailment-verification-bridge compatible-result))
(define compatible-obligations
  (refinement-verification-obligations compatible-bridge))
(define compatible-evidence
  (refinement-evidence-sexp compatible-result))

(check
 "compatible lexical interface is SAT and remains coverage-gated"
 (and
  (equal?
   (refinement-interface-entailment-wiring compatible)
   '((state . next) (required-config . config)))
  (eq?
   (refinement-interface-entailment-verification-non-vacuity-actual
    compatible-result)
   'sat)
  (eq?
   (refinement-verification-status compatible-bridge)
   'inconclusive)
  (eq?
   (refinement-interface-entailment-verification-status compatible-result)
   'inconclusive)
  (for-all
   (lambda (obligation)
     (or
      (refinement-obligation-ok? obligation)
      (and
       (eq? (refinement-obligation-kind obligation) 'soundness-gate)
       (eq?
        (refinement-obligation-actual obligation)
        'proof-unavailable))))
   compatible-obligations)
  (eq? (field 'subject (cdr compatible-evidence))
       'interface-entailment)
  (eq? (field 'verification-scope (cdr compatible-evidence))
       'contract-interface-only)
  (eq?
   (field
    'name
    (field 'workflow (cdr compatible-evidence)))
   'state-handoff)))

;; Both pairs have the same predicate descriptor and integer kinds. Only the
;; explicit old/result wiring is swapped.
(define swapped
  (make-refinement-interface-entailment
   'swapped-old-and-result
   workflow source-case target-case
   '((state . old)
     (required-config . next))))
(define swapped-result
  (verify-refinement-interface-entailment
   swapped workflow-result verifier))
(define swapped-bridge
  (refinement-interface-entailment-verification-bridge swapped-result))
(define swapped-obligations
  (refinement-verification-obligations swapped-bridge))
(define gap-obligation
  (find
   (lambda (obligation)
     (and
      (not (eq? (refinement-obligation-kind obligation) 'fuel))
      (eq? (refinement-obligation-expected obligation) 'unsat)
      (eq? (refinement-obligation-actual obligation) 'sat)))
   swapped-obligations))
(define swapped-evidence
  (refinement-evidence-sexp swapped-result))
(define swapped-fields (cdr swapped-evidence))
(define source-evidence (field 'source swapped-fields))
(define target-evidence (field 'target swapped-fields))
(define bridge-evidence (field 'bridge swapped-fields))
(define source-definition-evidence
  (field 'definition source-evidence))
(define target-definition-evidence
  (field 'definition target-evidence))
(define bridge-definition-evidence
  (field 'definition bridge-evidence))

;; A partial application copied into the source-interface assumptions can have
;; a SAT totality counterexample without refuting an always-true target. That
;; model is outside D and must not be classified as an interface gap.
(define/refined (partial-source-promise (seed integer))
  #:requires ()
  #:returns (next integer)
  #:ensures
  ((positive? [[(builtin divideInteger) (con integer 1)] next]))
  #:total
  (con integer 1))
(define/refined (always-true-consumer (value integer))
  #:requires ((always-integer? value))
  #:returns (accepted unit)
  #:ensures ()
  #:total
  (con unit ()))
(define positive-bundle
  (make-refinement-invariant-bundle 'positive (list positive?)))
(define always-bundle
  (make-refinement-invariant-bundle
   'always-integer (list always-integer?)))
(define partial-source-case
  (make-refinement-case
   'partial-source-case partial-source-promise
   (list
    (make-refinement-invariant-use 'ensures positive-bundle))))
(define always-target-case
  (make-refinement-case
   'always-target-case always-true-consumer
   (list
    (make-refinement-invariant-use 'requires always-bundle))))
(define partial-workflow
  (make-refinement-workflow
   'partial-assumption-handoff
   (list partial-source-case always-target-case)))
(define partial-entailment
  (make-refinement-interface-entailment
   'partial-assumption
   partial-workflow partial-source-case always-target-case
   '((value . next))))
(define partial-workflow-result
  (verify-refinement-workflow partial-workflow verifier))
(define partial-result
  (verify-refinement-interface-entailment
   partial-entailment partial-workflow-result verifier))
(define partial-bridge
  (refinement-interface-entailment-verification-bridge partial-result))
(define partial-evidence
  (refinement-evidence-sexp partial-result))
(define partial-fields (cdr partial-evidence))
(define partial-bridge-evidence
  (field 'bridge partial-fields))
(define partial-bridge-definition-evidence
  (field 'definition partial-bridge-evidence))
(define partial-assumption-obligation-evidence
  (find
   (lambda (obligation)
     (eq?
      (field 'model-role obligation)
      'interface-assumption-invalid-model))
   (field 'obligations partial-bridge-definition-evidence)))

(check
 "interface gaps are distinct from ill-defined source assumptions"
 (and
  (eq? (refinement-verification-status swapped-bridge) 'counterexample)
  (eq?
   (refinement-interface-entailment-verification-status swapped-result)
   'counterexample)
  (eq?
   (refinement-interface-entailment-verification-non-vacuity-actual
    swapped-result)
   'sat)
  gap-obligation
  (string? (refinement-obligation-model gap-obligation))
  (eq? (field 'evidence-kind swapped-fields) 'interface-gap-model)
  (eq?
   (field 'claim swapped-fields)
   'declared-source-interface-does-not-entail-target-precondition)
  (eq? (field 'replay-status swapped-fields) 'not-run)
  (contains-symbol? swapped-evidence 'interface-gap-model)
  (= (length (field 'obligations source-definition-evidence))
     (length
      (refinement-verification-obligations
       (refinement-interface-entailment-verification-source
        swapped-result))))
  (= (length (field 'obligations target-definition-evidence))
     (length
      (refinement-verification-obligations
       (refinement-interface-entailment-verification-target
        swapped-result))))
  (= (length (field 'obligations bridge-definition-evidence))
     (length swapped-obligations))
  (not (contains-symbol? swapped-evidence 'runtime-counterexample))
  (not (contains-symbol? swapped-evidence
                         'cardano-transaction-counterexample))
  (eq?
   (refinement-verification-status
    (refinement-interface-entailment-verification-source
     partial-result))
   'inconclusive)
  (eq?
   (refinement-verification-status
    (refinement-interface-entailment-verification-target
     partial-result))
   'inconclusive)
  (eq? (refinement-verification-status partial-bridge) 'counterexample)
  (eq?
   (refinement-interface-entailment-verification-non-vacuity-actual
    partial-result)
   'sat)
  (eq?
   (field 'evidence-kind partial-fields)
   'interface-assumption-invalid-model)
  (eq?
   (field 'claim partial-fields)
   'source-interface-assumption-is-ill-defined-no-entailment-conclusion)
  (contains-symbol?
   partial-evidence 'interface-assumption-invalid-model)
  (not (contains-symbol? partial-evidence 'interface-gap-model))
  partial-assumption-obligation-evidence
  (eq?
   (field 'origin partial-assumption-obligation-evidence)
   'source-interface-assumption)))

(define/refined
    (contradictory-producer (old integer) (config integer))
  #:requires ((same? old config))
  #:returns (next integer)
  #:ensures ((different? old config))
  #:total
  old)
(define different-bundle
  (make-refinement-invariant-bundle
   'different-integer (list different?)))
(define contradictory-case
  (make-refinement-case
   'contradictory-producer-case contradictory-producer
   (list
    (make-refinement-invariant-use 'requires same-bundle)
    (make-refinement-invariant-use 'ensures different-bundle))))
(define contradictory-workflow
  (make-refinement-workflow
   'contradictory-handoff
   (list contradictory-case target-case)))
(define contradictory-entailment
  (make-refinement-interface-entailment
   'contradictory-interface
   contradictory-workflow contradictory-case target-case
   '((state . next)
     (required-config . config))))
(define contradictory-workflow-result
  (verify-refinement-workflow contradictory-workflow verifier))
(define contradictory-result
  (verify-refinement-interface-entailment
   contradictory-entailment contradictory-workflow-result verifier))
(define contradictory-bridge
  (refinement-interface-entailment-verification-bridge
   contradictory-result))
(define contradictory-evidence
  (refinement-evidence-sexp contradictory-result))

(check
 "empty source interface domain is exposed without manufactured success"
 (and
  (eq?
   (refinement-interface-entailment-verification-non-vacuity-actual
    contradictory-result)
   'unsat)
  (eq? (refinement-verification-status contradictory-bridge)
       'inconclusive)
  (not
   (memq
    (refinement-interface-entailment-verification-status
     contradictory-result)
    '(verified vacuous)))
  (eq?
   (field 'claim (cdr contradictory-evidence))
   'source-interface-domain-empty-no-entailment-success-claim)
  (eq?
   (field
    'actual
    (field 'bridge-domain (cdr contradictory-evidence)))
   'unsat)))

(define/refined (any-producer (seed any))
  #:requires ()
  #:returns (next any)
  #:ensures ((accept-any? next))
  #:total
  seed)
(define/refined (any-consumer (value any))
  #:requires ((accept-any? value))
  #:returns (accepted unit)
  #:ensures ()
  #:total
  (con unit ()))
(define any-bundle
  (make-refinement-invariant-bundle 'accept-any (list accept-any?)))
(define any-source-case
  (make-refinement-case
   'any-producer-case any-producer
   (list (make-refinement-invariant-use 'ensures any-bundle))))
(define any-target-case
  (make-refinement-case
   'any-consumer-case any-consumer
   (list (make-refinement-invariant-use 'requires any-bundle))))
(define any-workflow
  (make-refinement-workflow
   'any-handoff (list any-source-case any-target-case)))

(define/refined (bytes-consumer (payload bytestring))
  #:requires ((accept-bytes? payload))
  #:returns (accepted unit)
  #:ensures ()
  #:total
  (con unit ()))
(define bytes-bundle
  (make-refinement-invariant-bundle
   'accept-bytes (list accept-bytes?)))
(define bytes-target-case
  (make-refinement-case
   'bytes-consumer-case bytes-consumer
   (list
    (make-refinement-invariant-use 'requires bytes-bundle))))
(define mismatch-workflow
  (make-refinement-workflow
   'kind-mismatch-handoff (list source-case bytes-target-case)))

(check
 "malformed and unsafe wiring is rejected as one construction boundary"
 (and
  (rejected?
   (lambda ()
     (make-refinement-interface-entailment
      'malformed workflow source-case target-case
      '((state next) (required-config . config)))))
  (rejected?
   (lambda ()
     (make-refinement-interface-entailment
      'missing workflow source-case target-case
      '((state . next)))))
  (rejected?
   (lambda ()
     (make-refinement-interface-entailment
      'duplicate workflow source-case target-case
      '((state . next)
        (state . old)
        (required-config . config)))))
  (rejected?
   (lambda ()
     (make-refinement-interface-entailment
      'unknown-target workflow source-case target-case
      '((state . next)
        (ghost . config)))))
  (rejected?
   (lambda ()
     (make-refinement-interface-entailment
      'unknown-source workflow source-case target-case
      '((state . next)
        (required-config . ghost)))))
  (rejected?
   (lambda ()
     (make-refinement-interface-entailment
      'aliased workflow source-case target-case
      '((state . next)
        (required-config . next)))))
  (rejected?
   (lambda ()
     (make-refinement-interface-entailment
      'result-free workflow source-case target-case
      '((state . old)
        (required-config . config)))))
  (rejected?
   (lambda ()
     (make-refinement-interface-entailment
      'any-kind any-workflow any-source-case any-target-case
      '((value . next)))))
  (rejected?
   (lambda ()
     (make-refinement-interface-entailment
      'kind-mismatch mismatch-workflow source-case bytes-target-case
      '((payload . next)))))))

(printf "refinement interface-entailment Z3 checks passed (~a checks)\n"
        checks)
