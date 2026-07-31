;;; Compatibility-free, read-only reporting views of verifier-owned results.
;;;
;;; The raw record constructors remain lexically private to the backend.  The
;;; canonical evidence view deliberately omits executable query objects and
;;; records that retained solver models have not been decoded or replayed.
(library (plutuss refine diagnostics)
  (export
   refinement-report display-refinement-report
   refinement-evidence-sexp refinement-evidence-string
   write-refinement-evidence)
  (import (chezscheme)
          (plutuss refine core)
          (plutuss refine workflow)
          (plutuss refine interface-entailment)
          (rename (plutuss refine backend)
                  (refinement-report backend-refinement-report)
                  (display-refinement-report
                   backend-display-refinement-report)))

  (define (refinement-report verification)
    (backend-refinement-report verification))

  (define (display-refinement-report verification)
    (backend-display-refinement-report verification))

  (define (status->evidence-kind status)
    (case status
      ((verified) 'verified)
      ((counterexample) 'violation-model)
      ((vacuous) 'vacuous)
      ((inconclusive) 'inconclusive)
      ((invalid) 'invalid)
      ((dependency-failed) 'dependency-failed)
      (else
       (assertion-violation
        'refinement-evidence-sexp
        "unsupported backend verification status" status))))

  (define (status->claim status)
    (case status
      ((verified) 'verified-for-listed-obligations)
      ((counterexample) 'violation-found-not-runtime-replayed)
      ((vacuous) 'empty-admitted-domain-no-behavior-claim)
      ((inconclusive) 'no-universal-verification-claim)
      ((invalid) 'invalid-definition-no-verification-claim)
      ((dependency-failed) 'dependency-failed-no-verification-claim)
      (else
       (assertion-violation
        'refinement-evidence-sexp
        "unsupported backend verification status" status))))

  (define (status->replay-status status)
    (if (eq? status 'counterexample) 'not-run 'not-applicable))

  (define fingerprint-kind
    'diagnostic-fnv1a-64-noncryptographic)

  (define (append-unique datums datum)
    (if (exists (lambda (existing) (equal? datum existing)) datums)
        datums
        (append datums (list datum))))

  (define (stable-union datum-lists)
    (fold-left
     (lambda (result datums)
       (fold-left
        (lambda (accumulator datum)
          (append-unique accumulator datum))
        result
        datums))
     '()
     datum-lists))

  (define (obligation-limitations obligation)
    (let* ((name (refinement-obligation-name obligation))
           (actual (refinement-obligation-actual obligation))
           (model (refinement-obligation-model obligation))
           (status-limitation
            (case actual
              ((proof-unavailable) (list 'proof-unavailable name))
              ((unknown) (list 'solver-returned-unknown name))
              ((solver-failed) (list 'solver-failed name))
              ((compiler-rejected) (list 'compiler-rejected name))
              (else #f)))
           (model-limitation
            (and (or (eq? actual 'sat) model)
                 'model-not-decoded-or-replayed)))
      (filter values (list status-limitation model-limitation))))

  (define (verification-limitations verification)
    (append
     (stable-union
      (map obligation-limitations
           (refinement-verification-obligations verification)))
     ;; Neither identity is retained by the existing backend result.  Naming
     ;; these absences is conservative; synthesizing provenance would not be.
     (list 'fingerprints-are-diagnostic-noncryptographic
           'solver-identity-not-recorded
           'artifact-identity-not-bound)))

  (define (obligation-model-role obligation model)
    (cond
     ((not model) 'none)
     ((and (eq? (refinement-obligation-expected obligation) 'sat)
           (eq? (refinement-obligation-actual obligation) 'sat))
      'domain-witness-model)
     ((and (eq? (refinement-obligation-expected obligation) 'unsat)
           (eq? (refinement-obligation-actual obligation) 'sat)
           (eq? (refinement-obligation-kind obligation) 'fuel))
      'frontier-model)
     ((and (eq? (refinement-obligation-expected obligation) 'unsat)
           (eq? (refinement-obligation-actual obligation) 'sat))
      'violation-model)
     (else 'unclassified-model)))

  (define (obligation->datum obligation)
    (let ((actual (refinement-obligation-actual obligation))
          (model (refinement-obligation-model obligation)))
      (list
       (list 'name (refinement-obligation-name obligation))
       (list 'kind (refinement-obligation-kind obligation))
       (list 'expected (refinement-obligation-expected obligation))
       (list 'actual actual)
       (list 'ok? (refinement-obligation-ok? obligation))
       (list 'detail (refinement-obligation-detail obligation))
       (list 'model model)
       (list 'model-role (obligation-model-role obligation model))
       (list 'model-replay-status
             (if model
                 'not-run
                 'not-applicable)))))

  (define (definition-fields verification)
    (let* ((definition
            (refinement-verification-definition verification))
           (status (refinement-verification-status verification)))
      (list
       (list 'name (refined-definition-name definition))
       (list 'fingerprint
             (refinement-verification-fingerprint verification))
       (list 'fingerprint-kind fingerprint-kind)
       (list 'backend-status status)
       (list 'status-origin 'refinement-backend)
       (list 'evidence-kind (status->evidence-kind status))
       (list 'claim (status->claim status))
       (list 'replay-status (status->replay-status status))
       (list 'limitations (verification-limitations verification))
       (list
        'obligations
        (map obligation->datum
             (refinement-verification-obligations verification))))))

  (define (invariant-use->datum use)
    (let ((bundle (refinement-invariant-use-bundle use)))
      (list
       (list 'phase (refinement-invariant-use-phase use))
       (list 'bundle (refinement-invariant-bundle-name bundle))
       (list 'fingerprint
             (refinement-invariant-bundle-fingerprint bundle))
       (list 'fingerprint-kind fingerprint-kind)
       (list
        'predicates
        (map refinement-predicate-name
             (refinement-invariant-bundle-predicates bundle)))
       (list
        'components
        (map refinement-invariant-bundle-name
             (refinement-invariant-bundle-components bundle))))))

  (define (case-verification->datum verification)
    (let* ((case (refinement-case-verification-case verification))
           (result (refinement-case-verification-result verification)))
      (list
       (list 'name (refinement-case-name case))
       (list 'fingerprint (refinement-case-fingerprint case))
       (list 'fingerprint-kind fingerprint-kind)
       (list
        'invariant-uses
        (map invariant-use->datum
             (refinement-case-invariant-uses case)))
       (list 'definition (definition-fields result)))))

  (define (definition-evidence verification)
    (let* ((definition
            (refinement-verification-definition verification))
           (status (refinement-verification-status verification)))
      (cons
       'plutuss-refinement-evidence
       (append
        (list
         (list 'schema-version 1)
         (list 'subject 'definition)
         (list 'name (refined-definition-name definition))
         (list 'fingerprint
               (refinement-verification-fingerprint verification))
         (list 'fingerprint-kind fingerprint-kind)
         (list 'backend-status status)
         (list 'status-origin 'refinement-backend)
         (list 'evidence-kind (status->evidence-kind status))
         (list 'claim (status->claim status))
         (list 'replay-status (status->replay-status status))
         (list 'limitations (verification-limitations verification)))
        (list
         (list
          'obligations
          (map obligation->datum
               (refinement-verification-obligations verification))))))))

  (define (violation-model-obligation? obligation)
    (let ((model (refinement-obligation-model obligation)))
      (eq? (obligation-model-role obligation model) 'violation-model)))

  (define (verification-has-violation-model? verification)
    (exists violation-model-obligation?
            (refinement-verification-obligations verification)))

  (define workflow-status-order
    '(invalid counterexample dependency-failed inconclusive vacuous verified))

  (define (status-count status statuses)
    (length (filter (lambda (candidate) (eq? status candidate)) statuses)))

  (define (workflow-claim statuses)
    (if (not
         (for-all (lambda (status) (eq? status (car statuses)))
                  (cdr statuses)))
        'mixed-case-outcomes-see-cases
        (case (car statuses)
          ((verified) 'all-cases-verified-for-listed-obligations)
          ((counterexample)
           'one-or-more-case-violations-found-not-runtime-replayed)
          ((vacuous)
           'one-or-more-case-domains-empty-no-workflow-behavior-claim)
          ((inconclusive) 'no-universal-workflow-verification-claim)
          ((invalid)
           'one-or-more-cases-invalid-no-workflow-verification-claim)
          ((dependency-failed)
           'one-or-more-case-dependencies-failed-no-workflow-verification-claim)
          (else
           (assertion-violation
            'refinement-evidence-sexp
            "unsupported workflow case status"
            (car statuses))))))

  (define (workflow-evidence verification)
    (let* ((workflow
            (refinement-workflow-verification-workflow verification))
           (case-verifications
            (refinement-workflow-verification-cases verification))
           (status
            (refinement-workflow-verification-status verification))
           (case-statuses
            (map
             (lambda (case-verification)
               (refinement-verification-status
                (refinement-case-verification-result case-verification)))
             case-verifications))
           (has-violation-model?
            (exists
             (lambda (case-verification)
               (verification-has-violation-model?
                (refinement-case-verification-result case-verification)))
             case-verifications))
           (limitations
            (append
             (stable-union
              (map
               (lambda (case-verification)
                 (verification-limitations
                  (refinement-case-verification-result case-verification)))
               case-verifications))
             (list 'cross-case-properties-not-proved))))
      (list
       'plutuss-refinement-evidence
       (list 'schema-version 1)
       (list 'subject 'workflow)
       (list 'name (refinement-workflow-name workflow))
       (list 'fingerprint (refinement-workflow-fingerprint workflow))
       (list 'fingerprint-kind fingerprint-kind)
       (list 'aggregate-status status)
       (list 'status-origin 'workflow-aggregation)
       (list 'verification-scope 'independent-case-aggregation)
       (list 'case-statuses case-statuses)
       (list
        'case-status-counts
        (map
         (lambda (child-status)
           (list child-status
                 (status-count child-status case-statuses)))
         workflow-status-order))
       (list 'evidence-kind (status->evidence-kind status))
       (list 'claim (workflow-claim case-statuses))
       (list 'replay-status
             (if has-violation-model? 'not-run 'not-applicable))
       (list 'limitations limitations)
       (list 'cases
             (map case-verification->datum case-verifications)))))

  (define (interface-binding-named name bindings)
    (find
     (lambda (binding)
       (eq? name (refinement-binding-name binding)))
     bindings))

  (define (interface-contract-bindings contract)
    (append
     (refinement-contract-inputs contract)
     (list (refinement-contract-result contract))))

  (define (interface-wiring->datum entailment)
    (let* ((source-contract
            (refined-definition-contract
             (refinement-case-definition
              (refinement-interface-entailment-source-case entailment))))
           (target-contract
            (refined-definition-contract
             (refinement-case-definition
              (refinement-interface-entailment-target-case entailment))))
           (source-bindings
            (interface-contract-bindings source-contract))
           (target-bindings
            (refinement-contract-inputs target-contract)))
      (map
       (lambda (entry)
         (let ((target
                (interface-binding-named (car entry) target-bindings))
               (source
                (interface-binding-named (cdr entry) source-bindings)))
           (list
            (list 'target (car entry))
            (list 'target-kind (refinement-binding-kind target))
            (list 'source (cdr entry))
            (list 'source-kind (refinement-binding-kind source)))))
       (refinement-interface-entailment-wiring entailment))))

  (define (interface-endpoint->datum role case verification)
    (list
     (list 'role role)
     (list 'case-name (refinement-case-name case))
     (list 'case-fingerprint (refinement-case-fingerprint case))
     (list 'case-fingerprint-kind fingerprint-kind)
     (list 'definition (definition-fields verification))))

  (define (string-prefix? prefix text)
    (and
     (<= (string-length prefix) (string-length text))
     (string=?
      prefix
      (substring text 0 (string-length prefix)))))

  (define (target-consequent-obligation-name? name)
    (or
     (string-prefix? "postcondition " name)
     (member
      name
      '("postcondition-program-does-not-error"
        "postcondition-program-is-fully-resolved"
        "postcondition-program-returns-Boolean"
        "every-successful-result-satisfies-postconditions"))))

  ;; These origins follow the exact obligation labels emitted for the private
  ;; total bridge definition. Source clauses are copied into `requires`, while
  ;; wired target clauses are rebuilt in `ensures`. A SAT well-formedness
  ;; model for an admitted source assumption is not a model of the admitted
  ;; domain and therefore must never be presented as a target entailment gap.
  (define (interface-obligation-origin obligation)
    (let ((name (refinement-obligation-name obligation))
          (kind (refinement-obligation-kind obligation)))
      (cond
       ((eq? kind 'non-vacuity) 'bridge-domain)
       ((string-prefix? "precondition " name)
        'source-interface-assumption)
       ((target-consequent-obligation-name? name)
        'target-interface-consequent)
       ((eq? kind 'soundness-gate) 'soundness-gate)
       ((or
         (string=? name "body-does-not-error")
         (string=? name "body-is-fully-resolved")
         (string=? name "every-successful-result-has-declared-kind"))
        'bridge-body)
       (else 'bridge-internal))))

  (define (interface-obligation-model-role obligation model)
    (cond
     ((not model) 'none)
     ((and
       (eq? (refinement-obligation-expected obligation) 'sat)
       (eq? (refinement-obligation-actual obligation) 'sat))
      'domain-witness-model)
     ((and
       (eq? (refinement-obligation-expected obligation) 'unsat)
       (eq? (refinement-obligation-actual obligation) 'sat)
       (eq? (refinement-obligation-kind obligation) 'fuel))
      'frontier-model)
     ((and
       (eq? (refinement-obligation-expected obligation) 'unsat)
       (eq? (refinement-obligation-actual obligation) 'sat)
       (eq?
        (interface-obligation-origin obligation)
        'source-interface-assumption))
      'interface-assumption-invalid-model)
     ((and
       (eq? (refinement-obligation-expected obligation) 'unsat)
       (eq? (refinement-obligation-actual obligation) 'sat)
       (eq?
        (interface-obligation-origin obligation)
        'target-interface-consequent))
      'interface-gap-model)
     (else 'unclassified-model)))

  (define (interface-obligation->datum obligation)
    (let ((model (refinement-obligation-model obligation)))
      (list
       (list 'name (refinement-obligation-name obligation))
       (list 'kind (refinement-obligation-kind obligation))
       (list 'origin (interface-obligation-origin obligation))
       (list 'expected (refinement-obligation-expected obligation))
       (list 'actual (refinement-obligation-actual obligation))
       (list 'ok? (refinement-obligation-ok? obligation))
       (list 'detail (refinement-obligation-detail obligation))
       (list 'model model)
       (list
        'model-role
        (interface-obligation-model-role obligation model))
       (list 'model-replay-status
             (if model 'not-run 'not-applicable)))))

  (define (interface-gap-obligation? obligation)
    (and
     (not (eq? (refinement-obligation-kind obligation) 'fuel))
     (eq? (refinement-obligation-expected obligation) 'unsat)
     (eq? (refinement-obligation-actual obligation) 'sat)
     (eq?
      (interface-obligation-origin obligation)
      'target-interface-consequent)))

  (define (interface-assumption-invalid-obligation? obligation)
    (and
     (not (eq? (refinement-obligation-kind obligation) 'fuel))
     (eq? (refinement-obligation-expected obligation) 'unsat)
     (eq? (refinement-obligation-actual obligation) 'sat)
     (eq?
      (interface-obligation-origin obligation)
      'source-interface-assumption)))

  (define (verification-has-any-model? verification)
    (exists
     (lambda (obligation)
       (and (refinement-obligation-model obligation) #t))
     (refinement-verification-obligations verification)))

  (define
    (interface-claim
     status domain-actual has-gap? has-invalid-assumption?)
    (cond
     (has-gap?
      'declared-source-interface-does-not-entail-target-precondition)
     (has-invalid-assumption?
      'source-interface-assumption-is-ill-defined-no-entailment-conclusion)
     ((eq? domain-actual 'unsat)
      'source-interface-domain-empty-no-entailment-success-claim)
     ((eq? status 'verified)
      'source-interface-entails-target-precondition-for-listed-obligations)
     ((eq? status 'counterexample)
      'one-or-more-component-violations-see-components)
     ((eq? status 'vacuous)
      'empty-component-domain-no-interface-behavior-claim)
     ((eq? status 'inconclusive)
      'no-universal-interface-entailment-claim)
     ((eq? status 'invalid)
      'invalid-component-no-interface-entailment-claim)
     ((eq? status 'dependency-failed)
      'component-dependency-failed-no-interface-entailment-claim)
     (else
      (assertion-violation
       'refinement-evidence-sexp
       "unsupported interface entailment status"
       status))))

  (define
    (interface-bridge-definition-fields
     bridge domain-actual has-gap? has-invalid-assumption?)
    (let* ((definition
            (refinement-verification-definition bridge))
           (status (refinement-verification-status bridge))
           (has-model? (verification-has-any-model? bridge))
           (limitations
            (append
             (verification-limitations bridge)
             (list
              'source-postcondition-used-as-declared-interface
              'interface-model-not-source-execution-or-ledger-replay
              'interface-assumption-model-not-an-entailment-gap
              'logical-predicate-entailment-only
              'cross-validator-execution-not-proved
              'utxo-continuity-not-modeled
              'value-conservation-not-proved
              'token-policy-not-proved
              'script-context-not-modeled
              'cross-artifact-property-not-proved
              'concrete-cek-replay-not-run
              'liveness-not-proved))))
      (list
       (list 'name (refined-definition-name definition))
       (list 'fingerprint
             (refinement-verification-fingerprint bridge))
       (list 'fingerprint-kind fingerprint-kind)
       (list 'backend-status status)
       (list 'status-origin 'refinement-backend)
       (list
        'evidence-kind
        (cond
         (has-gap? 'interface-gap-model)
         (has-invalid-assumption?
          'interface-assumption-invalid-model)
         (else (status->evidence-kind status))))
       (list
        'claim
        (interface-claim
         status domain-actual has-gap? has-invalid-assumption?))
       (list 'replay-status
             (if has-model? 'not-run 'not-applicable))
       (list 'limitations limitations)
       (list
        'obligations
        (map interface-obligation->datum
             (refinement-verification-obligations bridge))))))

  (define (interface-evidence verification)
    (let* ((entailment
            (refinement-interface-entailment-verification-entailment
             verification))
           (workflow
            (refinement-interface-entailment-workflow entailment))
           (source-case
            (refinement-interface-entailment-source-case entailment))
           (target-case
            (refinement-interface-entailment-target-case entailment))
           (source
            (refinement-interface-entailment-verification-source
             verification))
           (target
            (refinement-interface-entailment-verification-target
             verification))
           (bridge
            (refinement-interface-entailment-verification-bridge
             verification))
           (status
            (refinement-interface-entailment-verification-status
             verification))
           (domain-actual
            (refinement-interface-entailment-verification-non-vacuity-actual
             verification))
           (bridge-obligations
            (refinement-verification-obligations bridge))
           (domain-obligation
            (find
             (lambda (obligation)
               (eq?
                (refinement-obligation-kind obligation)
                'non-vacuity))
             bridge-obligations))
           (has-gap?
            (exists interface-gap-obligation? bridge-obligations))
           (has-invalid-assumption?
            (exists
             interface-assumption-invalid-obligation?
             bridge-obligations))
           (statuses
            (list
             (refinement-verification-status source)
             (refinement-verification-status target)
             (refinement-verification-status bridge)))
           (mixed?
            (not
             (for-all
              (lambda (component-status)
                (eq? component-status (car statuses)))
              (cdr statuses))))
           (has-model?
            (or
             (verification-has-any-model? source)
             (verification-has-any-model? target)
             (verification-has-any-model? bridge)))
           (limitations
            (append
             (stable-union
              (map
               verification-limitations
               (list source target bridge)))
             (list
              'source-postcondition-used-as-declared-interface
              'interface-model-not-source-execution-or-ledger-replay
              'interface-assumption-model-not-an-entailment-gap
              'logical-predicate-entailment-only
              'cross-validator-execution-not-proved
              'utxo-continuity-not-modeled
              'value-conservation-not-proved
              'token-policy-not-proved
              'script-context-not-modeled
              'cross-artifact-property-not-proved
              'concrete-cek-replay-not-run
              'liveness-not-proved))))
      (list
       'plutuss-refinement-evidence
       (list 'schema-version 1)
       (list 'subject 'interface-entailment)
       (list 'name
             (refinement-interface-entailment-name entailment))
       (list 'fingerprint
             (refinement-interface-entailment-fingerprint entailment))
       (list 'fingerprint-kind fingerprint-kind)
       (list 'aggregate-status status)
       (list 'status-origin 'interface-entailment-aggregation)
       (list 'verification-scope 'contract-interface-only)
       (list
        'workflow
        (list
         (list 'name (refinement-workflow-name workflow))
         (list 'fingerprint
               (refinement-workflow-fingerprint workflow))
         (list 'fingerprint-kind fingerprint-kind)))
       (list
        'source
        (interface-endpoint->datum 'source source-case source))
       (list
        'target
        (interface-endpoint->datum 'target target-case target))
       (list 'wiring (interface-wiring->datum entailment))
       (list
        'component-statuses
        (list
         (list 'source (car statuses))
         (list 'target (cadr statuses))
         (list 'bridge (caddr statuses))))
       (list
        'component-status-counts
        (map
         (lambda (component-status)
           (list
            component-status
            (status-count component-status statuses)))
         workflow-status-order))
       (list
        'component-status-origins
        '((source refinement-backend)
          (target refinement-backend)
          (bridge refinement-backend)))
       (list
        'bridge-domain
        (list
         (list 'obligation-kind 'non-vacuity)
         (list 'present? (and domain-obligation #t))
         (list
          'expected
          (and
           domain-obligation
           (refinement-obligation-expected domain-obligation)))
         (list 'actual domain-actual)))
       (list
        'evidence-kind
        (cond
         (has-gap? 'interface-gap-model)
         (has-invalid-assumption?
          'interface-assumption-invalid-model)
         (else (status->evidence-kind status))))
       (list 'claim
             (interface-claim
              status domain-actual has-gap?
              has-invalid-assumption?))
       (list
        'aggregate-claim
        (if mixed?
            'mixed-component-outcomes-see-source-target-bridge
            'uniform-component-outcome))
       (list 'replay-status
             (if has-model? 'not-run 'not-applicable))
       (list 'limitations limitations)
       (list
        'bridge
        (list
         (list
          'role 'bridge)
         (list
          'definition
          (interface-bridge-definition-fields
           bridge domain-actual has-gap?
           has-invalid-assumption?)))))))

  (define (refinement-evidence-sexp verification)
    (cond
     ((refinement-verification? verification)
      (definition-evidence verification))
     ((refinement-workflow-verification? verification)
      (workflow-evidence verification))
     ((refinement-interface-entailment-verification? verification)
      (interface-evidence verification))
     (else
      (assertion-violation
       'refinement-evidence-sexp
       "expected a definition, workflow, or interface verification result"
       verification))))

  (define (refinement-evidence-string verification)
    (let ((port (open-output-string)))
      (write-refinement-evidence verification port)
      (get-output-string port)))

  (define write-refinement-evidence
    (case-lambda
      ((verification)
       (write-refinement-evidence verification (current-output-port)))
      ((verification port)
       (unless (output-port? port)
         (assertion-violation
          'write-refinement-evidence "expected an output port" port))
       (write (refinement-evidence-sexp verification) port)
       (newline port)))))
