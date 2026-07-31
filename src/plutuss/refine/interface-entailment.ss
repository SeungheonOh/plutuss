;;; Explicit entailment between two refinement workflow interfaces.
;;;
;;; A descriptor names exact source and target cases plus a total, injective
;;; variable wiring.  Verification reuses the ordinary refinement backend by
;;; constructing a private Unit-valued definition whose admitted domain is the
;;; source pre/post interface and whose postconditions are the wired target
;;; preconditions.
(library (plutuss refine interface-entailment)
  (export
   refinement-interface-entailment?
   make-refinement-interface-entailment
   refinement-interface-entailment-name
   refinement-interface-entailment-workflow
   refinement-interface-entailment-source-case
   refinement-interface-entailment-target-case
   refinement-interface-entailment-wiring
   refinement-interface-entailment-fingerprint
   refinement-interface-entailment-verification?
   refinement-interface-entailment-verification-entailment
   refinement-interface-entailment-verification-workflow
   refinement-interface-entailment-verification-source
   refinement-interface-entailment-verification-target
   refinement-interface-entailment-verification-bridge
   refinement-interface-entailment-verification-status
   refinement-interface-entailment-verification-non-vacuity-actual
   verify-refinement-interface-entailment)
  (import (chezscheme)
          (plutuss refine core)
          (plutuss refine backend)
          (plutuss refine workflow))

  (define (normalize-interface-name value who)
    (let ((name
           (cond
            ((symbol? value) value)
            ((string? value) (string->symbol value))
            (else
             (assertion-violation
              who "expected a symbol or string name" value)))))
      (when (zero? (string-length (symbol->string name)))
        (assertion-violation who "empty names are not accepted" value))
      name))

  (define (identity-member? value values)
    (exists (lambda (candidate) (eq? value candidate)) values))

  (define (binding-named name bindings)
    (find
     (lambda (binding)
       (eq? name (refinement-binding-name binding)))
     bindings))

  (define (contract-bindings contract)
    (append
     (refinement-contract-inputs contract)
     (list (refinement-contract-result contract))))

  (define (copy-wiring wiring)
    (map (lambda (entry) (cons (car entry) (cdr entry))) wiring))

  (define (validate-interface-endpoints workflow source-case target-case)
    (unless (refinement-workflow? workflow)
      (assertion-violation
       'make-refinement-interface-entailment
       "expected a refinement workflow" workflow))
    (unless (refinement-case? source-case)
      (assertion-violation
       'make-refinement-interface-entailment
       "expected a source refinement case" source-case))
    (unless (refinement-case? target-case)
      (assertion-violation
       'make-refinement-interface-entailment
       "expected a target refinement case" target-case))
    (when (eq? source-case target-case)
      (assertion-violation
       'make-refinement-interface-entailment
       "source and target cases must be distinct"))
    (let ((workflow-cases (refinement-workflow-cases workflow)))
      (unless (identity-member? source-case workflow-cases)
        (assertion-violation
         'make-refinement-interface-entailment
         "source case is not an exact member of the workflow"
         (refinement-case-name source-case)))
      (unless (identity-member? target-case workflow-cases)
        (assertion-violation
         'make-refinement-interface-entailment
         "target case is not an exact member of the workflow"
         (refinement-case-name target-case))))
    (let* ((source-definition
            (refinement-case-definition source-case))
           (target-definition
            (refinement-case-definition target-case))
           (source-contract
            (refined-definition-contract source-definition))
           (target-contract
            (refined-definition-contract target-definition)))
      (when (eq? source-definition target-definition)
        (assertion-violation
         'make-refinement-interface-entailment
         "source and target definitions must be distinct"))
      (unless
          (eq?
           (refinement-effect-tag
            (refinement-contract-effect source-contract))
           'total)
        (assertion-violation
         'make-refinement-interface-entailment
         "source definition must have total effect"
         (refined-definition-name source-definition)))
      (when (null? (refinement-contract-ensures source-contract))
        (assertion-violation
         'make-refinement-interface-entailment
         "source definition must declare at least one postcondition"
         (refined-definition-name source-definition)))
      (when (null? (refinement-contract-requires target-contract))
        (assertion-violation
         'make-refinement-interface-entailment
         "target definition must declare at least one precondition"
         (refined-definition-name target-definition)))))

  (define (validate-and-canonicalize-wiring source-case target-case wiring)
    (unless (and (list? wiring)
                 (andmap
                  (lambda (entry)
                    (and (pair? entry)
                         (symbol? (car entry))
                         (symbol? (cdr entry))))
                  wiring))
      (assertion-violation
       'make-refinement-interface-entailment
       "wiring must be a proper association list of symbol pairs"
       wiring))
    (let* ((source-contract
            (refined-definition-contract
             (refinement-case-definition source-case)))
           (target-contract
            (refined-definition-contract
             (refinement-case-definition target-case)))
           (source-bindings (contract-bindings source-contract))
           (source-result
            (refinement-contract-result source-contract))
           (source-result-name
            (refinement-binding-name source-result))
           (target-bindings
            (refinement-contract-inputs target-contract))
           (target-names
            (map refinement-binding-name target-bindings)))
      (let loop ((remaining wiring)
                 (seen-targets '())
                 (seen-sources '())
                 (uses-result? #f))
        (if (null? remaining)
            (begin
              (unless (= (length seen-targets) (length target-names))
                (assertion-violation
                 'make-refinement-interface-entailment
                 "wiring must map every target input exactly once"
                 target-names
                 (reverse seen-targets)))
              (unless uses-result?
                (assertion-violation
                 'make-refinement-interface-entailment
                 "wiring must use the source result"))
              (map
               (lambda (target-binding)
                 (let* ((target-name
                         (refinement-binding-name target-binding))
                        (entry (assq target-name wiring)))
                   ;; Completeness above guarantees this exact entry.
                   (cons target-name (cdr entry))))
               target-bindings))
            (let* ((entry (car remaining))
                   (target-name (car entry))
                   (source-name (cdr entry))
                   (target-binding
                    (binding-named target-name target-bindings))
                   (source-binding
                    (binding-named source-name source-bindings)))
              (unless target-binding
                (assertion-violation
                 'make-refinement-interface-entailment
                 "unknown target input in wiring"
                 target-name))
              (when (memq target-name seen-targets)
                (assertion-violation
                 'make-refinement-interface-entailment
                 "duplicate target input in wiring"
                 target-name))
              (unless source-binding
                (assertion-violation
                 'make-refinement-interface-entailment
                 "unknown source slot in wiring"
                 source-name))
              (when (memq source-name seen-sources)
                (assertion-violation
                 'make-refinement-interface-entailment
                 "one source slot cannot fill multiple target inputs"
                 source-name))
              (let ((target-kind
                     (refinement-binding-kind target-binding))
                    (source-kind
                     (refinement-binding-kind source-binding)))
                (when (or (eq? target-kind 'any)
                          (eq? source-kind 'any))
                  (assertion-violation
                   'make-refinement-interface-entailment
                   "wiring kinds must be concrete and non-any"
                   target-name target-kind source-name source-kind))
                (unless (eq? target-kind source-kind)
                  (assertion-violation
                   'make-refinement-interface-entailment
                   "wired source and target kinds must match exactly"
                   target-name target-kind source-name source-kind)))
              (loop
               (cdr remaining)
               (cons target-name seen-targets)
               (cons source-name seen-sources)
               (or uses-result?
                   (eq? source-name source-result-name))))))))

  (define (interface-fingerprint name workflow source-case target-case wiring)
    (let* ((source-contract
            (refined-definition-contract
             (refinement-case-definition source-case)))
           (target-contract
            (refined-definition-contract
             (refinement-case-definition target-case)))
           (source-bindings (contract-bindings source-contract))
           (target-bindings
            (refinement-contract-inputs target-contract)))
      (refinement-object-fingerprint
       (list
        'refinement-interface-entailment
        name
        (list
         (refinement-workflow-name workflow)
         (refinement-workflow-fingerprint workflow))
        (list
         (refinement-case-name source-case)
         (refinement-case-fingerprint source-case)
         (refined-definition-fingerprint
          (refinement-case-definition source-case)))
        (list
         (refinement-case-name target-case)
         (refinement-case-fingerprint target-case)
         (refined-definition-fingerprint
          (refinement-case-definition target-case)))
        (map
         (lambda (entry)
           (let ((target
                  (binding-named (car entry) target-bindings))
                 (source
                  (binding-named (cdr entry) source-bindings)))
             (list
              (car entry) (refinement-binding-kind target)
              (cdr entry) (refinement-binding-kind source))))
         wiring)))))

  (define-record-type
      (refinement-interface-entailment
       %make-refinement-interface-entailment
       refinement-interface-entailment?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable name %refinement-interface-entailment-name)
     (immutable workflow %refinement-interface-entailment-workflow)
     (immutable source-case %refinement-interface-entailment-source-case)
     (immutable target-case %refinement-interface-entailment-target-case)
     (immutable wiring %refinement-interface-entailment-wiring)
     (immutable fingerprint %refinement-interface-entailment-fingerprint)))

  (define
    (make-refinement-interface-entailment
     name workflow source-case target-case wiring)
    (validate-interface-endpoints workflow source-case target-case)
    (let* ((normalized
            (normalize-interface-name
             name 'make-refinement-interface-entailment))
           (canonical
            (validate-and-canonicalize-wiring
             source-case target-case wiring)))
      (%make-refinement-interface-entailment
       normalized workflow source-case target-case (copy-wiring canonical)
       (interface-fingerprint
        normalized workflow source-case target-case canonical))))

  (define (refinement-interface-entailment-name entailment)
    (%refinement-interface-entailment-name entailment))

  (define (refinement-interface-entailment-workflow entailment)
    (%refinement-interface-entailment-workflow entailment))

  (define (refinement-interface-entailment-source-case entailment)
    (%refinement-interface-entailment-source-case entailment))

  (define (refinement-interface-entailment-target-case entailment)
    (%refinement-interface-entailment-target-case entailment))

  (define (refinement-interface-entailment-wiring entailment)
    (copy-wiring (%refinement-interface-entailment-wiring entailment)))

  (define (refinement-interface-entailment-fingerprint entailment)
    (string-copy (%refinement-interface-entailment-fingerprint entailment)))

  (define (fresh-private-name base forbidden)
    (let loop ((candidate base))
      (if (memq candidate forbidden)
          (loop
           (string->symbol
            (string-append "_" (symbol->string candidate))))
          candidate)))

  (define (endpoint-binding-names source-contract target-contract)
    (append
     (map refinement-binding-name (contract-bindings source-contract))
     (map refinement-binding-name (contract-bindings target-contract))))

  ;; Lexically abstract an original target expression over every target input,
  ;; then apply the canonical wired source variables outside those binders.
  ;; This is capture-safe even when an inner target lambda uses a source name.
  (define (wire-target-argument target-names source-terms argument)
    (uplc-apply*
     (uplc-lambda* target-names argument)
     source-terms))

  (define (synthesize-interface-definition entailment)
    (let* ((source-definition
            (refinement-case-definition
             (%refinement-interface-entailment-source-case entailment)))
           (target-definition
            (refinement-case-definition
             (%refinement-interface-entailment-target-case entailment)))
           (source-contract
            (refined-definition-contract source-definition))
           (target-contract
            (refined-definition-contract target-definition))
           (source-inputs
            (refinement-contract-inputs source-contract))
           (source-result
            (refinement-contract-result source-contract))
           (synthetic-inputs
            (append source-inputs (list source-result)))
           (target-inputs
            (refinement-contract-inputs target-contract))
           (target-names
            (map refinement-binding-name target-inputs))
           (wiring
            (%refinement-interface-entailment-wiring entailment))
           (source-terms
            (map
             (lambda (entry)
               (immutable-vector
                'var (symbol->string (cdr entry))))
             wiring))
           (synthetic-requires
            (append
             (refinement-contract-requires source-contract)
             (refinement-contract-ensures source-contract)))
           (synthetic-ensures
            (map
             (lambda (clause)
               (make-refinement-clause
                (refinement-clause-predicate clause)
                (map
                 (lambda (argument)
                   (wire-target-argument
                    target-names source-terms argument))
                 (refinement-clause-arguments clause))))
             (refinement-contract-requires target-contract)))
           (forbidden
            (endpoint-binding-names source-contract target-contract))
           (unit-result-name
            (fresh-private-name
             '__interface_entailment_result forbidden))
           (definition-name
            (fresh-private-name
             '__interface_entailment_bridge
             (cons unit-result-name forbidden)))
           (synthetic-result
            (make-refinement-binding unit-result-name 'unit))
           (synthetic-contract
            (make-refinement-contract
             synthetic-inputs synthetic-requires synthetic-result
             synthetic-ensures refinement-effect-total)))
      (make-refined-definition
       definition-name
       synthetic-contract
       (immutable-vector 'con (cons 'unit '()))
       (max
        (refined-definition-fuel source-definition)
        (refined-definition-fuel target-definition)))))

  (define (workflow-case-verification workflow-verification case)
    (let ((found
           (find
            (lambda (case-verification)
              (eq?
               case
               (refinement-case-verification-case case-verification)))
            (refinement-workflow-verification-cases
             workflow-verification))))
      (unless found
        (assertion-violation
         'verify-refinement-interface-entailment
         "workflow verification does not contain the exact endpoint case"
         (refinement-case-name case)))
      found))

  (define interface-status-precedence
    '(invalid counterexample dependency-failed inconclusive vacuous verified))

  (define (aggregate-interface-status results)
    (let ((statuses (map refinement-verification-status results)))
      (or
       (find
        (lambda (status) (memq status statuses))
        interface-status-precedence)
       (assertion-violation
        'verify-refinement-interface-entailment
        "backend returned an unsupported verification status"
        statuses))))

  (define (non-vacuity-actual verification)
    (let ((obligation
           (find
            (lambda (candidate)
              (eq?
               (refinement-obligation-kind candidate)
               'non-vacuity))
            (refinement-verification-obligations verification))))
      (and obligation (refinement-obligation-actual obligation))))

  (define-record-type
      (refinement-interface-entailment-verification
       %make-refinement-interface-entailment-verification
       refinement-interface-entailment-verification?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable entailment
                %refinement-interface-entailment-verification-entailment)
     (immutable workflow
                %refinement-interface-entailment-verification-workflow)
     (immutable source
                %refinement-interface-entailment-verification-source)
     (immutable target
                %refinement-interface-entailment-verification-target)
     (immutable bridge
                %refinement-interface-entailment-verification-bridge)
     (immutable status
                %refinement-interface-entailment-verification-status)
     (immutable non-vacuity-actual
                %refinement-interface-entailment-verification-non-vacuity-actual)))

  (define
    (refinement-interface-entailment-verification-entailment verification)
    (%refinement-interface-entailment-verification-entailment verification))

  (define
    (refinement-interface-entailment-verification-workflow verification)
    (%refinement-interface-entailment-verification-workflow verification))

  (define
    (refinement-interface-entailment-verification-source verification)
    (%refinement-interface-entailment-verification-source verification))

  (define
    (refinement-interface-entailment-verification-target verification)
    (%refinement-interface-entailment-verification-target verification))

  (define
    (refinement-interface-entailment-verification-bridge verification)
    (%refinement-interface-entailment-verification-bridge verification))

  (define
    (refinement-interface-entailment-verification-status verification)
    (%refinement-interface-entailment-verification-status verification))

  (define
    (refinement-interface-entailment-verification-non-vacuity-actual
     verification)
    (%refinement-interface-entailment-verification-non-vacuity-actual
     verification))

  (define verify-refinement-interface-entailment
    (case-lambda
      ((entailment workflow-verification)
       (verify-refinement-interface-entailment
        entailment workflow-verification (make-refinement-verifier)))
      ((entailment workflow-verification verifier)
       (unless (refinement-interface-entailment? entailment)
         (assertion-violation
          'verify-refinement-interface-entailment
          "expected an interface entailment descriptor"
          entailment))
       (unless
           (refinement-workflow-verification? workflow-verification)
         (assertion-violation
          'verify-refinement-interface-entailment
          "expected a workflow verification"
          workflow-verification))
       (unless (refinement-verifier? verifier)
         (assertion-violation
          'verify-refinement-interface-entailment
          "expected a refinement verifier"
          verifier))
       (unless
           (eq?
            (%refinement-interface-entailment-workflow entailment)
            (refinement-workflow-verification-workflow
             workflow-verification))
         (assertion-violation
          'verify-refinement-interface-entailment
          "workflow verification is not for the exact bridge workflow"))
       ;; Retrieve the exact endpoint results in declared direction, then
       ;; always verify the synthetic bridge.  No component status
       ;; short-circuits another component.
       (let* ((source-case
               (%refinement-interface-entailment-source-case entailment))
              (target-case
               (%refinement-interface-entailment-target-case entailment))
              (source-case-verification
               (workflow-case-verification
                workflow-verification source-case))
              (source
               (refinement-case-verification-result
                source-case-verification))
              (target-case-verification
               (workflow-case-verification
                workflow-verification target-case))
              (target
               (refinement-case-verification-result
                target-case-verification))
              (synthetic
               (synthesize-interface-definition entailment))
              (bridge (verify-refined synthetic verifier))
              (components (list source target bridge))
              (status (aggregate-interface-status components))
              (domain-actual (non-vacuity-actual bridge)))
         (unless
             (eq?
              (refinement-verification-definition source)
              (refinement-case-definition source-case))
           (assertion-violation
            'verify-refinement-interface-entailment
            "source verification definition does not match exact source case"))
         (unless
             (eq?
              (refinement-verification-definition target)
              (refinement-case-definition target-case))
           (assertion-violation
            'verify-refinement-interface-entailment
            "target verification definition does not match exact target case"))
         (%make-refinement-interface-entailment-verification
          entailment workflow-verification source target bridge status
          domain-actual))))))
