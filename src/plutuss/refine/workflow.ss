;;; Immutable workflow composition for existing refinement definitions.
;;;
;;; Bundles are inventories of the exact predicate descriptor identities used
;;; by a definition.  They do not replace clauses, their arguments, or backend
;;; obligations; verification still runs the bound definition unchanged.
(library (plutuss refine workflow)
  (export
   refinement-invariant-bundle? make-refinement-invariant-bundle
   compose-refinement-invariant-bundles
   refinement-invariant-bundle-name
   refinement-invariant-bundle-predicates
   refinement-invariant-bundle-components
   refinement-invariant-bundle-fingerprint
   refinement-invariant-use? make-refinement-invariant-use
   refinement-invariant-use-phase refinement-invariant-use-bundle
   refinement-case? make-refinement-case
   refinement-case-name refinement-case-definition
   refinement-case-invariant-uses refinement-case-fingerprint
   refinement-workflow? make-refinement-workflow
   refinement-workflow-name refinement-workflow-cases
   refinement-workflow-fingerprint
   refinement-case-verification?
   refinement-case-verification-case
   refinement-case-verification-result
   refinement-workflow-verification?
   refinement-workflow-verification-workflow
   refinement-workflow-verification-cases
   refinement-workflow-verification-status
   verify-refinement-workflow)
  (import (chezscheme)
          (plutuss refine core)
          (plutuss refine backend))

  (define (normalize-workflow-name value who)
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

  (define (unique-identities values)
    (let loop ((remaining values) (seen '()) (result '()))
      (cond
       ((null? remaining) (reverse result))
       ((identity-member? (car remaining) seen)
        (loop (cdr remaining) seen result))
       (else
        (loop (cdr remaining)
              (cons (car remaining) seen)
              (cons (car remaining) result))))))

  (define (same-identity-set? left right)
    (let ((left* (unique-identities left))
          (right* (unique-identities right)))
      (and (= (length left*) (length right*))
           (for-all
            (lambda (value) (identity-member? value right*))
            left*)
           (for-all
            (lambda (value) (identity-member? value left*))
            right*))))

  (define (validate-predicate-inventory predicates who)
    (unless (and (list? predicates)
                 (not (null? predicates))
                 (andmap refinement-predicate? predicates))
      (assertion-violation
       who "expected a nonempty proper list of refinement predicates"
       predicates))
    (let loop ((remaining predicates)
               (seen-identities '())
               (seen-names '()))
      (unless (null? remaining)
        (let* ((predicate (car remaining))
               (name (refinement-predicate-name predicate))
               (named (assq name seen-names)))
          (when (identity-member? predicate seen-identities)
            (assertion-violation
             who "duplicate predicate identity" name))
          (when named
            (assertion-violation
             who "same predicate name refers to different identities" name))
          (loop (cdr remaining)
                (cons predicate seen-identities)
                (cons (cons name predicate) seen-names)))))
    predicates)

  (define (bundle-fingerprint name predicates components)
    (refinement-object-fingerprint
     (list
      'refinement-invariant-bundle
      name
      (map
       (lambda (predicate)
         (list (refinement-predicate-name predicate)
               (refinement-predicate-fingerprint predicate)))
       predicates)
      (map
       (lambda (component)
         (list (refinement-invariant-bundle-name component)
               (refinement-invariant-bundle-fingerprint component)))
       components))))

  (define-record-type
      (refinement-invariant-bundle %make-refinement-invariant-bundle
                                   refinement-invariant-bundle?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable name %refinement-invariant-bundle-name)
     (immutable predicates %refinement-invariant-bundle-predicates)
     (immutable components %refinement-invariant-bundle-components)
     (immutable fingerprint %refinement-invariant-bundle-fingerprint)))

  (define (make-bundle name predicates components)
    (let ((normalized
           (normalize-workflow-name name 'make-refinement-invariant-bundle)))
      (%make-refinement-invariant-bundle
       normalized
       (map values predicates)
       (map values components)
       (bundle-fingerprint normalized predicates components))))

  (define (make-refinement-invariant-bundle name predicates)
    (validate-predicate-inventory
     predicates 'make-refinement-invariant-bundle)
    (make-bundle name predicates '()))

  (define (refinement-invariant-bundle-name bundle)
    (%refinement-invariant-bundle-name bundle))

  (define (refinement-invariant-bundle-predicates bundle)
    (map values (%refinement-invariant-bundle-predicates bundle)))

  (define (refinement-invariant-bundle-components bundle)
    (map values (%refinement-invariant-bundle-components bundle)))

  (define (refinement-invariant-bundle-fingerprint bundle)
    (string-copy (%refinement-invariant-bundle-fingerprint bundle)))

  ;; Validate the complete component graph, not just direct parents.  Reusing
  ;; one exact descriptor is intentional; reusing its public name for a
  ;; different descriptor would make inventory evidence ambiguous.
  (define (validate-bundle-graphs bundles who)
    (let ((seen-bundles '())
          (bundle-names '())
          (predicate-names '()))
      (define (visit-predicates predicates)
        (unless (null? predicates)
          (let* ((predicate (car predicates))
                 (name (refinement-predicate-name predicate))
                 (named (assq name predicate-names)))
            (when (and named (not (eq? (cdr named) predicate)))
              (assertion-violation
               who
               "same predicate name refers to different identities in bundle graph"
               name))
            (unless named
              (set! predicate-names
                    (cons (cons name predicate) predicate-names)))
            (visit-predicates (cdr predicates)))))
      (define (visit-bundles remaining)
        (unless (null? remaining)
          (visit-bundle (car remaining))
          (visit-bundles (cdr remaining))))
      (define (visit-bundle bundle)
        (let* ((name (refinement-invariant-bundle-name bundle))
               (named (assq name bundle-names)))
          (when (and named (not (eq? (cdr named) bundle)))
            (assertion-violation
             who
             "same bundle name refers to different identities in bundle graph"
             name))
          (unless named
            (set! bundle-names (cons (cons name bundle) bundle-names)))
          (unless (identity-member? bundle seen-bundles)
            (set! seen-bundles (cons bundle seen-bundles))
            (visit-predicates
             (%refinement-invariant-bundle-predicates bundle))
            (visit-bundles
             (%refinement-invariant-bundle-components bundle)))))
      (visit-bundles bundles)
      bundle-names))

  (define (compose-refinement-invariant-bundles name bundles)
    (unless (and (list? bundles)
                 (not (null? bundles))
                 (andmap refinement-invariant-bundle? bundles))
      (assertion-violation
       'compose-refinement-invariant-bundles
       "expected a nonempty proper list of invariant bundles"
       bundles))
    (let loop ((remaining bundles)
               (seen-identities '())
               (seen-names '()))
      (unless (null? remaining)
        (let* ((bundle (car remaining))
               (bundle-name (refinement-invariant-bundle-name bundle))
               (named (assq bundle-name seen-names)))
          (when (identity-member? bundle seen-identities)
            (assertion-violation
             'compose-refinement-invariant-bundles
             "duplicate component bundle identity" bundle-name))
          (when named
            (assertion-violation
             'compose-refinement-invariant-bundles
             "same component name refers to different bundle identities"
             bundle-name))
          (loop (cdr remaining)
                (cons bundle seen-identities)
                (cons (cons bundle-name bundle) seen-names)))))
    (let* ((known-bundle-names
            (validate-bundle-graphs
             bundles 'compose-refinement-invariant-bundles))
           (predicates
            (apply append
                   (map refinement-invariant-bundle-predicates bundles)))
           (normalized
            (normalize-workflow-name
             name 'compose-refinement-invariant-bundles)))
      ;; This rejects both exact overlap and same-name/different-identity
      ;; ambiguity across nested or direct component inventories.
      (validate-predicate-inventory
       predicates 'compose-refinement-invariant-bundles)
      (when (assq normalized known-bundle-names)
        (assertion-violation
         'compose-refinement-invariant-bundles
         "composed bundle name collides with a transitive component"
         normalized))
      (%make-refinement-invariant-bundle
       normalized
       (map values predicates)
       (map values bundles)
       (bundle-fingerprint normalized predicates bundles))))

  (define-record-type
      (refinement-invariant-use %make-refinement-invariant-use
                                refinement-invariant-use?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable phase %refinement-invariant-use-phase)
     (immutable bundle %refinement-invariant-use-bundle)))

  (define (make-refinement-invariant-use phase bundle)
    (unless (memq phase '(requires ensures errors-when))
      (assertion-violation
       'make-refinement-invariant-use
       "phase must be requires, ensures, or errors-when"
       phase))
    (unless (refinement-invariant-bundle? bundle)
      (assertion-violation
       'make-refinement-invariant-use
       "expected an invariant bundle" bundle))
    (%make-refinement-invariant-use phase bundle))

  (define (refinement-invariant-use-phase use)
    (%refinement-invariant-use-phase use))

  (define (refinement-invariant-use-bundle use)
    (%refinement-invariant-use-bundle use))

  (define (contract-phase-predicates definition phase)
    (let* ((contract (refined-definition-contract definition))
           (clauses
            (case phase
              ((requires) (refinement-contract-requires contract))
              ((ensures) (refinement-contract-ensures contract))
              ((errors-when)
               (let* ((effect (refinement-contract-effect contract))
                      (clause
                       (and (eq? (refinement-effect-tag effect) 'errors-when)
                            (refinement-effect-error-clause effect))))
                 (if clause (list clause) '())))
              (else
               (assertion-violation
                'contract-phase-predicates "invalid phase" phase)))))
      (unique-identities (map refinement-clause-predicate clauses))))

  (define (use-for-phase phase uses)
    (find
     (lambda (use)
       (eq? phase (refinement-invariant-use-phase use)))
     uses))

  (define (canonicalize-case-uses uses)
    (filter
     values
     (map (lambda (phase) (use-for-phase phase uses))
          '(requires ensures errors-when))))

  (define (validate-case-uses definition uses)
    (unless (and (list? uses) (andmap refinement-invariant-use? uses))
      (assertion-violation
       'make-refinement-case
       "expected a proper list of invariant uses" uses))
    (let loop ((remaining uses) (phases '()))
      (unless (null? remaining)
        (let ((phase (refinement-invariant-use-phase (car remaining))))
          (when (memq phase phases)
            (assertion-violation
             'make-refinement-case "duplicate invariant phase" phase))
          (loop (cdr remaining) (cons phase phases)))))
    (for-each
     (lambda (phase)
       (let* ((actual (contract-phase-predicates definition phase))
              (use (use-for-phase phase uses))
              (declared
               (if use
                   (refinement-invariant-bundle-predicates
                    (refinement-invariant-use-bundle use))
                   '())))
         (unless (same-identity-set? actual declared)
           (assertion-violation
            'make-refinement-case
            "bundle does not exactly cover definition predicates for phase"
            phase
            (map refinement-predicate-name actual)
            (map refinement-predicate-name declared)))))
     '(requires ensures errors-when))
    uses)

  (define (case-fingerprint name definition uses)
    (refinement-object-fingerprint
     (list
      'refinement-case
      name
      (refined-definition-fingerprint definition)
      (map
       (lambda (use)
         (let ((bundle (refinement-invariant-use-bundle use)))
           (list (refinement-invariant-use-phase use)
                 (refinement-invariant-bundle-name bundle)
                 (refinement-invariant-bundle-fingerprint bundle))))
       uses))))

  (define-record-type (refinement-case %make-refinement-case refinement-case?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable name %refinement-case-name)
     (immutable definition %refinement-case-definition)
     (immutable uses %refinement-case-invariant-uses)
     (immutable fingerprint %refinement-case-fingerprint)))

  (define (make-refinement-case name definition uses)
    (unless (refined-definition? definition)
      (assertion-violation
       'make-refinement-case "expected a refined definition" definition))
    (validate-case-uses definition uses)
    (let ((normalized (normalize-workflow-name name 'make-refinement-case))
          (canonical-uses (canonicalize-case-uses uses)))
      (validate-bundle-graphs
       (map refinement-invariant-use-bundle canonical-uses)
       'make-refinement-case)
      (%make-refinement-case
       normalized definition (map values canonical-uses)
       (case-fingerprint normalized definition canonical-uses))))

  (define (refinement-case-name case)
    (%refinement-case-name case))

  (define (refinement-case-definition case)
    (%refinement-case-definition case))

  (define (refinement-case-invariant-uses case)
    (map values (%refinement-case-invariant-uses case)))

  (define (refinement-case-fingerprint case)
    (string-copy (%refinement-case-fingerprint case)))

  (define (workflow-fingerprint name cases)
    (refinement-object-fingerprint
     (list
      'refinement-workflow
      name
      (map
       (lambda (case)
         (list (refinement-case-name case)
               (refinement-case-fingerprint case)))
       cases))))

  (define-record-type
      (refinement-workflow %make-refinement-workflow refinement-workflow?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable name %refinement-workflow-name)
     (immutable cases %refinement-workflow-cases)
     (immutable fingerprint %refinement-workflow-fingerprint)))

  (define (make-refinement-workflow name cases)
    (unless (and (list? cases)
                 (>= (length cases) 2)
                 (andmap refinement-case? cases))
      (assertion-violation
       'make-refinement-workflow
       "expected at least two refinement cases" cases))
    (let loop ((remaining cases) (names '()) (definitions '()))
      (unless (null? remaining)
        (let ((case-name (refinement-case-name (car remaining)))
              (definition (refinement-case-definition (car remaining))))
          (when (memq case-name names)
            (assertion-violation
             'make-refinement-workflow "duplicate case name" case-name))
          (when (identity-member? definition definitions)
            (assertion-violation
             'make-refinement-workflow
             "duplicate refined-definition identity"
             (refined-definition-name definition)))
          (loop (cdr remaining)
                (cons case-name names)
                (cons definition definitions)))))
    (validate-bundle-graphs
     (apply
      append
      (map
       (lambda (case)
         (map refinement-invariant-use-bundle
              (%refinement-case-invariant-uses case)))
       cases))
     'make-refinement-workflow)
    (let ((normalized
           (normalize-workflow-name name 'make-refinement-workflow)))
      (%make-refinement-workflow
       normalized (map values cases)
       (workflow-fingerprint normalized cases))))

  (define (refinement-workflow-name workflow)
    (%refinement-workflow-name workflow))

  (define (refinement-workflow-cases workflow)
    (map values (%refinement-workflow-cases workflow)))

  (define (refinement-workflow-fingerprint workflow)
    (string-copy (%refinement-workflow-fingerprint workflow)))

  (define-record-type
      (refinement-case-verification %make-refinement-case-verification
                                    refinement-case-verification?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable case %refinement-case-verification-case)
     (immutable result %refinement-case-verification-result)))

  (define (refinement-case-verification-case verification)
    (%refinement-case-verification-case verification))

  (define (refinement-case-verification-result verification)
    (%refinement-case-verification-result verification))

  (define-record-type
      (refinement-workflow-verification
       %make-refinement-workflow-verification
       refinement-workflow-verification?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable workflow %refinement-workflow-verification-workflow)
     (immutable cases %refinement-workflow-verification-cases)
     (immutable status %refinement-workflow-verification-status)))

  (define (refinement-workflow-verification-workflow verification)
    (%refinement-workflow-verification-workflow verification))

  (define (refinement-workflow-verification-cases verification)
    (map values (%refinement-workflow-verification-cases verification)))

  (define (refinement-workflow-verification-status verification)
    (%refinement-workflow-verification-status verification))

  ;; The first status present is the conservative aggregate.  A witnessed
  ;; violation outranks an unrelated dependency failure, while neither can be
  ;; mislabeled as successful.
  (define workflow-status-precedence
    '(invalid counterexample dependency-failed inconclusive vacuous verified))

  (define (aggregate-workflow-status verifications)
    (let ((statuses
           (map
            (lambda (verification)
              (refinement-verification-status
               (refinement-case-verification-result verification)))
            verifications)))
      (or
       (find
        (lambda (status) (memq status statuses))
        workflow-status-precedence)
       (assertion-violation
        'verify-refinement-workflow
        "backend returned an unsupported verification status"
        statuses))))

  (define verify-refinement-workflow
    (case-lambda
      ((workflow)
       (verify-refinement-workflow workflow (make-refinement-verifier)))
      ((workflow verifier)
       (unless (refinement-workflow? workflow)
         (assertion-violation
          'verify-refinement-workflow
          "expected a refinement workflow" workflow))
       (unless (refinement-verifier? verifier)
         (assertion-violation
          'verify-refinement-workflow
          "expected a refinement verifier" verifier))
       ;; Deliberately map every case with one shared verifier: no failure
       ;; short-circuits later case diagnostics.
       (let ((results
              (let loop ((remaining (%refinement-workflow-cases workflow))
                         (reversed '()))
                (if (null? remaining)
                    (reverse reversed)
                    (let* ((case (car remaining))
                           (result
                            (%make-refinement-case-verification
                             case
                             (verify-refined
                              (refinement-case-definition case)
                              verifier))))
                      (loop (cdr remaining)
                            (cons result reversed)))))))
         (%make-refinement-workflow-verification
          workflow (map values results)
          (aggregate-workflow-status results)))))))
