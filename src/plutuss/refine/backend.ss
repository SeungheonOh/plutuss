;;; Exact refinement verification through the checked standalone SMT compiler.
(library (plutuss refine backend)
  (export
   refinement-verifier? make-refinement-verifier
   verify-refinement-predicate verify-refined verify-refined!
   refinement-definition-input-assertions
   refinement-obligation? refinement-obligation-name
   refinement-obligation-kind refinement-obligation-expected
   refinement-obligation-actual refinement-obligation-ok?
   refinement-obligation-query refinement-obligation-model
   refinement-obligation-detail
   refinement-verification? refinement-verification-definition
   refinement-verification-status refinement-verification-obligations
   refinement-verification-verified? refinement-verification-fingerprint
   refinement-report display-refinement-report)
  (import (chezscheme)
          (plutuss smt compiler)
          (only (plutuss smt compiler checked)
                compile-uplc-query-unresolved-diagnostic
                compile-uplc-query-unresolved-queries-diagnostic)
          (plutuss refine core)
          (plutuss refine lower))

  ;;; ---- unforgeable verification results ------------------------------

  ;; Construction stays lexically private to this verifier library.  The
  ;; opaque inspection API is exported, but importing an implementation
  ;; sublibrary cannot manufacture a record carrying the `verified` status.
  (define allowed-verification-statuses
    '(verified counterexample vacuous inconclusive invalid dependency-failed))

  (define-record-type (refinement-obligation %make-refinement-obligation
                                             refinement-obligation?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable name %refinement-obligation-name)
     (immutable kind %refinement-obligation-kind)
     (immutable expected %refinement-obligation-expected)
     (immutable actual %refinement-obligation-actual)
     (immutable query %refinement-obligation-query)
     (immutable model %refinement-obligation-model)
     (immutable detail %refinement-obligation-detail)))

  (define (make-refinement-obligation name kind expected actual query
                                      model detail)
    (unless (and (string? name) (> (string-length name) 0))
      (assertion-violation 'make-refinement-obligation
                           "obligation name must be a nonempty string" name))
    (unless (symbol? kind)
      (assertion-violation 'make-refinement-obligation
                           "obligation kind must be a symbol" kind))
    (unless (memq expected '(sat unsat))
      (assertion-violation 'make-refinement-obligation
                           "expected polarity must be sat or unsat" expected))
    (unless (memq actual
                  '(sat unsat unknown compiler-rejected solver-failed
                    proof-unavailable))
      (assertion-violation 'make-refinement-obligation
                           "invalid actual obligation status" actual))
    (%make-refinement-obligation
     (string-copy name) kind expected actual query
     (and model (string-copy model))
     (and detail (string-copy detail))))

  (define (refinement-obligation-name obligation)
    (string-copy (%refinement-obligation-name obligation)))
  (define (refinement-obligation-kind obligation)
    (%refinement-obligation-kind obligation))
  (define (refinement-obligation-expected obligation)
    (%refinement-obligation-expected obligation))
  (define (refinement-obligation-actual obligation)
    (%refinement-obligation-actual obligation))
  (define (refinement-obligation-ok? obligation)
    (eq? (%refinement-obligation-expected obligation)
         (%refinement-obligation-actual obligation)))
  (define (refinement-obligation-query obligation)
    (%refinement-obligation-query obligation))
  (define (refinement-obligation-model obligation)
    (let ((model (%refinement-obligation-model obligation)))
      (and model (string-copy model))))
  (define (refinement-obligation-detail obligation)
    (let ((detail (%refinement-obligation-detail obligation)))
      (and detail (string-copy detail))))

  (define-record-type (refinement-verification %make-refinement-verification
                                               refinement-verification?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable definition %refinement-verification-definition)
     (immutable fingerprint %refinement-verification-fingerprint)
     (immutable status %refinement-verification-status)
     (immutable obligations %refinement-verification-obligations)))

  (define (make-refinement-verification definition status obligations)
    (unless (refined-definition? definition)
      (assertion-violation 'make-refinement-verification
                           "expected a refined definition" definition))
    (unless (memq status allowed-verification-statuses)
      (assertion-violation 'make-refinement-verification
                           "invalid verification status" status))
    (unless (and (list? obligations)
                 (andmap refinement-obligation? obligations))
      (assertion-violation 'make-refinement-verification
                           "expected a proper obligation list" obligations))
    (%make-refinement-verification
     definition (refined-definition-fingerprint definition)
     status (map values obligations)))

  (define (refinement-verification-definition verification)
    (%refinement-verification-definition verification))
  (define (refinement-verification-status verification)
    (%refinement-verification-status verification))
  (define (refinement-verification-obligations verification)
    (map values (%refinement-verification-obligations verification)))
  (define (refinement-verification-verified? verification)
    (eq? (%refinement-verification-status verification) 'verified))
  (define (refinement-verification-fingerprint verification)
    (string-copy (%refinement-verification-fingerprint verification)))

  (define (join-strings strings separator)
    (cond
     ((null? strings) "")
     ((null? (cdr strings)) (car strings))
     (else
      (let ((port (open-output-string)))
        (display (car strings) port)
        (for-each
         (lambda (string)
           (display separator port)
           (display string port))
         (cdr strings))
        (get-output-string port)))))

  (define (status->string status)
    (if (symbol? status) (symbol->string status) (format "~s" status)))

  (define (obligation-line obligation)
    (string-append
     "  ["
     (if (refinement-obligation-ok? obligation) " ok " "FAIL")
     "] " (refinement-obligation-name obligation)
     " (" (symbol->string (refinement-obligation-kind obligation)) ")"
     ": expected "
     (status->string (refinement-obligation-expected obligation))
     ", got " (status->string (refinement-obligation-actual obligation))
     (let ((detail (refinement-obligation-detail obligation)))
       (if detail (string-append " — " detail) ""))))

  (define (refinement-report verification)
    (unless (refinement-verification? verification)
      (assertion-violation 'refinement-report
                           "expected a verifier-produced result"
                           verification))
    (let* ((definition (refinement-verification-definition verification))
           (header
            (string-append
             "refinement "
             (symbol->string (refined-definition-name definition))
             ": "
             (symbol->string
              (refinement-verification-status verification))))
           (lines
            (map obligation-line
                 (refinement-verification-obligations verification))))
      (string-append
       header
       (if (null? lines) "" (string-append "\n" (join-strings lines "\n")))
       "\n")))

  (define (display-refinement-report verification)
    (display (refinement-report verification)))

  (define-record-type (refinement-verifier %make-refinement-verifier
                                          refinement-verifier?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable definitions %refinement-verifier-definitions)
     (immutable predicates %refinement-verifier-predicates)
     (immutable active %refinement-verifier-active)))

  (define (make-refinement-verifier)
    (%make-refinement-verifier
     ;; Verification correctness must never depend on a finite content hash
     ;; being collision-free.  Descriptor identity is exact because every
     ;; descriptor is sealed and immutable; fingerprints remain diagnostic
     ;; content identifiers only.
     (make-eq-hashtable)
     (make-eq-hashtable)
     (make-eq-hashtable)))

  (define (filter-map2 procedure first second)
    (let loop ((left first) (right second) (result '()))
      (cond
       ((and (null? left) (null? right)) (reverse result))
       ((or (null? left) (null? right))
        (assertion-violation 'filter-map2 "list length mismatch"))
       (else
        (let ((value (procedure (car left) (car right))))
          (loop (cdr left) (cdr right)
                (if value (cons value result) result)))))))

  (define (definition-declarations definition)
    (map binding->symbolic-declaration
         (refinement-contract-inputs
          (refined-definition-contract definition))))

  (define (kind-assertions definition)
    (let ((fuel (refined-definition-fuel definition)))
      (filter-map2
       (lambda (binding term)
         (and (binding-requires-kind-observation? binding)
              (assertion-expecting
               fuel
               (expectation-kind (refinement-binding-kind binding))
               term)))
       (refinement-contract-inputs
        (refined-definition-contract definition))
       (refined-input-terms definition))))

  (define (clause-assertion clause environment expected)
    (assertion-expecting
     (refinement-predicate-fuel
      (refinement-clause-predicate clause))
     (expectation-bool expected)
     (clause-application-with-environment clause environment)))

  (define (refinement-definition-input-assertions definition)
    (let* ((contract (refined-definition-contract definition))
           (environment (refined-input-environment definition)))
      (append
       (kind-assertions definition)
       (map (lambda (clause)
              (clause-assertion clause environment #t))
            (refinement-contract-requires contract)))))

  (define (assertions-with-effect definition assertions expected)
    (let* ((effect
            (refinement-contract-effect
             (refined-definition-contract definition)))
           (clause (refinement-effect-error-clause effect)))
      (if clause
          (append assertions
                  (list
                   (clause-assertion
                    clause (refined-input-environment definition) expected)))
          assertions)))

  (define (query-with definition assertions term expectation)
    (let* ((source
            (asserted-term-asserting-all (asserted-term-of term) assertions))
           (query (asserted-term-expecting source expectation)))
      (smt-normalize-query query)))

  (define (postcondition-query definition assertions expectation)
    (let* ((source
            (asserted-term-asserting-all
             (asserted-term-of (refined-target-term definition)) assertions))
           (query
            (asserted-term-result-satisfies-with
             source expectation (result-consumer-term definition))))
      (smt-normalize-query query)))

  (define (compile-query definition query)
    (compile-query-at definition (refined-definition-fuel definition) query))

  (define (compile-query-at definition fuel query)
    (and query
         (compile-uplc-query-checked
          fuel
          (definition-declarations definition)
          query)))

  (define (compile-query-bundle definition query)
    (and query
         (compile-uplc-query-queries-checked
          (refined-definition-fuel definition)
          (definition-declarations definition)
          query)))

  (define (compile-unresolved-query-at definition fuel query)
    (and query
         (compile-uplc-query-unresolved-diagnostic
          fuel
          (definition-declarations definition)
          query)))

  (define (compile-unresolved-query definition query)
    (compile-unresolved-query-at
     definition (refined-definition-fuel definition) query))

  (define (compile-unresolved-query-bundle definition query)
    (and query
         (compile-uplc-query-unresolved-queries-diagnostic
          (refined-definition-fuel definition)
          (definition-declarations definition)
          query)))

  (define (solver-actual result)
    (if result (z3-result-status result) 'solver-failed))

  (define (solve-obligation name kind expected compiled . maybe-detail)
    (if (not compiled)
        (make-refinement-obligation
         name kind expected 'compiler-rejected #f #f
         (if (null? maybe-detail) #f (car maybe-detail)))
        (let* ((result (solve-compiled-query compiled))
               (actual (solver-actual result)))
          (make-refinement-obligation
           name kind expected actual compiled
           (and result (eq? actual 'sat)
                (z3-result-model-output result))
           (if (null? maybe-detail) #f (car maybe-detail))))))

  ;; An UNSAT counterexample query is a universal CEK theorem only after the
  ;; Lean development proves that production `evalSym` emits a total, covered
  ;; success/error/unresolved partition for every admitted model.  SAT-path
  ;; simulation is already proved, but it cannot justify the converse step.
  ;;
  ;; Keep this as a closed implementation constant rather than a public
  ;; parameter: callers must not be able to turn a missing theorem into a
  ;; certificate.  Change the actual result to `unsat` only in the same commit
  ;; that imports and audits the production coverage endpoint in Moist.
  (define universal-symbolic-coverage-certified? #f)
  ;; Moist.SMT.UPLC.Soundness.GeneratedInput.representable now constructs one
  ;; common admissible model for exactly the declaration family emitted by
  ;; binding->symbolic-declaration.  The companion representable_resultKind
  ;; theorem establishes each mandatory positive kind guard in that same
  ;; model.  The checked Scheme boundary independently enforces its premises:
  ;; sanitized declaration-name distinctness, canonical generated assumptions,
  ;; and the primitive/symVal declaration shapes.
  (define public-cek-input-representability-certified? #t)

  (define (universal-coverage-obligation)
    (make-refinement-obligation
     "production-symbolic-outcomes-are-universally-covered"
     'soundness-gate
     'unsat
     (if universal-symbolic-coverage-certified? 'unsat 'proof-unavailable)
     #f #f
     (and (not universal-symbolic-coverage-certified?)
          "Lean proves SAT-path CEK simulation, but the production evalSym coverage theorem is not yet available; UNSAT is not promoted to a universal CEK result")))

  ;; Model-to-CEK decoding proves that a SAT assignment is executable.  The
  ;; reverse representability theorem is a different obligation: every CEK
  ;; input in a public refinement kind must induce an admissible assignment to
  ;; the matching declaration sort and all mandatory validity assumptions.
  ;; Without it, UNSAT quantifies only over represented models, not all CEK
  ;; inputs named by the refinement contract.
  (define (cek-input-representability-obligation)
    (make-refinement-obligation
     "every-public-kind-CEK-input-has-an-admissible-SMT-representation"
     'soundness-gate
     'unsat
     (if public-cek-input-representability-certified?
         'unsat
         'proof-unavailable)
     #f #f
     (and (not public-cek-input-representability-certified?)
          "the checked compiler proves admissible SMT model -> CEK decoding, but the reverse CEK-input representability theorem required for forall-CEK refinement claims is not yet available")))

  (define (bundle-obligations definition query target-name target-kind)
    (let ((bundle (compile-query-bundle definition query)))
      (if bundle
          (list
           (solve-obligation
            "input-domain-is-inhabited" 'non-vacuity 'sat
            (compiled-assertion-satisfiability bundle))
           (solve-obligation
            target-name target-kind 'unsat
            (compiled-assertion-target bundle)))
          (list
           (solve-obligation
            "input-domain-is-inhabited" 'non-vacuity 'sat #f)
           (solve-obligation target-name target-kind 'unsat #f)))))

  (define (unresolved-bundle-obligations definition query target-name)
    (let ((bundle (compile-unresolved-query-bundle definition query)))
      (if bundle
          (list
           (solve-obligation
            "input-domain-is-inhabited" 'non-vacuity 'sat
            (compiled-assertion-satisfiability bundle))
           (solve-obligation
            target-name 'fuel 'unsat
            (compiled-assertion-target bundle)))
          (list
           (solve-obligation
            "input-domain-is-inhabited" 'non-vacuity 'sat #f)
           (solve-obligation target-name 'fuel 'unsat #f)))))

  (define (single-obligation definition assertions name kind expectation)
    (solve-obligation
     name kind 'unsat
     (compile-query
      definition
      (query-with definition assertions
                  (refined-target-term definition) expectation))))

  (define (single-unresolved-obligation definition assertions name)
    (solve-obligation
     name 'fuel 'unsat
     (compile-unresolved-query
      definition
      (query-with definition assertions
                  (refined-target-term definition)
                  expectation-succeeds))))

  (define (term-obligation definition fuel assertions term name kind
                           expectation)
    (solve-obligation
     name kind 'unsat
     (compile-query-at
      definition fuel
      (query-with definition assertions term expectation))))

  (define (term-unresolved-obligation definition fuel assertions term name)
    (solve-obligation
     name 'fuel 'unsat
     (compile-unresolved-query-at
      definition fuel
      (query-with definition assertions term expectation-succeeds))))

  (define (map2 procedure left right)
    (let loop ((left left) (right right) (index 1) (result '()))
      (cond
       ((and (null? left) (null? right)) (reverse result))
       ((or (null? left) (null? right))
        (assertion-violation 'map2 "list length mismatch"))
       (else
        (loop (cdr left) (cdr right) (+ index 1)
              (cons (procedure index (car left) (car right)) result))))))

  (define (binding-kind-environment definition include-result?)
    (let* ((contract (refined-definition-contract definition))
           (inputs
            (map (lambda (binding)
                   (cons (refinement-binding-name binding)
                         (refinement-binding-kind binding)))
                 (refinement-contract-inputs contract))))
      (if include-result?
          (let ((result (refinement-contract-result contract)))
            (cons (cons (refinement-binding-name result)
                        (refinement-binding-kind result))
                  inputs))
          inputs)))

  (define (simple-variable-kind term environment)
    (and (vector? term)
         (= (vector-length term) 2)
         (eq? (vector-ref term 0) 'var)
         (string? (vector-ref term 1))
         (let ((entry
                (assq (string->symbol (vector-ref term 1)) environment)))
           (and entry (cdr entry)))))

  (define (declared-kind-implies? actual expected)
    (or (eq? actual expected)
        ;; Every declared refinement kind is first-order; `any` is their
        ;; common supported first-order superkind.
        (eq? expected 'any)))

  ;; A predicate certificate establishes total Boolean behavior only on the
  ;; predicate's declared argument kinds.  Every use site must therefore
  ;; prove that its actual UPLC argument expressions inhabit those kinds;
  ;; otherwise an error/non-Boolean application could silently remove inputs
  ;; from a refinement domain.
  (define (input-clause-argument-obligations
           definition assertions clauses label)
    (let ((environment (refined-input-environment definition))
          (kind-environment
           (binding-kind-environment definition #f)))
      (apply
       append
       (map
        (lambda (clause)
          (let* ((predicate (refinement-clause-predicate clause))
                 (fuel (refinement-predicate-fuel predicate)))
            (apply
             append
             (map2
              (lambda (index binding argument)
                (let* ((expected-kind (refinement-binding-kind binding))
                       (known-kind
                        (simple-variable-kind argument kind-environment))
                       (term (substitute-free-names argument environment))
                       (prefix
                        (format "~a ~a argument ~a"
                                label
                                (refinement-predicate-name predicate)
                                index)))
                  ;; Full clause-application totality below already covers
                  ;; CBV argument error/unresolved execution. Keep only the kind theorem,
                  ;; and discharge an obvious named variable without Z3.
                  (if (and known-kind
                           (declared-kind-implies? known-kind expected-kind))
                      '()
                      (list
                       (term-obligation
                        definition fuel assertions term
                        (string-append prefix " has declared kind")
                        'predicate-argument-kind
                        (expectation-not-kind expected-kind))))))
              (refinement-predicate-bindings predicate)
              (refinement-clause-arguments clause)))))
        clauses))))

  ;; Certifying a predicate in isolation and certifying each argument in
  ;; isolation is not enough for a fuel-bounded evaluator: the surrounding
  ;; applications themselves consume fuel.  Prove the exact clause program
  ;; used by the assertion is total Boolean at that clause's actual fuel.
  (define (input-clause-totality-obligations
           definition assertions clauses label)
    (let ((environment (refined-input-environment definition)))
      (apply
       append
       (map
        (lambda (clause)
          (let* ((predicate (refinement-clause-predicate clause))
                 (fuel (refinement-predicate-fuel predicate))
                 (term
                  (clause-application-with-environment clause environment))
                 (prefix
                  (format "~a ~a application"
                          label (refinement-predicate-name predicate))))
            (list
             (term-obligation
              definition fuel assertions term
              (string-append prefix " does not error")
              'predicate-application-totality expectation-error)
             (term-unresolved-obligation
              definition fuel assertions term
              (string-append prefix " is fully resolved"))
             (term-obligation
              definition fuel assertions term
              (string-append prefix " returns Bool")
              'predicate-application-totality
              (expectation-not-kind 'bool)))))
        clauses))))

  (define (result-expression-consumer definition expression)
    (let* ((contract (refined-definition-contract definition))
           (result-name
            (refinement-binding-name (refinement-contract-result contract)))
           (environment
            (cons (cons result-name
                        (immutable-vector 'var (symbol->string result-name)))
                  (refined-input-environment definition))))
      (immutable-vector
       'lam (symbol->string result-name)
       (substitute-free-names expression environment))))

  (define (result-clause-argument-obligations
           definition assertions clauses)
    (let ((kind-environment
           (binding-kind-environment definition #t)))
    (apply
     append
     (map
      (lambda (clause)
        (let ((predicate (refinement-clause-predicate clause)))
          (apply
           append
           (map2
            (lambda (index binding argument)
              (let* ((expected-kind (refinement-binding-kind binding))
                     (known-kind
                      (simple-variable-kind argument kind-environment))
                     (source
                      (asserted-term-asserting-all
                       (asserted-term-of (refined-target-term definition))
                       assertions))
                     (consumer
                      (result-expression-consumer definition argument))
                     (prefix
                      (format "postcondition ~a argument ~a"
                              (refinement-predicate-name predicate) index)))
                ;; The complete postcondition program below rules out CBV
                ;; argument error/unresolved execution. Only a nontrivial kind expression
                ;; needs its own query.
                (if (and known-kind
                         (declared-kind-implies? known-kind expected-kind))
                    '()
                    (let ((query
                           (asserted-term-result-satisfies-with
                            source (expectation-not-kind expected-kind)
                            consumer)))
                      (list
                       (solve-obligation
                        (string-append prefix " has declared kind")
                        'predicate-argument-kind 'unsat
                        (compile-query definition
                                       (smt-normalize-query query))))))))
            (refinement-predicate-bindings predicate)
            (refinement-clause-arguments clause)))))
      clauses))))

  (define (post-obligations definition assertions)
    (if (null?
         (refinement-contract-ensures
          (refined-definition-contract definition)))
        '()
        (map
     (lambda (specification)
       (solve-obligation
        (car specification) (cadr specification) 'unsat
        ((if (eq? (cadr specification) 'fuel)
             compile-unresolved-query
             compile-query)
         definition
         (postcondition-query
          definition assertions (caddr specification)))))
     (list
      (list "postcondition-program-does-not-error"
            'return-refinement expectation-error)
      (list "postcondition-program-is-fully-resolved"
            'fuel expectation-succeeds)
      (list "postcondition-program-returns-Boolean"
            'return-refinement (expectation-not-kind 'bool))
      (list "every-successful-result-satisfies-postconditions"
            'return-refinement (expectation-bool #f))))))

  (define (result-kind-obligation definition assertions)
    (let ((kind
           (refinement-binding-kind
            (refinement-contract-result
             (refined-definition-contract definition)))))
      (single-obligation
       definition assertions
       "every-successful-result-has-declared-kind"
       'return-kind (expectation-not-kind kind))))

  (define (total-obligations definition assertions)
    (let* ((contract (refined-definition-contract definition))
           (base-kinds (kind-assertions definition)))
      (append
     (input-clause-argument-obligations
      definition base-kinds (refinement-contract-requires contract)
      "precondition")
     (input-clause-totality-obligations
      definition base-kinds (refinement-contract-requires contract)
      "precondition")
     (result-clause-argument-obligations
      definition assertions (refinement-contract-ensures contract))
     (bundle-obligations
      definition
      (query-with definition assertions
                  (refined-target-term definition) expectation-error)
      "body-does-not-error" 'safety)
     (list
      (single-unresolved-obligation
       definition assertions "body-is-fully-resolved")
      (result-kind-obligation definition assertions))
     (post-obligations definition assertions))))

  (define (may-error-obligations definition assertions)
    (let* ((contract (refined-definition-contract definition))
           (ensures (refinement-contract-ensures contract)))
      (append
       (input-clause-argument-obligations
        definition (kind-assertions definition)
        (refinement-contract-requires contract) "precondition")
       (input-clause-totality-obligations
        definition (kind-assertions definition)
        (refinement-contract-requires contract) "precondition")
       (unresolved-bundle-obligations
        definition
        (query-with definition assertions
                    (refined-target-term definition) expectation-succeeds)
        "body-is-fully-resolved")
       (list (result-kind-obligation definition assertions))
       (if (null? ensures)
           '()
           ;; Direct negative-kind queries already range over successful
           ;; outcomes only, so result kinds are sound for a partial source.
           ;; Relational postconditions require a separately proved
           ;; success-only consumer endpoint; ordinary UPLC application would
           ;; turn every permitted source error into a false violation.
           (list
            (make-refinement-obligation
             "partial-postconditions-have-a-checked-success-consumer"
             'return-refinement 'unsat 'compiler-rejected #f #f
             "#:may-error postconditions are unavailable until the checked success-only consumer endpoint is proved"))))))

  (define (errors-when-obligations definition assertions)
    (let* ((contract (refined-definition-contract definition))
           (effect (refinement-contract-effect contract))
           (effect-clause (refinement-effect-error-clause effect))
           (inside (assertions-with-effect definition assertions #t))
           (outside (assertions-with-effect definition assertions #f)))
      (append
       (input-clause-argument-obligations
        definition (kind-assertions definition)
        (refinement-contract-requires contract) "precondition")
       (input-clause-totality-obligations
        definition (kind-assertions definition)
        (refinement-contract-requires contract) "precondition")
       (input-clause-argument-obligations
        definition assertions (list effect-clause) "error-domain")
       (input-clause-totality-obligations
        definition assertions (list effect-clause) "error-domain")
       (result-clause-argument-obligations
        definition outside (refinement-contract-ensures contract))
       (unresolved-bundle-obligations
        definition
        (query-with definition assertions
                    (refined-target-term definition) expectation-succeeds)
        "body-is-fully-resolved")
       (list
        (single-obligation
         definition inside "error-domain-has-no-success" 'effect
         expectation-succeeds)
        (single-obligation
         definition outside "outside-error-domain-does-not-error" 'effect
         expectation-error)
        (result-kind-obligation definition outside))
       (post-obligations definition outside))))

  (define (predicate-definition predicate)
    (let* ((inputs (refinement-predicate-bindings predicate))
           (result-name
            (let loop ((candidate '__predicate_result))
              (if (memq candidate (map refinement-binding-name inputs))
                  (loop (string->symbol
                         (string-append "_" (symbol->string candidate))))
                  candidate)))
           (result (make-refinement-binding result-name 'bool))
           (contract
            (make-refinement-contract inputs '() result '()
                                      refinement-effect-total))
           (arguments
            (map (lambda (binding)
                   (immutable-vector
                    'var (symbol->string (refinement-binding-name binding))))
                 inputs))
           (body
            (uplc-apply* (refinement-predicate-term predicate) arguments)))
      (make-refined-definition
       (string->symbol
        (string-append "$predicate."
                       (symbol->string
                        (refinement-predicate-name predicate))))
       contract body (refinement-predicate-fuel predicate))))

  (define verify-refinement-predicate
    (case-lambda
      ((predicate)
       (verify-refinement-predicate predicate (make-refinement-verifier)))
      ((predicate verifier)
       (unless (refinement-predicate? predicate)
         (assertion-violation 'verify-refinement-predicate
                              "expected a refinement predicate" predicate))
       (unless (refinement-verifier? verifier)
         (assertion-violation 'verify-refinement-predicate
                              "expected a refinement verifier" verifier))
       (let* ((key predicate)
              (cache (%refinement-verifier-predicates verifier))
              (cached (hashtable-ref cache key #f)))
         (or cached
             (let ((result
                    (verify-definition/internal
                     (predicate-definition predicate) verifier #t)))
               (when (memq (refinement-verification-status result)
                           '(verified counterexample vacuous invalid))
                 (hashtable-set! cache key result))
               result))))))

  (define (definition-predicates definition)
    (let* ((contract (refined-definition-contract definition))
           (effect-clause
            (refinement-effect-error-clause
             (refinement-contract-effect contract)))
           (clauses
            (append (refinement-contract-requires contract)
                    (refinement-contract-ensures contract)
                    (if effect-clause (list effect-clause) '()))))
      (fold-left
       (lambda (result clause)
         (let ((predicate (refinement-clause-predicate clause)))
           ;; A finite diagnostic fingerprint cannot be a proof of object
           ;; equality.  Descriptor identity is exact because predicates are
           ;; sealed and immutable.
           (if (exists (lambda (present) (eq? present predicate)) result)
               result
               (cons predicate result))))
       '() clauses)))

  (define (dependency-failure definition verifications)
    (let ((failed
           (find (lambda (verification)
                   (not
                    (or
                     (refinement-verification-verified? verification)
                     ;; Until the single production coverage theorem lands,
                     ;; an otherwise discharged predicate is useful for
                     ;; searching for genuine SAT counterexamples.  It may not
                     ;; justify universal success: the caller receives its own
                     ;; mandatory soundness gate below.
                     (and
                      (eq? (refinement-verification-status verification)
                           'inconclusive)
                      (let ((obligations
                             (refinement-verification-obligations
                              verification)))
                        (and
                         (exists
                          (lambda (obligation)
                            (and
                             (eq? (refinement-obligation-kind obligation)
                                  'soundness-gate)
                             (eq? (refinement-obligation-actual obligation)
                                  'proof-unavailable)))
                          obligations)
                         (for-all
                          (lambda (obligation)
                            (or
                             (refinement-obligation-ok? obligation)
                             (and
                              (eq? (refinement-obligation-kind obligation)
                                   'soundness-gate)
                              (eq? (refinement-obligation-actual obligation)
                                   'proof-unavailable))))
                          obligations)))))))
                 verifications)))
      (and failed
           (make-refinement-verification
            definition 'dependency-failed
            (list
             (make-refinement-obligation
              "predicate-certificate-is-verified" 'dependency
              'unsat 'compiler-rejected #f #f
              (string-append
               "predicate verification status: "
               (symbol->string
                (refinement-verification-status failed)))))))))

  (define (verification-status-from obligations)
    (let ((domain
           (find (lambda (obligation)
                   (eq? (refinement-obligation-kind obligation)
                        'non-vacuity))
                 obligations)))
      (cond
       ((exists (lambda (obligation)
                  (eq? (refinement-obligation-actual obligation)
                       'compiler-rejected))
                obligations)
        'invalid)
       ;; A satisfying non-frontier violation already denotes a genuine CEK
       ;; behavior through the proved model-to-CEK simulation.  Preserve that
       ;; witnessed result even if some independent universal gate is absent.
       ((exists (lambda (obligation)
                  (and (not (eq? (refinement-obligation-kind obligation)
                                 'fuel))
                       (eq? (refinement-obligation-expected obligation) 'unsat)
                       (eq? (refinement-obligation-actual obligation) 'sat)))
                obligations)
        'counterexample)
       ;; A fuel/frontier model is not itself an executable CEK result.
       ((exists (lambda (obligation)
                  (and (eq? (refinement-obligation-kind obligation) 'fuel)
                       (eq? (refinement-obligation-actual obligation) 'sat)))
                obligations)
        'inconclusive)
       ((exists (lambda (obligation)
                  (memq (refinement-obligation-actual obligation)
                        '(unknown solver-failed proof-unavailable)))
                obligations)
        'inconclusive)
       ((and domain
             (eq? (refinement-obligation-actual domain) 'unsat))
        'vacuous)
       ((andmap refinement-obligation-ok? obligations) 'verified)
       (else 'counterexample))))

  (define (verify-definition/internal definition verifier predicate-mode?)
      (let* ((key definition)
             (cache (%refinement-verifier-definitions verifier))
             (active (%refinement-verifier-active verifier))
             (cached (hashtable-ref cache key #f)))
        (cond
         (cached cached)
         ((hashtable-ref active key #f)
          (make-refinement-verification
           definition 'dependency-failed
           (list
            (make-refinement-obligation
             "dependency-graph-is-acyclic" 'dependency
             'unsat 'compiler-rejected #f #f
             "cyclic refinement dependency"))))
         (else
          (hashtable-set! active key #t)
          (guard
           (caught
            (else
             (hashtable-delete! active key)
             (raise caught)))
          (let* ((predicate-results
                  (if predicate-mode?
                      '()
                      (map (lambda (predicate)
                             (verify-refinement-predicate predicate verifier))
                           (definition-predicates definition))))
                 (dependency-error
                  (dependency-failure definition predicate-results))
                 (result
                  (or dependency-error
                      (let* ((assertions
                              (refinement-definition-input-assertions
                               definition))
                             (effect
                              (refinement-contract-effect
                               (refined-definition-contract definition)))
                             (obligations
                              (append
                               (case (refinement-effect-tag effect)
                                 ((total)
                                  (total-obligations definition assertions))
                                 ((may-error)
                                  (may-error-obligations definition assertions))
                                 ((errors-when)
                                  (errors-when-obligations definition assertions))
                                 (else
                                  (list
                                   (make-refinement-obligation
                                    "effect-is-supported" 'effect
                                    'unsat 'compiler-rejected #f #f
                                    "unsupported refinement effect"))))
                               (list
                                (universal-coverage-obligation)
                                (cek-input-representability-obligation)))))
                        (make-refinement-verification
                         definition (verification-status-from obligations)
                         obligations)))))
            (hashtable-delete! active key)
            ;; Solver `unknown`/process failure and transient dependency
            ;; failures are retryable and must not poison this verifier.
            (when (memq (refinement-verification-status result)
                        '(verified counterexample vacuous invalid))
              (hashtable-set! cache key result))
            result))))))

  (define verify-refined
    (case-lambda
      ((definition)
       (verify-refined definition (make-refinement-verifier)))
      ((definition verifier)
       (unless (refined-definition? definition)
         (assertion-violation 'verify-refined
                              "expected a refined definition" definition))
       (unless (refinement-verifier? verifier)
         (assertion-violation 'verify-refined
                              "expected a refinement verifier" verifier))
       (verify-definition/internal definition verifier #f))))

  (define verify-refined!
    (case-lambda
      ((definition) (verify-refined! definition (make-refinement-verifier)))
      ((definition verifier)
       (let ((result (verify-refined definition verifier)))
         (unless (refinement-verification-verified? result)
           (assertion-violation 'verify-refined!
                                (refinement-report result)
                                definition))
         result)))))
