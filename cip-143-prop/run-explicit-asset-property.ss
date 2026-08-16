;;; Explicit-asset WSC negative-space experiment.
;;;
;;; Logical target:
;;;
;;;   exists x, policyId, tokenName.
;;;       ledgerValid(x)
;;;    && reachableWSCPreState(x)
;;;    && productionProgrammableLogicGlobalWithdrawalZeroSucceeds(x)
;;;    && productionCoherentProgrammableDuringExecution(x, policyId)
;;;    && inputAtBase(x, policyId, tokenName)
;;;         + signedMint(x, policyId, tokenName)
;;;         > outputAtBase(x, policyId, tokenName)
;;;
;;; This query executes exactly the production `programmableLogicGlobal`
;;; withdrawal-zero script.  No owner, transfer-logic, directory, minting, or
;;; other transaction script is executed.
;;;
;;; Usage:
;;;   run-explicit-asset-property.ss
;;;     [VALIDATOR_FUEL] [SOLVER_SECONDS] [LEDGER_FUEL]
;;;     [REACHABLE_FUEL] [PROGRAMMABLE_FUEL] [PROPERTY_FUEL]
;;;     [VALUE_UNROLL_LIMIT] [compile-only]
;;;
;;; Set CIP143_VALUE_TOKEN_UNROLL_LIMIT to cap token-name entries separately
;;; from outer currency-policy entries.
;;; CIP143_MAX_INPUTS, CIP143_MAX_REFERENCE_INPUTS, CIP143_MAX_OUTPUTS, and
;;; CIP143_MAX_AUXILIARY_COLLECTION_SIZE configure literal UPLC cardinality
;;; ceilings (all default to 5).
;;; Set CIP143_SPLIT_ASSERTIONS=1 only to diagnose the larger, independently
;;; rendered top-level assertions; the default retains cross-observation DAG
;;; sharing.
;;; Set CIP143_EXPLICIT_SMT_OUT to retain the solver-facing SMT-LIB query.
;;; Set CIP143_EXACT_BYTES=1 to disable the default sound finite-observation
;;; ByteString abstraction used for the UNSAT proof.
(import (chezscheme)
        (plutuss)
        (plutuss smt syntax)
        (plutuss smt solver)
        (prefix (plutuss smt compiler checked) checked:)
        (prefix (plutuss smt compiler evaluation) evaluation:)
        (cip143 artifact)
        (cip143 predicate)
        (cip143 uplc-script-context))

(define production-script-path
  "cip-143-prop/wsc-poc/generated/scripts/unapplied/prod/programmableLogicGlobal.json")
(define protocol-params-currency (make-bytevector 28 #x10))

(define (app function argument) (vector 'app function argument))
(define (data-constant datum) (vector 'con (cons 'data datum)))

(define arguments (cdr (command-line)))

(define (nonnegative-argument index default name)
  (if (> (length arguments) index)
      (let ((parsed (string->number (list-ref arguments index))))
        (unless (and parsed (integer? parsed) (exact? parsed)
                     (>= parsed 0))
          (assertion-violation
           'run-explicit-asset-property
           (format "~a must be a nonnegative exact integer" name)
           (list-ref arguments index)))
        parsed)
      default))

(define validator-fuel
  (nonnegative-argument 0 100 'validator-fuel))
(define solver-seconds
  (nonnegative-argument 1 60 'solver-seconds))
(define ledger-fuel
  (nonnegative-argument 2 240 'ledger-fuel))
(define reachable-fuel
  (nonnegative-argument 3 100 'reachable-fuel))
(define programmable-fuel
  (nonnegative-argument 4 80 'programmable-fuel))
(define property-fuel
  (nonnegative-argument 5 100 'property-fuel))
(define counterexample-fuel (max programmable-fuel property-fuel))
(define value-unroll-limit
  (nonnegative-argument 6 2 'value-unroll-limit))
(define value-token-unroll-limit
  (let ((raw (getenv "CIP143_VALUE_TOKEN_UNROLL_LIMIT")))
    (if raw
        (let ((parsed (string->number raw)))
          (unless (and parsed (integer? parsed) (exact? parsed)
                       (>= parsed 0))
            (assertion-violation
             'run-explicit-asset-property
             "CIP143_VALUE_TOKEN_UNROLL_LIMIT must be a nonnegative exact integer"
             raw))
          parsed)
        value-unroll-limit)))
(define compile-only?
  (and (> (length arguments) 7)
       (string=? (list-ref arguments 7) "compile-only")))
(define fuel-diagnostic?
  (let ((value (getenv "CIP143_FUEL_DIAGNOSTIC")))
    (and value
         (or (string=? value "1")
             (string-ci=? value "true")))))
(define frontier-only?
  (let ((value (getenv "CIP143_FRONTIER_ONLY")))
    (and value
         (or (string=? value "1")
             (string-ci=? value "true")))))
(define acceptance-only?
  (let ((value (getenv "CIP143_ACCEPTANCE_ONLY")))
    (and value
         (or (string=? value "1")
             (string-ci=? value "true")))))
(define fixed-asset-diagnostic?
  (let ((value (getenv "CIP143_FIXED_ASSET_DIAGNOSTIC")))
    (and value
         (or (string=? value "1")
             (string-ci=? value "true")))))
(define split-assertions-diagnostic?
  (let ((value (getenv "CIP143_SPLIT_ASSERTIONS")))
    (and value
         (or (string=? value "1")
             (string-ci=? value "true")))))
(define grouped-assertion? (not split-assertions-diagnostic?))
(define strict-data-diagnostic?
  (let ((value (getenv "CIP143_STRICT_DATA")))
    (and value
         (or (string=? value "1")
             (string-ci=? value "true")))))
(define exact-bytes-diagnostic?
  (let ((value (getenv "CIP143_EXACT_BYTES")))
    (and value
         (or (string=? value "1")
             (string-ci=? value "true")))))

(define (nonnegative-environment name default)
  (let ((raw (getenv name)))
    (if raw
        (let ((parsed (string->number raw)))
          (unless (and parsed (integer? parsed) (exact? parsed)
                       (>= parsed 0))
            (assertion-violation
             'run-explicit-asset-property
             (format "~a must be a nonnegative exact integer" name)
             raw))
          parsed)
        default)))

;; Literal UPLC-domain ceilings, independent of all CEK/compiler fuel knobs.
(define maximum-inputs
  (nonnegative-environment "CIP143_MAX_INPUTS" 5))
(define maximum-reference-inputs
  (nonnegative-environment "CIP143_MAX_REFERENCE_INPUTS" 5))
(define maximum-outputs
  (nonnegative-environment "CIP143_MAX_OUTPUTS" 5))
(define maximum-auxiliary-collection-size
  (nonnegative-environment "CIP143_MAX_AUXILIARY_COLLECTION_SIZE" 5))

(z3-command
 (format
  "z3 -T:~a smt.phase_selection=1 smt.random_seed=9 -smt2 -in"
  solver-seconds))

(define production-program
  (cdr (text-envelope-program production-script-path)))
(define configured-validator
  (app production-program
       (data-constant (list 'B protocol-params-currency))))

;; These are the only three existential variables.  ScriptContext starts as an
;; arbitrary SMT Data value; all Ledger/WSC shape and cardinality assumptions
;; are executable UPLC predicates over it.  A policy key that reaches a
;; canonical Value is exactly 28 bytes; a token name is at most 32 bytes.
(define context-declaration
  (if strict-data-diagnostic?
      (symbolic-data "script_context")
      (symbolic-arbitrary-data "script_context")))
(define policy-declaration
  (let ((base (symbolic-bounded-bytes "policy_id" 28)))
    (symbolic-declaration-with-assumptions
     base
     (list
      (smt-eq
       (smt-seq-length
        (smt-sym (symbolic-declaration-name base)))
       (smt-int 28))
      (if fixed-asset-diagnostic?
          (smt-eq
           (smt-sym (symbolic-declaration-name base))
           (smt-bytes (make-bytevector 28 #x1b)))
          smt-true)))))
(define token-declaration
  (let ((base (symbolic-bounded-bytes "token_name" 32)))
    (symbolic-declaration-with-assumptions
     base
     (list
      (smt-le
       (smt-seq-length
        (smt-sym (symbolic-declaration-name base)))
       (smt-int 32))
      (if fixed-asset-diagnostic?
          (smt-eq
           (smt-sym (symbolic-declaration-name base))
           (smt-bytes (bytevector #x30 #x63)))
          smt-true)))))
(define declarations
  (list context-declaration policy-declaration token-declaration))
(define byte-range-assumptions
  ;; The first mandatory assumption on each bounded ByteString is its finite
  ;; per-element 0..255 guard.  The exact policy length assertion is a separate
  ;; second assumption and is retained.
  (list
   (car (symbolic-declaration-assumptions policy-declaration))
   (car (symbolic-declaration-assumptions token-declaration))))

(define context (smt-parameter 1))
(define policy-id (smt-parameter 2))
(define token-name (smt-parameter 3))

(define normalized-ledger
  (smt-normalize-flat-term
   ;; This combined UPLC predicate supplies the Ledger envelope, literal
   ;; collection ceilings, and WSC/I42 inline-datum pre-state restriction.
   (wsc-transfer-script-context-valid?/bounded
    context maximum-inputs maximum-reference-inputs maximum-outputs
    maximum-auxiliary-collection-size
    value-unroll-limit value-token-unroll-limit)))
(define normalized-validator
  (smt-normalize-flat-term
   (app configured-validator context)))
(define normalized-property
  (smt-normalize-flat-term
   (programmable-token-explicit-counterexample?
    context policy-id token-name)))

(unless (and normalized-ledger normalized-validator normalized-property)
  (error 'run-explicit-asset-property "UPLC normalization failed"))

(define (trim-whitespace text)
  (let ((length (string-length text)))
    (let find-start ((start 0))
      (if (and (< start length)
               (char-whitespace? (string-ref text start)))
          (find-start (+ start 1))
          (let find-end ((end length))
            (if (and (> end start)
                     (char-whitespace? (string-ref text (- end 1))))
                (find-end (- end 1))
                (substring text start end)))))))

(define (first-token output)
  (let ((length (string-length output)))
    (let loop ((index 0))
      (if (or (= index length)
              (char-whitespace? (string-ref output index)))
          (substring output 0 index)
          (loop (+ index 1))))))

(define (substring-index text needle start)
  (let ((text-length (string-length text))
        (needle-length (string-length needle)))
    (let search ((index start))
      (cond
       ((> (+ index needle-length) text-length) #f)
       ((let match ((offset 0))
          (or (= offset needle-length)
              (and
               (char=? (string-ref text (+ index offset))
                       (string-ref needle offset))
               (match (+ offset 1)))))
        index)
       (else (search (+ index 1)))))))

(define (string-contains? text needle)
  (and (substring-index text needle 0) #t))

(define (string-prefix? prefix text)
  (and (<= (string-length prefix) (string-length text))
       (string=? prefix (substring text 0 (string-length prefix)))))

(define (string-replace-all/count text needle replacement)
  (let ((output (open-output-string))
        (needle-length (string-length needle)))
    (let loop ((start 0) (count 0))
      (let ((index (substring-index text needle start)))
        (if index
            (begin
              (put-string output (substring text start index))
              (put-string output replacement)
              (loop (+ index needle-length) (+ count 1)))
            (begin
              (put-string output (substring text start (string-length text)))
              (values (get-output-string output) count)))))))

(define (status-only-smtlib smtlib)
  (let-values (((status-only model-command-count)
                (string-replace-all/count smtlib "(get-model)" "")))
    (unless (= model-command-count 1)
      (assertion-violation
       'run-explicit-asset-property
       "expected exactly one get-model command"
       model-command-count))
    status-only))

(define protocol-params-bytes-expression
  (string-append
   "(seq.++"
   (apply string-append
          (map (lambda (ignored) " (seq.unit 16)")
               (make-list 28 #f)))
   ")"))

;; This proof-only abstraction removes sequence reasoning while preserving a
;; conservative model of every ByteString observation in this finite, fully
;; unrolled query.  For any concrete model, the finitely many byte values that
;; occur in comparisons can be mapped to atoms, their real lengths, and integer
;; ranks in lexicographic order.  The abstract formula also admits collisions
;; and impossible lengths, so it is an over-approximation: UNSAT is sound, while
;; SAT would require replay against concrete ByteStrings.
;;
;; Fail closed if the generated query gains any ByteString operation other than
;; equality, length, empty/literal construction, and lexicographic ordering.
(define (abstract-byte-strings smtlib)
  (let ((output (open-output-string))
        (sort-count 0)
        (removed-definition-count 0)
        (ordering-count 0)
        (length-count 0)
        (empty-count 0)
        (literal-count 0))
    (define (rewrite-expression line)
      (let-values (((with-length lengths)
                    (string-replace-all/count
                     line "(seq.len " "(bytes_len ")))
        (set! length-count (+ length-count lengths))
        (let-values (((with-empty empties)
                      (string-replace-all/count
                       with-length "(as seq.empty Bytes)" "bytes_empty")))
          (set! empty-count (+ empty-count empties))
          (let-values (((with-literal literals)
                        (string-replace-all/count
                         with-empty protocol-params-bytes-expression
                         "bytes_protocol_params")))
            (set! literal-count (+ literal-count literals))
            with-literal))))
    (define (emit line)
      (put-string output line)
      (newline output))
    (let loop ((start 0))
      (unless (= start (string-length smtlib))
        (let* ((newline-index
                (or (substring-index smtlib "\n" start)
                    (string-length smtlib)))
               (line (substring smtlib start newline-index)))
          (cond
           ((string=? line "(define-sort Bytes () (Seq Int))")
            (set! sort-count (+ sort-count 1))
            (emit "(declare-sort Bytes 0)")
            (emit "(declare-const bytes_empty Bytes)")
            (emit "(declare-const bytes_protocol_params Bytes)")
            (emit "(declare-fun bytes_len (Bytes) Int)")
            (emit "(declare-fun bytes_rank (Bytes) Int)"))
           ((or
             (string-prefix? "(define-fun-rec bytes_valid_at " line)
             (string-prefix? "(define-fun bytes_valid " line)
             (string-prefix? "(define-fun-rec bytes_valid_bounded_at " line)
             (string-prefix? "(define-fun bytes_valid_bounded " line)
             (string-prefix? "(define-fun-rec bytes_lt_at " line))
            (set! removed-definition-count
                  (+ removed-definition-count 1)))
           ((string-prefix? "(define-fun bytes_lt " line)
            (set! ordering-count (+ ordering-count 1))
            (emit
             "(define-fun bytes_lt ((a Bytes) (b Bytes)) Bool (< (bytes_rank a) (bytes_rank b)))"))
           (else (emit (rewrite-expression line))))
          (loop (if (= newline-index (string-length smtlib))
                    newline-index
                    (+ newline-index 1))))))
    (let ((abstracted (get-output-string output)))
      (unless (and (= sort-count 1)
                   (= removed-definition-count 5)
                   (= ordering-count 1)
                   (> length-count 0)
                   (> empty-count 0)
                   (not (string-contains? abstracted "seq."))
                   (not (string-contains? abstracted "bytes_valid"))
                   (not (string-contains? abstracted "bytes_lt_at")))
        (assertion-violation
         'run-explicit-asset-property
         "ByteString abstraction rejected an unsupported SMT shape"
         (list sort-count removed-definition-count ordering-count
               length-count empty-count literal-count)))
      abstracted)))

(define (solver-status run)
  (and run
       (let ((output (trim-whitespace (z3-run-stdout run))))
         (and (> (string-length output) 0)
              (case (string->symbol (first-token output))
                ((sat) 'sat)
                ((unsat) 'unsat)
                ((unknown) 'unknown)
                (else #f))))))

;; `compile-with-assertions-checked` seals all UPLC observations into one
;; right-associated Boolean.  Keeping the three top-level observations as
;; three
;; SMT assertions lets Z3 simplify the cheap shape constraints before entering
;; the validator relation.  Only these outer links are split; Boolean structure
;; inside an evaluation outcome remains intact.
(define (split-grouped-conjunction expression expected-count)
  (if (= expected-count 1)
      (list expression)
      (if (and (eq? (smt-expr-tag expression) 'app)
               (string=? (vector-ref expression 1) "and")
               (= (length (vector-ref expression 2)) 2))
          (cons
           (car (vector-ref expression 2))
           (split-grouped-conjunction
            (cadr (vector-ref expression 2))
            (- expected-count 1)))
          (assertion-violation
           'run-explicit-asset-property
           "checked compiler did not preserve the expected assertion group"
           expected-count expression))))

(define (staged-query-smtlib compiled group-count)
  (let* ((commands
          (smt-script-commands (compiled-query-script-copy compiled)))
         (assertions
          (filter
           (lambda (assertion) assertion)
           (map smt-command-assertion commands)))
         (grouped (car (reverse assertions)))
         (replaced 0)
         (byte-guards-removed 0)
         (rewritten
          (fold-right
           (lambda (command result)
             (let ((assertion (smt-command-assertion command)))
               (cond
                ((and assertion
                      (exists
                       (lambda (guard) (equal? assertion guard))
                       byte-range-assumptions))
                 (set! byte-guards-removed (+ byte-guards-removed 1))
                 result)
                ((and assertion (equal? assertion grouped))
                 (set! replaced (+ replaced 1))
                 (let* ((raw-parts
                         (split-grouped-conjunction grouped group-count))
                        (simplified-parts
                         (call-with-smt-expression-sharing
                          (lambda ()
                            (map smt-simplify-bool raw-parts))))
                        ;; Boolean normalization can expose absorption wins,
                        ;; but it can also replace an already excellent CEK
                        ;; DAG with larger freshly interned parents.  Keep the
                        ;; smaller DAG rendering independently per conjunct.
                        (parts
                         (map
                          (lambda (raw simplified)
                            (if (< (string-length
                                    (smt-render-expr-dag simplified))
                                   (string-length (smt-render-expr-dag raw)))
                                simplified raw))
                          raw-parts simplified-parts)))
                   (append
                    (if grouped-assertion?
                        (list (smt-assert (smt-all parts)))
                        (map smt-assert parts))
                    result)))
                (else (cons command result)))))
           '()
           commands)))
    (unless (= replaced 1)
      (assertion-violation
       'run-explicit-asset-property
       "expected exactly one grouped UPLC assertion" replaced))
    (unless (= byte-guards-removed 2)
      (assertion-violation
       'run-explicit-asset-property
       "expected to remove exactly two ByteString element guards"
       byte-guards-removed))
    (let ((rendered
           (smt-render-script-dag (make-smt-command-script rewritten))))
      (if exact-bytes-diagnostic?
          rendered
          (abstract-byte-strings rendered)))))

(define (run-frontier label fuel assertions target)
  (printf "compiling ~a timeout-frontier query...\n" label)
  (flush-output-port (current-output-port))
  (let* ((compiled
          (parameterize
              ((evaluation:current-value-builtin-unroll-limit
                value-unroll-limit)
               (evaluation:current-value-token-unroll-limit
                value-token-unroll-limit))
            (call-with-smt-expression-sharing
             (lambda ()
               (checked:compile-unresolved-with-assertions-diagnostic
                fuel declarations assertions target)))))
         (smtlib
          (and compiled
               (staged-query-smtlib compiled (+ (length assertions) 1)))))
    (if (not smtlib)
        (begin
          (printf "~a frontier compile: rejected\n" label)
          'compile-failed)
        (begin
          (printf "~a frontier SMT-LIB bytes: ~a\n"
                  label (string-length smtlib))
          (flush-output-port (current-output-port))
          (let* ((run (run-z3-raw (status-only-smtlib smtlib)))
                 (status (solver-status run)))
            (printf "~a frontier status: ~a\n" label status)
            status)))))

(define (classify-staged-frontiers)
  (let* ((validator-assertions
          (list
           (assertion-returns-bool
            ledger-fuel #t normalized-ledger)))
         (counterexample-assertions
          (append
           validator-assertions
           (list
            (assertion-succeeds
             validator-fuel normalized-validator))))
         (phases
          (list
           (vector "ledger" ledger-fuel '() normalized-ledger
                   "bounded Ledger/WSC context predicate")
           (vector "production-validator" validator-fuel
                   validator-assertions normalized-validator
                   "production validator")
           (vector "counterexample-predicate" counterexample-fuel
                   counterexample-assertions normalized-property
                   "production-aligned membership and quantity predicate"))))
    (let loop ((remaining phases))
      (if (null? remaining)
          (printf "classification: PROVED -- counterexample query and all staged timeout frontiers are UNSAT\n")
          (let* ((phase (car remaining))
                 (status
                  (run-frontier
                   (vector-ref phase 0)
                   (vector-ref phase 1)
                   (vector-ref phase 2)
                   (vector-ref phase 3)))
                 (description (vector-ref phase 4)))
            (cond
             ((eq? status 'unsat)
              (loop (cdr remaining)))
             ((eq? status 'sat)
              (printf "classification: INCONCLUSIVE -- ~a evaluation can reach the fuel frontier\n"
                      description))
             (else
              (printf "classification: INCONCLUSIVE -- ~a frontier was not decided\n"
                      description))))))))

(define (run-domain-acceptance-check)
  (printf "compiling bounded-domain non-vacuity query...\n")
  (flush-output-port (current-output-port))
  (let* ((compiled
          (parameterize
              ((evaluation:current-value-builtin-unroll-limit
                value-unroll-limit)
               (evaluation:current-value-token-unroll-limit
                value-token-unroll-limit))
            (call-with-smt-expression-sharing
             (lambda ()
               (compile-with-assertions-checked
                expectation-succeeds
                validator-fuel declarations
                (list
                 (assertion-returns-bool
                  ledger-fuel #t normalized-ledger))
                normalized-validator)))))
         (smtlib (and compiled (staged-query-smtlib compiled 2))))
    (unless smtlib
      (printf "bounded-domain acceptance compile: rejected\n")
      (exit 2))
    (printf "bounded-domain acceptance SMT-LIB bytes: ~a\n"
            (string-length smtlib))
    (flush-output-port (current-output-port))
    (let* ((run (run-z3-raw (status-only-smtlib smtlib)))
           (status (solver-status run)))
      (printf "bounded-domain acceptance status: ~a\n" status)
      (case status
        ((sat)
         (printf "non-vacuity SMT candidate: found -- concrete CEK replay is required because the solver domain is an over-approximation\n"))
        ((unsat)
         (printf "non-vacuity: failed -- no bounded context reaches validator success at these fuels\n"))
        (else
         (printf "non-vacuity: inconclusive -- Z3 did not decide the acceptance query\n"))))))

(printf "formula: exists x, policyId, tokenName.\n")
(printf "  UPLC-bounded-ledger/WSC-structural-domain(x)\n")
(printf "  AND production-programmableLogicGlobal-withdrawal-zero(x) succeeds\n")
(printf "  AND UPLC-production-coherent-programmable-policy(x, policyId)\n")
(printf "  AND input-at-base + signed-mint > output-at-base\n")
(printf "executed scripts: programmableLogicGlobal withdrawal-zero only\n")
(printf "reachable-state treatment: WSC datum layouts and selected-policy transfer/mint coherence checked in UPLC\n")
(printf "symbolic declarations: script_context:Data, policy_id:Bytes, token_name:Bytes\n")
(printf "transaction collection bounds: inputs <= ~a, reference inputs <= ~a, outputs <= ~a (literal UPLC checks)\n"
        maximum-inputs maximum-reference-inputs maximum-outputs)
(printf "auxiliary TxInfo/redeemer collection bound: <= ~a (literal UPLC checks)\n"
        maximum-auxiliary-collection-size)
(printf "individual Value-map bounds: policies <= ~a, token names per policy <= ~a\n"
        value-unroll-limit value-token-unroll-limit)
(printf "SMT ByteString element-range guards: removed (sound domain over-approximation)\n")
(printf "SMT ByteString representation: ~a\n"
        (if exact-bytes-diagnostic?
            "exact sequences (diagnostic)"
            "sound finite-observation atom/rank over-approximation"))
(printf "fuels validator/ledger/combined-counterexample: ~a/~a/~a\n"
        validator-fuel ledger-fuel counterexample-fuel)
(printf "Value builtin unroll limit: ~a\n" value-unroll-limit)
(printf "Value token-map unroll limit: ~a\n" value-token-unroll-limit)
(printf "solver timeout seconds: ~a\n" solver-seconds)
(when fixed-asset-diagnostic?
  (printf "asset diagnostic: policy/token fixed to positive-mint fixture identifiers\n"))
(printf "top-level assertion rendering: ~a\n"
        (if grouped-assertion?
            "one cross-conjunct shared DAG"
            "split diagnostic assertions"))
(when strict-data-diagnostic?
  (printf "Data representation diagnostic: recursive data_valid guard enabled\n"))
(when fuel-diagnostic?
  (printf "timeout-frontier diagnostic: enabled\n"))
(flush-output-port (current-output-port))

(when frontier-only?
  (unless fuel-diagnostic?
    (assertion-violation
     'run-explicit-asset-property
     "CIP143_FRONTIER_ONLY requires CIP143_FUEL_DIAGNOSTIC=1"))
  (classify-staged-frontiers)
  (exit 0))

(when acceptance-only?
  (run-domain-acceptance-check)
  (exit 0))

(let* ((compile-start (real-time))
       (compiled
        (parameterize
            ((evaluation:current-value-builtin-unroll-limit
              value-unroll-limit)
             (evaluation:current-value-token-unroll-limit
              value-token-unroll-limit))
          (call-with-smt-expression-sharing
           (lambda ()
             (compile-with-assertions-checked
              (expectation-bool #t)
              property-fuel
              declarations
              (list
               (assertion-returns-bool
                ledger-fuel #t normalized-ledger)
               (assertion-succeeds
                validator-fuel normalized-validator))
              normalized-property)))))
       (compile-ms (- (real-time) compile-start)))
  (printf "compiler ms: ~a\n" compile-ms)
  (unless compiled
    (printf "compile result: rejected/unresolved\n")
    (exit 2))
  (let* ((query-smtlib (staged-query-smtlib compiled 3))
         (output-path (getenv "CIP143_EXPLICIT_SMT_OUT")))
    (printf "SMT-LIB bytes: ~a\n" (string-length query-smtlib))
    (when output-path
      (call-with-output-file
       output-path
       (lambda (port) (put-string port query-smtlib))
       'replace)
      (printf "solver SMT-LIB written: ~a\n" output-path))
    (flush-output-port (current-output-port))
    (if compile-only?
        (printf "solver: skipped (compile-only)\n")
        (let* ((solve-start (real-time))
               (run (run-z3-raw (status-only-smtlib query-smtlib)))
               (solve-ms (- (real-time) solve-start))
               (status (solver-status run)))
          (printf "solver ms: ~a\n" solve-ms)
          (printf "Z3 exit status: ~a\n"
                  (and run (z3-run-exit-status run)))
          (printf "status: ~a\n" status)
          (case status
            ((sat)
             (printf "classification: COUNTEREXAMPLE CANDIDATE -- replay the withdrawal-zero script and predicate\n")
             (let ((model-run (run-z3-raw query-smtlib)))
               (printf "model:\n~a\n"
                       (and model-run
                            (trim-whitespace
                             (z3-run-stdout model-run))))))
            ((unsat)
             (if fuel-diagnostic?
                 (classify-staged-frontiers)
                 (printf "classification: BOUNDED UNSAT -- run with CIP143_FUEL_DIAGNOSTIC=1 before calling this a proof\n")))
            (else
             (printf "classification: INCONCLUSIVE -- Z3 did not decide the query\n")
             (printf "Z3 output: ~a\n"
                     (and run
                          (trim-whitespace (z3-run-stdout run))))))))))
