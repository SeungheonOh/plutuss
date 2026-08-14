;;; End-to-end CIP-143 programmable-token property experiment.
;;;
;;; Usage (from the Plutuss repository root):
;;;   CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
;;;     chez --script cip-143-prop/run-property.ss no-mint native
;;;   CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
;;;     chez --script cip-143-prop/run-property.ss positive-mint bounded
;;;   CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
;;;     chez --script cip-143-prop/run-property.ss symbolic-context native
;;;   CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
;;;     chez --script cip-143-prop/run-property.ss \
;;;       symbolic-witness native symbolic-token combined 250
;;; Optional trailing arguments are TOKEN-MODE, SCOPE, CEK-FUEL, and MAX-LENGTH.
;;; Set CIP143_SMT_OUT to write the exact status-only SMT-LIB sent to Z3.
(import (chezscheme)
        (plutuss)
        (plutuss smt syntax)
        (prefix (plutuss smt compiler recursion) recursion:)
        (cip143 artifact)
        (cip143 context)
        (cip143 predicate)
        (prefix (cip143 symbolic-context) arbitrary:)
        (prefix (cip143 ledger-symbolic-context) ledger:)
        (prefix (cip143 ledger-shape-context) shape:)
        (prefix (cip143 ledger-smt-query) ledger-smt:)
        (prefix (cip143 bounded-symbolic-context) bounded:))

(z3-command "z3 -T:90 -smt2 -in")

(define production-script-path
  "cip-143-prop/wsc-poc/generated/scripts/unapplied/prod/programmableLogicGlobal.json")
(define protocol-params-currency (make-bytevector 28 #x10))
;; This constant is used only to find the integer leaves that the upstream
;; fixture generator initialized.  The UPLC property never receives it: it
;; obtains the policy from the authenticated linked-list reference datum.
(define fixture-programmable-currency (make-bytevector 28 #x1b))
(define fixture-programmable-token (bytevector #x30 #x63)) ; ASCII "0c"

(define (var name) (vector 'var name))
(define (lam name body) (vector 'lam name body))
(define (app function argument) (vector 'app function argument))
(define (delay term) (vector 'delay term))
(define (force term) (vector 'force term))
(define (data-constant datum) (vector 'con (cons 'data datum)))
(define (bool-constant value) (vector 'con (cons 'bool value)))
(define (lazy-if-term condition yes no)
  (force
   (app
    (app
     (app (force (vector 'builtin "ifThenElse")) condition)
     (delay yes))
    (delay no))))

(define canonical-hoisted-fix
  (let ((half
         (lam "x"
              (app (var 2)
                   (lam "v" (app (app (var 2) (var 2)) (var 1)))))))
    (lam "f" (app half half))))
(define canonical-pfix-left (lam "r" (app (var 1) (var 1))))

(define (node? term tag length)
  (and (vector? term) (= (vector-length term) length)
       (eq? (vector-ref term 0) tag)))

;; Keep UPLC semantics but hide all three Plutarch fixed-point shapes from the
;; recognizer.  `force (delay f)` is deliberately not simplified by the source
;; normalizer, so this gives an experiment-only old bounded-expansion baseline.
(define (mask-native-recursion root)
  (define (fixed-point-redex? left right)
    (or (term-alpha-eq? left canonical-hoisted-fix)
        (term-alpha-eq? left canonical-pfix-left)
        (and (node? left 'lam 3) (term-alpha-eq? left right))))
  (let walk ((term root))
    (case (vector-ref term 0)
      ((var con builtin uerror) term)
      ((delay) (delay (walk (vector-ref term 1))))
      ((force) (force (walk (vector-ref term 1))))
      ((lam) (lam (vector-ref term 1) (walk (vector-ref term 2))))
      ((app)
       (let ((left (vector-ref term 1)) (right (vector-ref term 2)))
         (app (if (fixed-point-redex? left right)
                  (force (delay (walk left)))
                  (walk left))
              (walk right))))
      ((constr)
       (vector 'constr (vector-ref term 1)
               (map walk (vector-ref term 2))))
      ((case)
       (vector 'case (walk (vector-ref term 1))
               (map walk (vector-ref term 2))))
      (else (error 'mask-native-recursion "unknown UPLC node" term)))))

(define (fixture-path case-name)
  (case case-name
    ((no-mint) "cip-143-prop/fixtures/no-mint-context.cbor.hex")
    ((positive-mint)
     "cip-143-prop/fixtures/positive-mint-context.cbor.hex")
    (else (error 'run-property "unknown case" case-name))))

(define (only-path paths label)
  (unless (= (length paths) 1)
    (error 'run-property "expected exactly one selected-token path"
           label paths))
  (car paths))

(define (paths-for-field paths field-index)
  (filter
   (lambda (path)
     (path-under-context-tx-info-field? path field-index))
   paths))

(define (case-components case-name token-mode maximum-length scope)
  (if (memq case-name
            '(symbolic-context ledger-symbolic-context
                               ledger-unconstrained-context
                               ledger-shape-upper-bound
                               ledger-shape-partition symbolic-witness))
      (let* ((arbitrary? (eq? case-name 'symbolic-context))
             (ledger?
              (memq case-name
                    '(ledger-symbolic-context ledger-unconstrained-context
                                              ledger-shape-upper-bound
                                              ledger-shape-partition)))
             (partition? (eq? case-name 'ledger-shape-partition))
             (shape-upper? (eq? case-name 'ledger-shape-upper-bound))
             (needs-observations?
              (memq scope
                    '(combined compile-only predicate-only
                               predicate-compile-only)))
             (context-declarations
              (cond
               (arbitrary?
                (arbitrary:length-bounded-symbolic-script-context-declarations
                 maximum-length))
               (partition?
                    (shape:ledger-partition-script-context-declarations
                     maximum-length 1 2 2))
               (shape-upper?
                (shape:ledger-symbolic-script-context-declarations
                 maximum-length))
               (ledger?
                    (ledger:ledger-symbolic-script-context-declarations
                     maximum-length))
               (else
                (bounded:bounded-symbolic-script-context-declarations))))
             (observation-declarations
              (if (or arbitrary? (not needs-observations?))
                  '()
                  (list (symbolic-integer "observed_input_qty")
                        (symbolic-integer "observed_output_qty")
                        (symbolic-integer "observed_mint_qty"))))
             (first-observation-index (+ (length context-declarations) 1)))
        ;; A satisfying model is a schema-typed ScriptContext accepted by the
        ;; production validator for which selected output exceeds input plus
        ;; mint. Only the legacy arbitrary query adds explicit collection
        ;; length bounds. The Ledger-shaped query uses recursive list
        ;; declarations with independent 20-step SMT schema fuel.
        ;; The legacy fixed-shape witness's three trailing declarations merely
        ;; expose UPLC-computed quantities in Z3's model.
        (values
         #f '()
         (append context-declarations observation-declarations)
         (cond
          (arbitrary?
           (arbitrary:length-bounded-symbolic-script-context-term))
          (partition?
           (shape:ledger-partition-script-context-term
            maximum-length 1 2 2))
          (shape-upper?
           (shape:ledger-symbolic-script-context-term maximum-length))
          (ledger?
           (ledger:ledger-symbolic-script-context-term maximum-length))
          (else (bounded:bounded-symbolic-script-context-term)))
         (cond
          (arbitrary?
           (arbitrary:length-bounded-symbolic-token-name-term))
          (partition?
           (shape:ledger-partition-token-name-term
            maximum-length 1 2 2))
          (shape-upper?
           (shape:ledger-symbolic-token-name-term maximum-length))
          (ledger?
           (ledger:ledger-symbolic-token-name-term maximum-length))
          (else (bounded:bounded-symbolic-token-name-term)))
         (and
          (not arbitrary?) needs-observations?
          (list (smt-parameter first-observation-index)
                (smt-parameter (+ first-observation-index 1))
                (smt-parameter (+ first-observation-index 2))))
         (cond
          (arbitrary? maximum-length)
          (else #f))))
      (let* ((datum (read-cbor-hex-data (fixture-path case-name)))
         (paths
          (find-asset-quantity-paths
           datum fixture-programmable-currency fixture-programmable-token))
         (input-path (only-path (paths-for-field paths 0) 'input))
         (output-path (only-path (paths-for-field paths 2) 'output))
         (mint-paths (paths-for-field paths 4))
         (expected-mint-paths (if (eq? case-name 'positive-mint) 1 0)))
    (unless (= (length mint-paths) expected-mint-paths)
      (error 'run-property "unexpected selected-token mint paths" mint-paths))
    (unless (= (length paths) (+ 2 expected-mint-paths))
      (error 'run-property "selected token also occurs outside the tested flow"
             paths))
    (let* ((ground-mode?
            (memq token-mode '(ground rebuilt-ground)))
           (quantity-declarations
            (if ground-mode?
                '()
                (append
                 (list (symbolic-integer "input_qty")
                       (symbolic-integer "output_qty"))
                 (if (= expected-mint-paths 1)
                     (list (symbolic-integer "mint_qty"))
                     '()))))
           (declarations
            (case token-mode
              ((symbolic-token)
               (append quantity-declarations
                       (list (symbolic-bytes "token_name"))))
              ((fixture-token) quantity-declarations)
              ((ground rebuilt-ground) '())
              (else (error 'run-property "unknown token mode" token-mode))))
           (replacements
            (case token-mode
              ((ground) '())
              ((rebuilt-ground)
               (map
                (lambda (path)
                  (cons
                   path
                   (vector
                    'con
                    (cons 'integer (cadr (data-ref-path datum path))))))
                (append (list input-path output-path) mint-paths)))
              (else
               (append
                (list (cons input-path (smt-parameter 1))
                      (cons output-path (smt-parameter 2)))
                (if (= expected-mint-paths 1)
                    (list (cons (car mint-paths) (smt-parameter 3)))
                    '())))))
           (context-template (data->uplc-template datum replacements))
           (token-name-parameter
            (case token-mode
              ((symbolic-token) (smt-parameter (length declarations)))
              ((fixture-token)
               (vector 'con
                       (cons 'bytestring fixture-programmable-token)))
              ((ground rebuilt-ground)
               (vector 'con
                       (cons 'bytestring fixture-programmable-token))))))
        (values datum paths declarations context-template
                token-name-parameter #f #f)))))

(define (query-term context-template token-name observations
                    collection-limit scope)
  (let* ((program (cdr (text-envelope-program production-script-path)))
         (params (data-constant (list 'B protocol-params-currency)))
         (context-variable (var "context"))
         (validator-call
          (app (app program params) context-variable))
         (violation
          (cond
           ((and observations collection-limit)
            (programmable-token-violation-predicate/observed
             context-variable token-name
             (car observations) (cadr observations) (caddr observations)
             collection-limit))
           (observations
            (programmable-token-violation-predicate/observed
             context-variable token-name
             (car observations) (cadr observations) (caddr observations)))
           (collection-limit
            (programmable-token-violation-predicate
             context-variable token-name collection-limit))
           (else
            (programmable-token-violation-predicate
             context-variable token-name)))))
    (app
     (lam "context"
          (case scope
            ((combined compile-only)
             ;; For a query that expects Boolean true, this is equivalent to
             ;; sequencing the validator first: true is reachable exactly when
             ;; the violation is true and the production validator succeeds.
             ;; Putting the negative-space predicate in control position lets
             ;; the compiler discard the validator call when the loose ledger
             ;; constraints already make that space empty.  Recursion
             ;; discovery still sees and natively compiles every fixpoint in
             ;; the complete production UPLC term.
             (lazy-if-term
              violation
              (app (lam "validator_result" (bool-constant #t))
                   validator-call)
              (bool-constant #f)))
            ((validator-only validator-compile-only)
             (app (lam "validator_result"
                       (bool-constant #t))
                  validator-call))
            ((predicate-only predicate-compile-only) violation)
            (else (error 'query-term "unknown query scope" scope))))
     context-template)))

(define (native-binding-count normalized)
  (let ((plan (recursion:native-recursion-discover normalized)))
    (if plan
        (length (recursion:native-recursion-plan-bindings plan))
        0)))

(define (native-definition-stats compiled)
  (let ((groups 0) (functions 0))
    (for-each
     (lambda (command)
       (when (eq? (smt-command-tag command) 'define-funs-rec)
         (let ((native
                (filter
                 (lambda (declaration)
                   (let ((name (smt-recursive-declaration-name declaration)))
                     (and (>= (string-length name) 5)
                          (string=? (substring name 0 5) "$rec$"))))
                 (smt-command-recursive-declarations command))))
           (unless (null? native)
             (set! groups (+ groups 1))
             (set! functions (+ functions (length native)))))))
     (smt-script-commands (compiled-query-script-copy compiled)))
    (values groups functions)))

(define (string-index-from text needle start)
  (let ((limit (- (string-length text) (string-length needle))))
    (let loop ((index start))
      (cond ((> index limit) #f)
            ((string=? needle
                       (substring text index (+ index (string-length needle))))
             index)
            (else (loop (+ index 1)))))))

(define (print-model-value model name)
  (let* ((rendered-name (smt-sanitize name))
         (index
          (string-index-from
           model (string-append "(define-fun " rendered-name " ()") 0)))
    (when index
      (let ((end (min (string-length model) (+ index 160))))
        (printf "model ~a: ~a\n" name (substring model index end))))))

(define (run case-name mode token-mode scope fuel maximum-length)
  (call-with-values
   (lambda ()
     (case-components case-name token-mode maximum-length scope))
   (lambda (datum paths declarations context-template token-name observations
                  collection-limit)
     (printf
      "case: ~a\nmode: ~a\ntoken mode: ~a\nscope: ~a\nfuel: ~a\nMAX_LENGTH argument: ~a\n"
      case-name mode token-mode scope fuel maximum-length)
     (when (memq case-name
                 '(ledger-symbolic-context ledger-unconstrained-context
                                           ledger-shape-upper-bound
                                           ledger-shape-partition))
       (printf
        (case case-name
          ((ledger-shape-partition)
           "effective shape partition: inputs = 1, outputs = 2, reference inputs = 2; byte ranges checked\n")
          ((ledger-unconstrained-context)
           "effective SMT Data domain: no shape, depth, width, list-length, or byte-range guards\n")
          (else
           "effective static SMT bounds: inputs <= 20, outputs <= 20, reference inputs <= 20; byte ranges unchecked\n"))))
     (if datum
         (begin
           (printf "fixture CBOR bytes: ~a\n"
                   (bytevector-length (cbor-encode datum)))
           (printf "linked-list currency extracted by UPLC: ~a\n"
                   (pretty-term
                    (uplc-eval
                     (transfer-directory-currency-symbol
                      (data-constant datum)))))
           (for-each
            (lambda (path)
              (printf "selected-token quantity ~a = ~a\n"
                      (data-path->string path)
                      (cadr (data-ref-path datum path))))
            paths))
         (printf
          (string-append
           (if (eq? case-name 'ledger-unconstrained-context)
               "context source: constructed symbolic ScriptContext with unconstrained Data containers (no fixture)\n"
               "context source: schema-typed symbolic ScriptContext (no fixture)\n")
           (case case-name
             ((symbolic-context)
              (string-append
               "symbolic inputs: arbitrary recursive collections + four "
               "symbolic lengths + context shell + token name\n"
               "collection cardinalities: independently chosen from 0 "
               "through the maximum (upper bound only; not fixed)\n"))
             ((ledger-symbolic-context)
              (string-append
               "symbolic inputs: three statically bounded Ledger-API-shaped recursive "
               "collections + bounded auxiliary Data + token name\n"
               "collection cardinalities: inputs, outputs, and reference "
               "inputs use independent 20-step SMT schema fuel (not CEK fuel)\n"
               "validation traversal: static schema/Data container fuel; "
               "byte ranges deliberately over-approximated; no "
               "generic data_valid or dlist_valid assumptions\n"
               "structure boundary: every collection element is checked as "
               "Plutus V3 Ledger Data; each inline datum is WSC global params, "
               "a WSC directory node, or I 42\n"))
             ((ledger-unconstrained-context)
              (string-append
               "symbolic inputs: the same composed ScriptContext shell, but its "
               "transaction collections and auxiliary Data containers are arbitrary\n"
               "diagnostic boundary: no Ledger/WSC schema assertions, no Data "
               "depth/width/list guards, and no byte-range guards\n"))
             ((ledger-shape-partition)
              (string-append
               "symbolic inputs: fixture-free 1/2/2 Ledger/WSC constructor partition "
               "with symbolic hashes, policies, token names, quantities, and indices\n"
               "cardinality purpose: existential acceptance/counterexample benchmark; "
               "not the complete <=20 domain\n"))
             ((ledger-shape-upper-bound)
              (string-append
               "symbolic inputs: fixture-free Ledger/WSC constructor partition "
               "with three independent lengths from 0 through 20\n"
               "diagnostic status: complete cardinality range in one formula, "
               "but the production validator currently times out\n"))
             (else
              "symbolic inputs: 67 fixed-shape leaves + context shell + token name\n"))
           (case scope
             ((combined compile-only)
              (string-append
               "query meaning: validator succeeds AND loose validity "
               "AND output UTxO quantity > input UTxO quantity\n"))
             ((validator-only validator-compile-only)
              "query meaning: validator succeeds\n")
             ((predicate-only predicate-compile-only)
              (string-append
               "query meaning: loose validity AND output UTxO "
               "quantity > input UTxO quantity\n"))
             (else "")))))
     (flush-output-port (current-output-port))
     (printf "building combined UPLC term...\n")
     (flush-output-port (current-output-port))
     (let* ((source
             (query-term context-template token-name observations
                         collection-limit scope))
            (_built
             (begin
               (printf "combined UPLC term built; normalizing...\n")
               (flush-output-port (current-output-port))))
            (normalize-start (real-time))
            (normalized (smt-normalize-flat-term source))
            (normalize-ms (- (real-time) normalize-start)))
       (unless normalized (error 'run-property "UPLC normalization failed"))
       (printf "normalization ms: ~a\n" normalize-ms)
       (flush-output-port (current-output-port))
       (let* ((prepared
               (case mode
                 ((native) normalized)
                 ((bounded) (mask-native-recursion normalized))
                 (else (error 'run-property "unknown mode" mode))))
              (recognize-start (real-time))
              (recognized (native-binding-count prepared))
              (recognize-ms (- (real-time) recognize-start))
              (compile-start (real-time))
              (_recognized
               (begin
                 (printf "recognized native recursion points: ~a (~a ms)\n"
                         recognized recognize-ms)
                 (printf "compiling symbolic query...\n")
                 (flush-output-port (current-output-port))))
              (compiled (compile-bool-true fuel declarations prepared))
              (compile-ms (- (real-time) compile-start)))
         (printf "compiler ms: ~a\n" compile-ms)
         (unless compiled
           (printf "compile result: rejected/unresolved\n")
           (exit 2))
         (let* ((ledger-query-start (real-time))
                (ledger-query
                 (and (memq case-name
                            '(ledger-symbolic-context
                                                      ledger-unconstrained-context
                                                      ledger-shape-upper-bound
                                                      ledger-shape-partition))
                      (if (eq? case-name 'ledger-unconstrained-context)
                          (ledger-smt:make-ledger-smt-query/unconstrained
                           compiled declarations)
                          (ledger-smt:make-ledger-smt-query
                           compiled declarations
                           (not (eq? case-name
                                    'ledger-shape-partition))))))
                (ledger-query-ms (- (real-time) ledger-query-start))
                (script-copy
                 (if ledger-query
                     (ledger-smt:ledger-smt-query-script ledger-query)
                     (compiled-query-script-copy compiled)))
                (smtlib
                 (if ledger-query
                     (ledger-smt:ledger-smt-query-smtlib ledger-query)
                     (compiled-query-smtlib compiled)))
                (status-smtlib
                 (if ledger-query
                     (ledger-smt:ledger-smt-query-status-smtlib ledger-query)
                     (compiled-query-status-smtlib compiled)))
                (smt-output-path (getenv "CIP143_SMT_OUT")))
           (when ledger-query
             (printf "CIP-143 SMT extension ms: ~a\n" ledger-query-ms))
           (call-with-values
            (lambda () (native-definition-stats compiled))
            (lambda (groups functions)
              (printf "native UPLC groups/functions: ~a/~a\n"
                      groups functions)))
           (printf "SMT-LIB bytes: ~a\n" (string-length smtlib))
           (when smt-output-path
             (call-with-output-file
              smt-output-path
              (lambda (port) (put-string port status-smtlib))
              'replace)
             (printf "exact Z3 status query written: ~a (~a bytes)\n"
                     smt-output-path (string-length status-smtlib)))
           (let* ((assertions (smt-script-assertions script-copy))
                  ;; Declaration assumptions precede the single grouped query
                  ;; assertion, so inspect the last assertion in the script.
                  (assertion
                   (and (pair? assertions) (car (reverse assertions)))))
             (printf "top-level assertion: ~a~a\n"
                     (and assertion (smt-expr-tag assertion))
                     (if (and assertion
                              (eq? (smt-expr-tag assertion) 'app))
                         (string-append "/" (vector-ref assertion 1))
                         ""))
             (printf "top-level assertion simplifies to false: ~a\n"
                     (and assertion
                          (smt-false? (smt-simplify-bool assertion)))))
           (flush-output-port (current-output-port))
           (if (memq scope
                     '(compile-only validator-compile-only
                                    predicate-compile-only))
               (printf "solver: skipped (compile-only scope)\n")
               (let* ((solve-start (real-time))
                      (result
                       (if ledger-query
                           (ledger-smt:ledger-smt-query-solve ledger-query)
                           (solve-compiled-query compiled)))
                      (solve-ms (- (real-time) solve-start))
                      (status
                       (and result
                            (if ledger-query
                                (ledger-smt:ledger-smt-result-status result)
                                (z3-result-status result)))))
                 (printf "solver ms: ~a\n" solve-ms)
                 (printf "status: ~a\n" status)
                 (when (eq? status 'sat)
                   (let ((model
                          (if ledger-query
                              (ledger-smt:ledger-smt-result-model-output result)
                              (z3-result-model-output result))))
                     (for-each (lambda (name) (print-model-value model name))
                               '("input_qty" "output_qty" "mint_qty"
                                 "observed_input_qty"
                                 "observed_output_qty"
                                 "observed_mint_qty"
                                 "tx_inputs_length"
                                 "tx_reference_inputs_length"
                                 "tx_outputs_length"
                                 "tx_datums_length"
                                 "token_name"))
                     (when ledger-query
                       (printf "witness values: ~a\n" model))))))))))))

(let* ((arguments (cdr (command-line)))
       (case-name
        (and (pair? arguments) (string->symbol (car arguments))))
       (mode
        (and (pair? arguments) (pair? (cdr arguments))
             (string->symbol (cadr arguments))))
       (token-mode
        (if (and (pair? arguments) (pair? (cdr arguments))
                 (pair? (cddr arguments)))
            (string->symbol (caddr arguments))
            'symbolic-token))
       (scope
        (if (and (pair? arguments) (pair? (cdr arguments))
                 (pair? (cddr arguments)) (pair? (cdddr arguments)))
            (string->symbol (cadddr arguments))
            'combined))
       (fuel
        (if (and (pair? arguments) (pair? (cdr arguments))
                 (pair? (cddr arguments)) (pair? (cdddr arguments))
                 (pair? (cddddr arguments)))
            (let ((parsed (string->number (car (cddddr arguments)))))
              (unless (and parsed (integer? parsed) (exact? parsed)
                           (>= parsed 0))
                (error 'run-property "fuel must be a nonnegative integer"))
              parsed)
            100000))
       (maximum-length
        (if (>= (length arguments) 6)
            (let ((parsed (string->number (list-ref arguments 5))))
              (unless (and parsed (integer? parsed) (exact? parsed)
                           (>= parsed 0) (<= parsed 100))
                (error 'run-property
                       "maximum length must be an integer from 0 through 100"))
              parsed)
            20)))
  (unless (and case-name mode)
    (error 'run-property "expected CASE and MODE arguments"))
  (run case-name mode token-mode scope fuel maximum-length))
