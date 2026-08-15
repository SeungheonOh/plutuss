;;; One-symbol, UPLC-owned WSC counterexample query.
;;;
;;; SMT declares only:
;;;   script_context : Data
;;;
;;; The UPLC term itself checks the WSC-relevant Plutus V3 ScriptContext
;;; structure, searches for a programmable-token balance violation, and runs
;;; the pinned production validator.  The asserted Boolean is therefore:
;;;
;;;   contextValid(x)
;;;   && exists programmable asset. input(x) + mint(x) < output(x)
;;;   && programmableLogicGlobal(protocolParamsCS, x) succeeds
;;;
;;; `unsat` is the desired negative-space result.
(import (chezscheme)
        (plutuss)
        (plutuss smt syntax)
        (plutuss smt solver)
        (prefix (plutuss smt compiler recursion) recursion:)
        (cip143 artifact)
        (cip143 context)
        (cip143 predicate)
        (cip143 uplc-script-context))

(define production-script-path
  "cip-143-prop/wsc-poc/generated/scripts/unapplied/prod/programmableLogicGlobal.json")
(define fixture-path
  "cip-143-prop/fixtures/positive-mint-context.cbor.hex")
(define protocol-params-currency (make-bytevector 28 #x10))
(define fixture-programmable-currency (make-bytevector 28 #x1b))
(define fixture-programmable-token (bytevector #x30 #x63))

(define (var name) (vector 'var name))
(define (lam name body) (vector 'lam name body))
(define (app function argument) (vector 'app function argument))
(define (delay-term term) (vector 'delay term))
(define (force-term term) (vector 'force term))
(define (constant type value) (vector 'con (cons type value)))
(define true-term (constant 'bool #t))
(define false-term (constant 'bool #f))

(define (lazy-if condition yes no)
  (force-term
   (app
    (app
     (app (force-term (vector 'builtin "ifThenElse")) condition)
     (delay-term yes))
    (delay-term no))))

(define (data-constant datum)
  (constant 'data datum))

(define (positive-integer-argument arguments index default who)
  (if (> (length arguments) index)
      (let ((value (string->number (list-ref arguments index))))
        (unless (and value (integer? value) (exact? value) (> value 0))
          (assertion-violation who "expected a positive integer argument"
                               (list-ref arguments index)))
        value)
      default))

(define arguments (cdr (command-line)))
(define compile-fuel
  (positive-integer-argument arguments 0 250 'run-uplc-property))
(define solver-seconds
  (positive-integer-argument arguments 1 300 'run-uplc-property))
(define query-layout
  (if (> (length arguments) 2)
      (string->symbol (list-ref arguments 2))
      'monolithic))
(unless (memq query-layout '(monolithic split context property validator))
  (assertion-violation
   'run-uplc-property
   "query layout must be monolithic, split, context, property, or validator"
   query-layout))
(z3-command (format "z3 -T:~a -smt2 -in" solver-seconds))

(define production-program
  (cdr (text-envelope-program production-script-path)))
(define configured-validator
  (app production-program
       (data-constant (list 'B protocol-params-currency))))

(define context-variable (var "script_context_argument"))
(define context-valid
  (wsc-transfer-script-context-valid? context-variable))
(define property-violation
  (programmable-token-property-violation? context-variable))
(define validator-call
  (app configured-validator context-variable))
(define validator-succeeds
  (app (lam "ignored_validator_result" true-term) validator-call))

;; One UPLC wrapper is the primary experiment.  The optional split layout
;; compiles the same three UPLC observations independently for diagnosis.
(define monolithic-query-source
  (app
   (lam
    "script_context_argument"
    (lazy-if
     context-valid
     (lazy-if property-violation validator-succeeds false-term)
     false-term))
   (smt-parameter 1)))
(define context-valid-source
  (app
   (lam "script_context_argument" context-valid)
   (smt-parameter 1)))
(define property-violation-source
  (app
   (lam "script_context_argument" property-violation)
   (smt-parameter 1)))
(define validator-source
  (app configured-validator (smt-parameter 1)))

(define declaration (symbolic-data "script_context"))
(define declarations (list declaration))

(define (native-binding-count normalized)
  (let ((plan (recursion:native-recursion-discover normalized)))
    (if plan
        (length (recursion:native-recursion-plan-bindings plan))
        0)))

;; Every Z/pfix encoding ultimately contains `r r`.  Counting distinct
;; normalized self-application nodes is a useful independent check that native
;; discovery did not mistake "some recognized recursion" for "all recursion
;; was recognized".
(define (self-application-redex-count term)
  (let ((seen (make-eq-hashtable)) (count 0))
    (define (walk current)
      (when (and (vector? current)
                 (> (vector-length current) 0)
                 (not (hashtable-ref seen current #f)))
        (hashtable-set! seen current #t)
        (case (vector-ref current 0)
          ((app)
           (let ((function (vector-ref current 1))
                 (argument (vector-ref current 2)))
             (when (and (vector? function) (= (vector-length function) 2)
                        (eq? (vector-ref function 0) 'var)
                        (vector? argument) (= (vector-length argument) 2)
                        (eq? (vector-ref argument 0) 'var)
                        (= (vector-ref function 1)
                           (vector-ref argument 1)))
               (set! count (+ count 1)))
             (walk function)
             (walk argument)))
          ((lam) (walk (vector-ref current 2)))
          ((delay force) (walk (vector-ref current 1)))
          ((constr) (for-each walk (vector-ref current 2)))
          ((case)
           (walk (vector-ref current 1))
           (for-each walk (vector-ref current 2)))
          (else (void)))))
    (walk term)
    count))

(define (remaining-self-application-redex-count normalized)
  (let ((plan (recursion:native-recursion-discover normalized)))
    (self-application-redex-count
     (if plan (recursion:native-recursion-plan-term plan) normalized))))

(define (trace-remaining-self-applications label normalized)
  (when (getenv "CIP143_REDEX_TRACE")
    (let* ((plan (recursion:native-recursion-discover normalized))
           (term (if plan (recursion:native-recursion-plan-term plan)
                     normalized))
           (seen (make-eq-hashtable)))
      (define (take-at-most values count)
        (if (or (= count 0) (null? values)) '()
            (cons (car values) (take-at-most (cdr values) (- count 1)))))
      (define (application-summary current)
        (let loop ((node current) (arity 0))
          (if (and (vector? node) (= (vector-length node) 3)
                   (eq? (vector-ref node 0) 'app))
              (loop (vector-ref node 1) (+ arity 1))
              (list 'application arity
                    (and (vector? node) (> (vector-length node) 0)
                         (if (eq? (vector-ref node 0) 'var)
                             (list 'var (vector-ref node 1))
                             (vector-ref node 0)))))))
      (define (node-summary current role)
        (let ((tag (vector-ref current 0)))
          (case tag
            ((app) (cons role (application-summary current)))
            ((lam) (list role 'lambda (vector-ref current 1)))
            ((case)
             (list role 'case
                   (and (vector? (vector-ref current 1))
                        (vector-ref (vector-ref current 1) 0))
                   (length (vector-ref current 2))))
            ((constr)
             (list role 'constructor (vector-ref current 1)
                   (length (vector-ref current 2))))
            (else (list role tag)))))
      (define (walk current reverse-path)
        (when (and (vector? current) (> (vector-length current) 0)
                   (not (hashtable-ref seen current #f)))
          (hashtable-set! seen current #t)
          (case (vector-ref current 0)
            ((app)
             (let ((function (vector-ref current 1))
                   (argument (vector-ref current 2)))
               (when (and (vector? function) (= (vector-length function) 2)
                          (eq? (vector-ref function 0) 'var)
                          (vector? argument) (= (vector-length argument) 2)
                          (eq? (vector-ref argument 0) 'var)
                          (= (vector-ref function 1)
                             (vector-ref argument 1)))
                 (printf "remaining r-r ~a index=~a path=~s\n"
                         label (vector-ref function 1)
                         (take-at-most reverse-path 14)))
               (walk function
                     (cons (node-summary current 'function-of) reverse-path))
               (walk argument
                     (cons (node-summary current 'argument-of) reverse-path))))
            ((lam)
             (walk (vector-ref current 2)
                   (cons (node-summary current 'body-of) reverse-path)))
            ((delay force)
             (walk (vector-ref current 1)
                   (cons (node-summary current 'inside) reverse-path)))
            ((constr)
             (for-each
              (lambda (field)
                (walk field
                      (cons (node-summary current 'field-of) reverse-path)))
              (vector-ref current 2)))
            ((case)
             (walk (vector-ref current 1)
                   (cons (node-summary current 'scrutinee-of) reverse-path))
             (for-each
              (lambda (alternative)
                (walk alternative
                      (cons (node-summary current 'alternative-of)
                            reverse-path)))
              (vector-ref current 2)))
            (else (void)))))
      (walk term '()))))

(define (native-definition-count compiled)
  (define (native-name? name)
    (and (string? name)
         (>= (string-length name) 5)
         (string=? (substring name 0 5) "$rec$")))
  (fold-left
   (lambda (count command)
     (case (smt-command-tag command)
       ((define-fun)
        (+ count (if (native-name? (vector-ref command 1)) 1 0)))
       ((define-funs-rec)
        (+ count
           (length
            (filter
             (lambda (recursive-declaration)
               (native-name?
                (smt-recursive-declaration-name recursive-declaration)))
             (smt-command-recursive-declarations command)))))
       (else count)))
   0
   (smt-script-commands (compiled-query-script-copy compiled))))

;; `symbolic-data` is used to pass the checked compiler boundary, which
;; requires its generic recursive `data_valid` assumption.  The experiment
;; then removes exactly that assertion from the checked command AST.  No shape,
;; collection, depth, width, or byte guard remains at SMT level.  Use Z3's
;; ordinary solver entry point for this recursive datatype query and request
;; the sole symbolic input directly, so satisfiability and witness generation
;; happen in one process and one check-sat call.
(define (arbitrary-data-query-script compiled)
  (let* ((generic-assumptions
          (symbolic-declaration-assumptions declaration))
         (commands
          (smt-script-commands (compiled-query-script-copy compiled)))
         (removed 0)
         (query-commands-replaced 0)
         (output-commands-replaced 0)
         (rewritten
          (fold-right
           (lambda (command result)
             (let ((assertion (smt-command-assertion command)))
               (cond
                ((and assertion
                      (exists (lambda (expected)
                                (equal? assertion expected))
                              generic-assumptions))
                 (set! removed (+ removed 1))
                 result)
                ((eq? (smt-command-tag command) 'check-sat-using)
                 (set! query-commands-replaced
                       (+ query-commands-replaced 1))
                 (cons smt-check-sat result))
                ((eq? (smt-command-tag command) 'get-model)
                 (set! output-commands-replaced
                       (+ output-commands-replaced 1))
                 (cons
                  (smt-get-value
                   (list
                    (smt-sym
                     (symbolic-declaration-name declaration))))
                  result))
                (else (cons command result)))))
           '()
           commands)))
    (unless (= removed (length generic-assumptions))
      (assertion-violation
       'run-uplc-property
       "failed to remove the one generic SMT Data guard"
       removed generic-assumptions))
    (unless (= query-commands-replaced 1)
      (assertion-violation
       'run-uplc-property
       "expected exactly one solver query command"
       query-commands-replaced))
    (unless (= output-commands-replaced 1)
      (assertion-violation
       'run-uplc-property
       "expected exactly one model output command"
       output-commands-replaced))
    (make-smt-command-script rewritten)))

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

(define (solver-status run)
  (and run
       (let ((output (trim-whitespace (z3-run-stdout run))))
         (and
          (> (string-length output) 0)
          (case (string->symbol (first-token output))
            ((sat) 'sat)
            ((unsat) 'unsat)
            ((unknown) 'unknown)
            (else #f))))))

;; Ground semantic sanity only; this is not a fixture-backed symbolic query.
(unless (eq? query-layout 'validator)
  (let* ((fixture (read-cbor-hex-data fixture-path))
         (fixture-term (data-constant fixture))
         (quantity-paths
          (find-asset-quantity-paths
           fixture fixture-programmable-currency fixture-programmable-token))
         (output-path
          (car
           (filter
            (lambda (path)
              (path-under-context-tx-info-field? path 2))
            quantity-paths)))
         ;; The real positive-mint fixture is input=1, mint=1, output=2. Change
         ;; only the selected output amount to 3 to exercise the negative
         ;; branch of the UPLC property scanner.
         (violating-term
          (data->uplc-template
           fixture
           (list
            (cons output-path (constant 'integer 3))))))
    (printf "ground positive-mint fixture context-valid: ~s\n"
            (uplc-eval (wsc-transfer-script-context-valid? fixture-term)))
    (printf "ground positive-mint fixture property-holds: ~s\n"
            (uplc-eval (programmable-token-property-holds? fixture-term)))
    (printf "ground positive-mint fixture production validator: ~s\n"
            (machine-run (app configured-validator fixture-term)))
    (printf "ground output=3 mutation property-violation: ~s\n"
            (uplc-eval
             (programmable-token-property-violation? violating-term)))))

(printf
 (case query-layout
   ((monolithic split)
    "formula: exists x : Data. UPLC-context-valid(x) AND WSC(x) passes AND UPLC-balance-violation(x)\n")
   ((context)
    "formula: exists x : Data. UPLC-context-valid(x)\n")
   ((property)
    "formula: exists x : Data. UPLC-balance-violation(x)\n")
   ((validator)
    "formula: exists x : Data. WSC(x) passes\n")))
(printf "symbolic declarations: 1 (script_context : Data)\n")
(printf "SMT ScriptContext construction/shape assertions: none\n")
(unless (eq? query-layout 'validator)
  (printf "UPLC property: for every output token under every TransferAct directory policy, input + mint >= output\n"))
(printf "compile fuel: ~a\nsolver timeout seconds: ~a\n"
        compile-fuel solver-seconds)
(printf "query layout: ~a\n" query-layout)
(flush-output-port (current-output-port))

(let* ((normalize-start (real-time))
       (normalized-context
        (smt-normalize-flat-term context-valid-source))
       (normalized-property
        (smt-normalize-flat-term property-violation-source))
       (normalized-validator
        (smt-normalize-flat-term validator-source))
       (normalized-monolithic
        (and (eq? query-layout 'monolithic)
             (smt-normalize-flat-term monolithic-query-source)))
       (normalize-ms (- (real-time) normalize-start)))
  (unless (and normalized-context normalized-property normalized-validator
               (or (not (eq? query-layout 'monolithic))
                   normalized-monolithic))
    (error 'run-uplc-property "UPLC normalization failed"))
  (printf "normalization ms: ~a\n" normalize-ms)
  (printf "recognized recursion points (context/property/validator): ~a/~a/~a\n"
          (native-binding-count normalized-context)
          (native-binding-count normalized-property)
          (native-binding-count normalized-validator))
  (printf "distinct r-r redexes (context/property/validator): ~a/~a/~a\n"
          (self-application-redex-count normalized-context)
          (self-application-redex-count normalized-property)
          (self-application-redex-count normalized-validator))
  (printf "r-r redexes left after discovery (context/property/validator): ~a/~a/~a\n"
          (remaining-self-application-redex-count normalized-context)
          (remaining-self-application-redex-count normalized-property)
          (remaining-self-application-redex-count normalized-validator))
  (trace-remaining-self-applications 'validator normalized-validator)
  (when normalized-monolithic
    (printf "recognized recursion points (monolithic wrapper): ~a\n"
            (native-binding-count normalized-monolithic)))
  (printf "compiling one-symbol query...\n")
  (flush-output-port (current-output-port))
  (let* ((compile-start (real-time))
         ;; Independent UPLC assertions keep the three evaluations modular in
         ;; the generated relation.  This is still one SMT query over one Data
         ;; symbol; it merely avoids hiding the validator behind a giant
         ;; symbolic if/then/else outcome tree.
         (compiled
          (case query-layout
            ((monolithic)
             (compile-bool-true
              compile-fuel declarations normalized-monolithic))
            ((split)
             (compile-with-assertions-checked
              expectation-succeeds
              compile-fuel
              declarations
              (list
               (assertion-returns-bool
                compile-fuel #t normalized-context)
               (assertion-returns-bool
                compile-fuel #t normalized-property))
              normalized-validator))
            ((context)
             (compile-bool-true
              compile-fuel declarations normalized-context))
            ((property)
             (compile-bool-true
              compile-fuel declarations normalized-property))
            ((validator)
             (compile-succeeds
              compile-fuel declarations normalized-validator))))
         (compile-ms (- (real-time) compile-start)))
    (printf "compiler ms: ~a\n" compile-ms)
    (unless compiled
      (printf "compile result: rejected/unresolved\n")
      (exit 2))
    (let* ((query-script (arbitrary-data-query-script compiled))
           (query-smtlib (smt-render-script-dag query-script))
           (output-path (getenv "CIP143_UPLC_SMT_OUT")))
      (printf "generated native SMT functions: ~a\n"
              (native-definition-count compiled))
      (printf "SMT-LIB bytes: ~a\n" (string-length query-smtlib))
      (printf "remaining SMT assertions: ~a\n"
              (length (smt-script-assertions query-script)))
      (when output-path
        (call-with-output-file
         output-path
         (lambda (port) (put-string port query-smtlib))
         'replace)
        (printf "exact single-run SMT written: ~a\n" output-path))
      (printf "running one Z3 process...\n")
      (flush-output-port (current-output-port))
      (let* ((solve-start (real-time))
             (run (run-z3-raw query-smtlib))
             (solve-ms (- (real-time) solve-start))
             (status (solver-status run)))
        (printf "solver ms: ~a\n" solve-ms)
        (printf "Z3 exit status: ~a\n"
                (and run (z3-run-exit-status run)))
        (printf "status: ~a\n" status)
        (if (eq? status 'sat)
            (printf "witness:\n~a\n"
                    (trim-whitespace (z3-run-stdout run)))
            (unless status
          (printf "Z3 output: ~a\n"
                  (and run (trim-whitespace (z3-run-stdout run))))))))))
