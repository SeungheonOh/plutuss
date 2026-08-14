;;; CIP-143-specific extension of a checked Plutuss SMT query.
;;;
;;; Plutuss owns only the generic bounded DataList declarations. This module
;;; substitutes the experiment's stricter Ledger/WSC guards and injects their
;;; structural recursive definitions after compilation. Constructor-partition
;;; queries already carry that shape in their checked composed-data expression,
;;; so they need only the solver/output transforms. The resulting script is
;;; deliberately an experiment artifact, not a sealed compiler result.
(library (cip143 ledger-smt-query)
  (export
   make-ledger-smt-query make-ledger-smt-query/unconstrained
   ledger-smt-query?
   ledger-smt-query-script
   ledger-smt-query-smtlib ledger-smt-query-status-smtlib
   ledger-smt-query-solve
   ledger-smt-result? ledger-smt-result-status
   ledger-smt-result-model-output)
  (import (chezscheme)
          (plutuss smt compiler)
          (plutuss smt solver)
          (plutuss smt syntax)
          (cip143 ledger-symbolic-context)
          (cip143 ledger-smt-schema-forms))

  (define-record-type
    (ledger-smt-query make-ledger-smt-query-record ledger-smt-query?)
    (fields
     (immutable script ledger-smt-query-script)
     (immutable smtlib ledger-smt-query-smtlib)
     (immutable status-smtlib ledger-smt-query-status-smtlib)))

  (define-record-type
    (ledger-smt-result make-ledger-smt-result ledger-smt-result?)
    (fields
     (immutable status ledger-smt-result-status)
     (immutable model-output ledger-smt-result-model-output)))

  ;; A full model for a 20-slot constructor-specialized context contains
  ;; hundreds of irrelevant leaf declarations and is far slower for Z3 to
  ;; print than the satisfiability search itself. Keep only values that the
  ;; property runner can use to explain a witness.
  (define witness-external-names
    '("input_qty" "output_qty" "mint_qty"
      "observed_input_qty" "observed_output_qty" "observed_mint_qty"
      "token_name"))

  (define expected-transaction-list-names
    (map smt-sanitize
         '("ledger_tx_inputs_1"
           "ledger_tx_reference_inputs_2"
           "ledger_tx_outputs_3")))

  (define (transaction-list-sort? sort)
    (and (vector? sort)
         (= (vector-length sort) 4)
         (eq? (vector-ref sort 0) 'bounded-data-list)
         (= (vector-ref sort 1) ledger-transaction-data-maximum-depth)
         (= (vector-ref sort 2) ledger-transaction-data-maximum-width)
         (= (vector-ref sort 3) ledger-transaction-list-maximum)))

  (define (transaction-list-declarations declarations)
    (let ((selected
           (filter
            (lambda (declaration)
              (transaction-list-sort?
               (symbolic-declaration-sort declaration)))
            declarations)))
      (unless (or
               (null? selected)
               (and (= (length selected) 3)
                    (equal? (map symbolic-declaration-name selected)
                            expected-transaction-list-names)))
        (assertion-violation
         'ledger-smt-query-script
         "expected zero or all CIP-143 transaction-list declarations"
         (map symbolic-declaration-name selected)))
      selected))

  (define (bounded-data-domain-declaration? declaration)
    (let ((sort (symbolic-declaration-sort declaration)))
      (and (vector? sort)
           (> (vector-length sort) 0)
           (memq (vector-ref sort 0)
                 '(bounded-data bounded-data-list)))))

  (define (bounded-data-domain-assumptions declarations)
    (apply append
           (map symbolic-declaration-assumptions
                (filter bounded-data-domain-declaration? declarations))))

  (define (member-equal? value values)
    (exists (lambda (candidate) (equal? value candidate)) values))

  ;; Bytes are represented by Plutuss as (Seq Int). The checked compiler
  ;; normally constrains every element to 0..255. Applying that recursive guard
  ;; to every byte string beneath three symbolic Ledger lists causes explosive
  ;; sequence/recursive-function interaction in Z3. This experiment deliberately
  ;; drops the guard after checked compilation. It is an over-approximation:
  ;; every real ByteString remains in the domain, so UNSAT is still sound while
  ;; a SAT model containing out-of-range elements must be rejected or replayed.
  (define unchecked-bounded-bytes-form
    '(define-fun bytes_valid_bounded
       ((bs Bytes) (remaining Int)) Bool true))

  (define (bounded-bytes-wrapper? command)
    (and (eq? (smt-command-tag command) 'form)
         (let ((form (vector-ref command 1)))
           (and (pair? form)
                (eq? (car form) 'define-fun)
                (pair? (cdr form))
                (eq? (cadr form) 'bytes_valid_bounded)))))

  (define (disable-bounded-byte-guards commands)
    (let ((replacements 0))
      (let ((result
             (map
              (lambda (command)
                (if (bounded-bytes-wrapper? command)
                    (begin
                      (set! replacements (+ replacements 1))
                      (smt-form unchecked-bounded-bytes-form))
                    command))
              commands)))
        (unless (= replacements 1)
          (assertion-violation
           'make-ledger-smt-query
           "expected exactly one bounded byte validator" replacements))
        result)))

  ;; The compiler's general-purpose parallel tactic is substantially slower on
  ;; this recursive datatype/sequence query. This post-compiled experiment is
  ;; outside the sealed compiler boundary, so use Z3's ordinary solver entry
  ;; point and let command-line parameters control any diagnostic portfolio.
  (define (use-plain-check-sat commands)
    (let ((replacements 0))
      (let ((result
             (map
              (lambda (command)
                (if (eq? (smt-command-tag command) 'check-sat-using)
                    (begin
                      (set! replacements (+ replacements 1))
                      smt-check-sat)
                    command))
              commands)))
        (unless (= replacements 1)
          (assertion-violation
           'make-ledger-smt-query
           "expected exactly one solver query command" replacements))
        result)))

  (define (schema-assertions transaction-lists)
    (let ((inputs (symbolic-declaration-name (car transaction-lists)))
          (reference-inputs
           (symbolic-declaration-name (cadr transaction-lists)))
          (outputs (symbolic-declaration-name (caddr transaction-lists)))
          (fuel (smt-int ledger-transaction-list-maximum)))
      (list
       (smt-assert
        (smt-app "ledger_v3_tx_in_info_list_valid"
                 (list (smt-sym inputs) (smt-bool #f) fuel)))
       (smt-assert
        (smt-app "ledger_v3_tx_in_info_list_valid"
                 (list (smt-sym reference-inputs) (smt-bool #t) fuel)))
       (smt-assert
        (smt-app "ledger_v3_tx_out_list_valid"
                 (list (smt-sym outputs) fuel))))))

  (define (insert-before-first commands predicate inserted)
    (let loop ((remaining commands) (result '()))
      (cond
       ((null? remaining)
        (assertion-violation
         'ledger-smt-query-script "insertion point not found" commands))
       ((predicate (car remaining))
        (append (reverse result) inserted remaining))
       (else (loop (cdr remaining) (cons (car remaining) result))))))

  (define (extend-script compiled declarations unchecked-bytes? schema-mode)
    (unless (compiled-smt-query? compiled)
      (assertion-violation
       'make-ledger-smt-query "expected a compiled SMT query" compiled))
    (let* ((transaction-lists
            (transaction-list-declarations declarations))
           (generic-guards
            (case schema-mode
              ((ledger-wsc)
               (apply append
                      (map symbolic-declaration-assumptions transaction-lists)))
              ((unconstrained-data)
               (bounded-data-domain-assumptions declarations))
              (else
               (assertion-violation
                'make-ledger-smt-query "unknown schema mode" schema-mode))))
           (commands (smt-script-commands
                      (compiled-query-script-copy compiled)))
           (without-generic-guards
            (filter
             (lambda (command)
               (let ((assertion (smt-command-assertion command)))
                 (not (and assertion
                           (member-equal? assertion generic-guards)))))
             commands))
           (without-byte-guards
            (if unchecked-bytes?
                (disable-bounded-byte-guards without-generic-guards)
                without-generic-guards))
           (with-plain-check-sat
            (use-plain-check-sat without-byte-guards)))
      (unless (= (- (length commands) (length without-generic-guards))
                 (length generic-guards))
        (assertion-violation
         'make-ledger-smt-query
         "did not remove every selected Data-domain guard"))
      (if (or (null? transaction-lists)
              (eq? schema-mode 'unconstrained-data))
          ;; Constructor-specialized symbolic contexts carry their Ledger/WSC
          ;; shape in the checked composed-data expression itself. They need no
          ;; post-compile recursive schema predicates.
          (make-smt-command-script with-plain-check-sat)
          (let* ((with-schema-definitions
                  (insert-before-first
                   with-plain-check-sat
                   (lambda (command)
                     (eq? (smt-command-tag command) 'declare-const))
                   (map smt-form (fresh-ledger-wsc-schema-forms))))
                 (with-schema-assertions
                  (insert-before-first
                   with-schema-definitions
                   (lambda (command)
                     (eq? (smt-command-tag command) 'assert))
                   (schema-assertions transaction-lists))))
            (make-smt-command-script with-schema-assertions)))))

  (define (final-query-output-command? command)
    (memq (smt-command-tag command) '(get-model get-value)))

  (define (status-only-script script)
    (let ((reversed (reverse (smt-script-commands script))))
      (unless (and (pair? reversed)
                   (final-query-output-command? (car reversed)))
        (assertion-violation
         'ledger-smt-query-status-smtlib
         "expected a model/value request as the final command"))
      (make-smt-command-script (reverse (cdr reversed)))))

  (define (witness-value-expressions declarations)
    (fold-right
     (lambda (external-name result)
       (let* ((name (smt-sanitize external-name))
              (found
               (find
                (lambda (declaration)
                  (string=? (symbolic-declaration-name declaration) name))
                declarations)))
         (if found
             (cons (smt-sym name) result)
             result)))
     '()
     witness-external-names))

  (define (selective-witness-script script declarations)
    (let ((reversed (reverse (smt-script-commands script)))
          (expressions (witness-value-expressions declarations)))
      (unless (and (pair? reversed)
                   (equal? (car reversed) smt-get-model)
                   (pair? expressions))
        (assertion-violation
         'make-ledger-smt-query
         "expected a final full-model request and witness declarations"))
      (make-smt-command-script
       (reverse (cons (smt-get-value expressions) (cdr reversed))))))

  (define make-ledger-smt-query
    (case-lambda
      ((compiled declarations)
       (make-ledger-smt-query compiled declarations #t))
      ((compiled declarations unchecked-bytes?)
       (unless (boolean? unchecked-bytes?)
         (assertion-violation
          'make-ledger-smt-query
          "unchecked-bytes flag must be Boolean" unchecked-bytes?))
       (let* ((full-script
               (extend-script compiled declarations unchecked-bytes?
                              'ledger-wsc))
              (status-script (status-only-script full-script))
              (witness-script
               (selective-witness-script full-script declarations)))
         (make-ledger-smt-query-record
          witness-script
          (smt-render-script-dag witness-script)
          (smt-render-script-dag status-script))))))

  ;; Diagnostic form used to expose where formula growth occurs. It keeps the
  ;; checked compiler output but removes every bounded Data/DataList guard,
  ;; skips Ledger/WSC schema assertions, and over-approximates byte contents.
  ;; The outer composed ScriptContext expression and scalar leaf constraints
  ;; remain intact.
  (define (make-ledger-smt-query/unconstrained compiled declarations)
    (let* ((full-script
            (extend-script compiled declarations #t 'unconstrained-data))
           (status-script (status-only-script full-script))
           (witness-script
            (selective-witness-script full-script declarations)))
      (make-ledger-smt-query-record
       witness-script
       (smt-render-script-dag witness-script)
       (smt-render-script-dag status-script))))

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

  (define (string-contains? text needle)
    (let ((limit (- (string-length text) (string-length needle))))
      (let loop ((index 0))
        (cond
         ((> index limit) #f)
         ((string=? needle
                    (substring text index (+ index (string-length needle))))
          #t)
         (else (loop (+ index 1)))))))

  (define (successful-run? run)
    (and run
         (= (z3-run-exit-status run) 0)
         (string=? (trim-whitespace (z3-run-stderr run)) "")))

  (define (run-status smtlib)
    (let ((run (run-z3-raw smtlib)))
      (and (successful-run? run)
           (let ((output (trim-whitespace (z3-run-stdout run))))
             (cond
              ((string=? output "sat") 'sat)
              ((string=? output "unsat") 'unsat)
              ((string=? output "unknown") 'unknown)
              (else #f))))))

  (define (run-model smtlib)
    (let ((run (run-z3-raw smtlib)))
      (and
       (successful-run? run)
       (let ((output (trim-whitespace (z3-run-stdout run))))
         (and (>= (string-length output) 3)
              (string=? (substring output 0 3) "sat")
              (or (= (string-length output) 3)
                  (char-whitespace? (string-ref output 3)))
              (not (string-contains? output "(error"))
              (trim-whitespace
               (substring output 3 (string-length output))))))))

  (define (ledger-smt-query-solve query)
    (unless (ledger-smt-query? query)
      (assertion-violation
       'ledger-smt-query-solve "expected a CIP-143 SMT query" query))
    (let ((status (run-status (ledger-smt-query-status-smtlib query))))
      (case status
        ((unsat unknown) (make-ledger-smt-result status #f))
        ((sat)
         (let ((model (run-model (ledger-smt-query-smtlib query))))
           (and model (make-ledger-smt-result 'sat model))))
        (else #f))))
)
