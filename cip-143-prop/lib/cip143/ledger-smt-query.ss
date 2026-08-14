;;; CIP-143-specific extension of a checked Plutuss SMT query.
;;;
;;; Plutuss owns only the generic bounded DataList declarations. This module
;;; substitutes the experiment's stricter Ledger/WSC guards and injects their
;;; structural recursive definitions after compilation. The resulting script
;;; is deliberately an experiment artifact, not a sealed compiler result.
(library (cip143 ledger-smt-query)
  (export
   make-ledger-smt-query ledger-smt-query?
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
      (unless (and (= (length selected) 3)
                   (equal? (map symbolic-declaration-name selected)
                           expected-transaction-list-names))
        (assertion-violation
         'ledger-smt-query-script
         "expected the CIP-143 input/reference-input/output declarations"
         (map symbolic-declaration-name selected)))
      selected))

  (define (member-equal? value values)
    (exists (lambda (candidate) (equal? value candidate)) values))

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

  (define (extend-script compiled declarations)
    (unless (compiled-smt-query? compiled)
      (assertion-violation
       'make-ledger-smt-query "expected a compiled SMT query" compiled))
    (let* ((transaction-lists
            (transaction-list-declarations declarations))
           (generic-guards
            (apply append
                   (map symbolic-declaration-assumptions transaction-lists)))
           (commands (smt-script-commands
                      (compiled-query-script-copy compiled)))
           (without-generic-guards
            (filter
             (lambda (command)
               (let ((assertion (smt-command-assertion command)))
                 (not (and assertion
                           (member-equal? assertion generic-guards)))))
             commands)))
      (unless (= (- (length commands) (length without-generic-guards)) 3)
        (assertion-violation
         'make-ledger-smt-query
         "expected to replace exactly three generic DataList guards"))
      (let* ((with-schema-definitions
              (insert-before-first
               without-generic-guards
               (lambda (command)
                 (eq? (smt-command-tag command) 'declare-const))
               (map smt-form (fresh-ledger-wsc-schema-forms))))
             (with-schema-assertions
              (insert-before-first
               with-schema-definitions
               (lambda (command)
                 (eq? (smt-command-tag command) 'assert))
               (schema-assertions transaction-lists))))
        (make-smt-command-script with-schema-assertions))))

  (define (status-only-script script)
    (let ((reversed (reverse (smt-script-commands script))))
      (unless (and (pair? reversed)
                   (equal? (car reversed) smt-get-model))
        (assertion-violation
         'ledger-smt-query-status-smtlib
         "expected get-model to be the final command"))
      (make-smt-command-script (reverse (cdr reversed)))))

  (define (make-ledger-smt-query compiled declarations)
    (let* ((script (extend-script compiled declarations))
           (status-script (status-only-script script)))
      (make-ledger-smt-query-record
       script
       (smt-render-script-dag script)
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
