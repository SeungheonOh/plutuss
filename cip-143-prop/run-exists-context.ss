;;; Pure existential acceptance benchmark for the production WSC validator.
;;;
;;; Formula:
;;;   exists x : Plutus Data. configuredWscScript(x) succeeds
;;;
;;; `x` is the only symbolic program argument.  It is not assembled outside
;;; UPLC and has no Ledger/WSC shape, size, byte-range, or fixture constraints.
;;; The production script must decode every ScriptContext constructor itself.
;;;
;;; Usage: run-exists-context.ss [FUEL] [compile-only]
;;; Set CIP143_SMT_OUT to retain the exact single-run query.
(import (chezscheme)
        (plutuss)
        (plutuss smt syntax)
        (plutuss smt solver)
        (cip143 artifact))

(z3-command "z3 -T:90 -smt2 -in")

(define production-script-path
  "cip-143-prop/wsc-poc/generated/scripts/unapplied/prod/programmableLogicGlobal.json")
(define protocol-params-currency (make-bytevector 28 #x10))

(define (app function argument) (vector 'app function argument))
(define (data-constant datum) (vector 'con (cons 'data datum)))

(define program (cdr (text-envelope-program production-script-path)))
(define configured-script
  (app program
       (data-constant (list 'B protocol-params-currency))))
(define context (smt-parameter 1))
(define query (app configured-script context))
(define declarations (list (symbolic-arbitrary-data "script_context")))
(define arguments (cdr (command-line)))
(define fuel
  (if (pair? arguments)
      (let ((parsed (string->number (car arguments))))
        (unless (and parsed (integer? parsed) (exact? parsed) (>= parsed 0))
          (error 'run-exists-context "fuel must be a nonnegative integer"))
        parsed)
      60))
(define compile-only?
  (and (pair? arguments) (pair? (cdr arguments))
       (string=? (cadr arguments) "compile-only")))

(printf "formula: exists x : Data. configuredWscScript(x) succeeds\n")
(printf "symbolic declarations: 1 (script_context)\n")
(printf "external ScriptContext construction: none\n")
(printf "Ledger/WSC shape constraints: none\n")
(printf "collection/depth/width constraints: none\n")
(printf "fuel: ~a\n" fuel)
(printf "bounded-search meaning: SAT is replayable; UNSAT covers only this fuel\n")
(flush-output-port (current-output-port))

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
         (and (> (string-length output) 0)
              (case (string->symbol (first-token output))
                ((sat) 'sat)
                ((unsat) 'unsat)
                ((unknown) 'unknown)
                (else #f))))))

(let* ((normalize-start (real-time))
       (normalized (smt-normalize-flat-term query))
       (normalize-ms (- (real-time) normalize-start)))
  (unless normalized
    (error 'run-exists-context "UPLC normalization failed"))
  (let* ((compile-start (real-time))
         (compiled (compile-succeeds fuel declarations normalized))
         (compile-ms (- (real-time) compile-start)))
    (printf "normalization ms: ~a\n" normalize-ms)
    (printf "compiler ms: ~a\n" compile-ms)
    (unless compiled
      (printf "compile result: rejected/unresolved\n")
      (exit 2))
    (let* ((query-smtlib (compiled-query-smtlib compiled))
           (output-path (getenv "CIP143_SMT_OUT")))
      (printf "SMT-LIB bytes: ~a\n" (string-length query-smtlib))
      (when output-path
        (call-with-output-file
         output-path
         (lambda (port)
           (put-string port query-smtlib))
         'replace)
        (printf "exact single-run Z3 query written: ~a\n" output-path))
      (flush-output-port (current-output-port))
      (if compile-only?
          (printf "solver: skipped (compile-only)\n")
          (let* ((solve-start (real-time))
                 ;; One process and one check-sat: this query already contains
                 ;; get-model, so a satisfiable run returns its witness without
                 ;; the solver bridge's usual status-then-model rerun.
                 (run (run-z3-raw query-smtlib))
                 (solve-ms (- (real-time) solve-start))
                 (status (solver-status run)))
            (printf "solver ms: ~a\n" solve-ms)
            (printf "Z3 exit status: ~a\n"
                    (and run (z3-run-exit-status run)))
            (printf "status: ~a\n" status)
            (when (eq? status 'sat)
              (printf "model:\n~a\n"
                      (trim-whitespace (z3-run-stdout run)))))))))
