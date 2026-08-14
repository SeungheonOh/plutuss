;;; Pure existential acceptance benchmark for the production WSC validator.
;;;
;;; Formula:
;;;   exists x : Plutus Data. configuredWscScript(x) succeeds
;;;
;;; `x` is the only symbolic program argument.  It is not assembled outside
;;; UPLC and has no Ledger/WSC shape, size, or fixture constraints.  The
;;; generic `data_valid` domain predicate only keeps byte-sequence elements in
;;; the Plutus ByteString range; the production script must decode every
;;; ScriptContext constructor itself.
(import (chezscheme)
        (plutuss)
        (plutuss smt syntax)
        (prefix (plutuss smt compiler recursion) recursion:)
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
(define declarations (list (symbolic-data "script_context")))

(printf "formula: exists x : Data. configuredWscScript(x) succeeds\n")
(printf "symbolic declarations: 1 (script_context)\n")
(printf "external ScriptContext construction: none\n")
(printf "Ledger/WSC shape constraints: none\n")
(printf "collection/depth/width constraints: none\n")
(flush-output-port (current-output-port))

(let* ((normalize-start (real-time))
       (normalized (smt-normalize-flat-term query))
       (normalize-ms (- (real-time) normalize-start)))
  (unless normalized
    (error 'run-exists-context "UPLC normalization failed"))
  (let* ((plan (recursion:native-recursion-discover normalized))
         (points
          (if plan
              (length (recursion:native-recursion-plan-bindings plan))
              0))
         (compile-start (real-time))
         (compiled (compile-succeeds 250 declarations normalized))
         (compile-ms (- (real-time) compile-start)))
    (printf "normalization ms: ~a\n" normalize-ms)
    (printf "recognized native recursion points: ~a\n" points)
    (printf "compiler ms: ~a\n" compile-ms)
    (unless compiled
      (printf "compile result: rejected/unresolved\n")
      (exit 2))
    (printf "SMT-LIB bytes: ~a\n"
            (string-length (compiled-query-smtlib compiled)))
    (flush-output-port (current-output-port))
    (let* ((solve-start (real-time))
           (result (solve-compiled-query compiled))
           (solve-ms (- (real-time) solve-start))
           (status (and result (z3-result-status result))))
      (printf "solver ms: ~a\n" solve-ms)
      (printf "status: ~a\n" status)
      (when (eq? status 'sat)
        (printf "model:\n~a\n" (z3-result-model-output result))))))
