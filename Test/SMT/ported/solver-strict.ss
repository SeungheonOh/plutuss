(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt solver)
        (plutuss smt syntax))

(include "Test/SMT/ported/test-support.ss")

;;; Executable process-boundary regressions corresponding to
;;; SolverBoundary.lean and the strict Z3 runner used by the Scheme port.
(define sat-query (compile-bool-true 20 '() (uplc-bool #t)))
(define unsat-query (compile-bool-true 20 '() (uplc-bool #f)))

(expect-compiled-status 'real-z3-sat 'sat sat-query)
(expect-compiled-status 'real-z3-unsat 'unsat unsat-query)

(define (status-with-command command compiled)
  (parameterize ((z3-command command))
    (let ((result (solve-compiled-query compiled)))
      (and result (z3-result-status result)))))

;;; The command must drain stdin or the parent can observe a broken pipe while
;;; writing the checked script.  These stand-ins intentionally emit hostile
;;; solver transcripts after consuming the complete input.
(check-false
 'nonzero-exit-rejected
 (status-with-command
  "sh -c 'cat >/dev/null; exit 7'" sat-query))
(check-false
 'diagnostic-before-status-rejected
 (status-with-command
  "sh -c 'cat >/dev/null; printf \"error\\nsat\\n\"'" sat-query))
(check-false
 'solver-stderr-before-status-rejected
 (status-with-command
  "sh -c 'cat >/dev/null; printf \"error\\n\" >&2; printf \"sat\\n\"'"
  sat-query))
(check-false
 'multiple-status-lines-rejected
 (status-with-command
  "sh -c 'cat >/dev/null; printf \"sat\\nunsat\\n\"'" sat-query))
(check-equal
 'unknown-is-preserved
 (status-with-command
  "sh -c 'cat >/dev/null; printf \"unknown\\n\"'" sat-query)
 'unknown)
(check-equal
 'unsat-needs-no-model
 (status-with-command
  "sh -c 'cat >/dev/null; printf \"unsat\\n\"'" sat-query)
 'unsat)

;;; Chez owns process-port reaping.  A direct foreign `waitpid` used to lose
;;; an occasional child after a long solve sequence (ECHILD), even though its
;;; complete SAT transcript had already been read.  Exercise enough short
;;; children to keep the shell-reported exit-status protocol regression-proof.
(check-true
 'sequential-child-status-stress
 (parameterize
     ((z3-command "sh -c 'cat >/dev/null; printf \"sat\\n\"'"))
   (let loop ((remaining 256))
     (or (= remaining 0)
         (let ((run (run-z3-raw "ignored\n")))
           (and run
                (= (z3-run-exit-status run) 0)
                (string=? (z3-run-stderr run) "")
                (string=? (trim-whitespace (z3-run-stdout run)) "sat")
                (loop (- remaining 1))))))))

;;; A forged `sat` status without exactly one balanced model form fails the
;;; second run.  The real status-only first run and model-bearing second run
;;; are selected by whether the checked input contains `(get-model)`.
(define (conditional-model-command model-output)
  (string-append
   "sh -c 'input=$(cat); "
   "if printf %s \"$input\" | grep -q \"(get-model)\"; "
   "then printf \"sat\\n" model-output "\\n\"; "
   "else printf \"sat\\n\"; fi'"))

(check-false
 'sat-without-model-rejected
 (status-with-command (conditional-model-command "") sat-query))
(check-false
 'two-model-forms-rejected
 (status-with-command (conditional-model-command "()\\n()") sat-query))
(check-false
 'solver-error-model-rejected
 (status-with-command
  (conditional-model-command "(error \\\"forged\\\")") sat-query))
(check-equal
 'one-balanced-model-accepted
 (status-with-command (conditional-model-command "()") sat-query)
 'sat)
(check-equal
 'quoted-parentheses-in-model-accepted
 (status-with-command
  (conditional-model-command
   "(model ; comment with )\\n  (define-fun |x)y| () Int 1))")
  sat-query)
 'sat)

;;; Only sealed checked artifacts cross this API.
(check-false 'raw-script-not-a-compiled-query
             (solve-compiled-query
              (make-smt-command-script
               (list (smt-assert smt-true) smt-check-sat))))

(finish-tests "solver-strict")
