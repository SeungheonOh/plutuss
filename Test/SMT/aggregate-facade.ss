(import (chezscheme) (plutuss))

(smt-z3-command "taskset -c 0-7 z3 -T:30 -smt2 -in")

(define compiled
  (smt-compile-int-equal
   40 '()
   (uplc ((builtin addInteger)
          (con integer 20) (con integer 22)))
   42))

(unless (compiled-smt-query? compiled)
  (error 'aggregate-facade "aggregate did not expose checked SMT compiler"))

(let ((result (solve-compiled-query compiled)))
  (unless (and result (eq? (z3-result-status result) 'sat))
    (error 'aggregate-facade "aggregate solver did not return SAT" result)))

;; `smt-parameter` denotes the declaration environment, not the nearest UPLC
;; lambda.  Normalization must shift it through the local binder.
(define parameter-under-lambda
  (vector 'lam "local" (smt-parameter 1)))
(define normalized (smt-normalize-term parameter-under-lambda))
(unless (equal? normalized (vector 'lam "local" (vector 'var 2)))
  (error 'aggregate-facade "symbolic parameter was captured" normalized))

;; Numeric variable nodes are already de Bruijn.  Index zero is an
;; evaluable CEK error term and must not be mistaken for malformed named DSL.
(unless (equal? (smt-normalize-term (vector 'var 0)) (vector 'var 0))
  (error 'aggregate-facade "de Bruijn index zero was not preserved"))

(display "aggregate SMT compiler facade checks passed\n")
