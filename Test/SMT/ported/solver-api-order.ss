(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        ;; Deliberately import the low-level library first.  Its checked-only
        ;; solve operation must not shadow the facade's normalizing API.
        (plutuss smt solver)
        (plutuss smt compiler))

(include "Test/SMT/ported/test-support.ss")

(define named-query
  (uplc-query-of-term
   (vector 'app
           (vector 'lam "x" (vector 'var "x"))
           (vector 'con (cons 'bool #t)))
   (expectation-bool #t)))

(define facade-result (solve-uplc-query 50 '() named-query))
(check-equal 'facade-normalizes-named-query
             (and facade-result (z3-result-status facade-result)) 'sat)

;; The checked entry point states its narrower contract in its name and fails
;; closed until the caller explicitly supplies normalized de Bruijn input.
(check-false 'checked-solver-rejects-named-query
             (solve-uplc-query-checked 50 '() named-query))
(define checked-result
  (solve-uplc-query-checked 50 '() (smt-normalize-query named-query)))
(check-equal 'checked-solver-accepts-normalized-query
             (and checked-result (z3-result-status checked-result)) 'sat)

(finish-tests "solver-api-order")
