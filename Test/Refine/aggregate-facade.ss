#!/usr/bin/env chez --script
(import (chezscheme) (plutuss))

(z3-command "z3 -T:30 -smt2 -in")

(define-refinement (same-aggregate? (x integer) (y integer))
  [(builtin equalsInteger) x y])

(define/refined (aggregate-broken (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ((same-aggregate? result x))
  #:total
  [(builtin addInteger) x (con integer 1)])

(define verification (verify-refined aggregate-broken))
(unless (eq? (refinement-verification-status verification) 'counterexample)
  (display-refinement-report verification)
  (error 'aggregate-facade "new refinement API is not usable via (plutuss)"))

(unless
 (equal?
  (uplc-eval
   (refined-apply aggregate-broken (list (uplc (con integer 4)))))
  (vector 'con (cons 'integer 5)))
 (error 'aggregate-facade "refined term does not use the ordinary DSL/CEK path"))

(display "refinement-aggregate-facade: passed\n")
