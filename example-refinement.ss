;;; Exact UPLC refinement verification through the checked SMT compiler.
;;;
;;; Run from the repository root:
;;;   chez --script example-refinement.ss
;;;
;;; The sound identity currently reports `inconclusive`, with explicit
;;; production-coverage and CEK-input-representability proof gates.  The broken
;;; identity still reports its genuine SAT/CEK counterexample.

(import (chezscheme))
(library-directories (cons "src" (library-directories)))
(import (plutuss dsl)
        (plutuss refine)
        (plutuss smt compiler))

(z3-command "z3 -T:30 -smt2 -in")

(define-refinement (non-negative? (x integer))
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanInteger) x (con integer 0)]]
     (delay (con bool #f))]
    (delay (con bool #t))]))

(define-refinement (same-integer? (x integer) (y integer))
  [(builtin equalsInteger) x y])

(define/refined (identity (x integer))
  #:requires ((non-negative? x))
  #:returns (result integer)
  #:ensures ((same-integer? result x))
  #:total
  x)

(define/refined (broken-identity (x integer))
  #:requires ((non-negative? x))
  #:returns (result integer)
  #:ensures ((same-integer? result x))
  #:total
  [(builtin addInteger) x (con integer 1)])

(define/refined (identity-through-call (x integer))
  #:requires ((non-negative? x))
  #:returns (result integer)
  #:ensures ((same-integer? result x))
  #:total
  (refined-call identity x))

(define verifier (make-refinement-verifier))

(for-each
 (lambda (definition)
   (display-refinement-report (verify-refined definition verifier)))
 (list identity broken-identity identity-through-call))

;; The descriptor exposes ordinary UPLC and runs through the same DSL/CEK path
;; as a program that has no refinement declaration.
(let ((value
       (uplc-eval
        (refined-apply identity (list (uplc (con integer 12)))))))
  (unless (equal? value (vector 'con (cons 'integer 12)))
    (error 'example-refinement "unexpected CEK result" value)))
