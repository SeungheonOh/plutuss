(import (chezscheme)
        (plutuss dsl)
        (plutuss refine core)
        (plutuss refine backend)
        (plutuss refine diagnostics)
        (plutuss smt compiler))

(z3-command "z3 -T:30 -smt2 -in")

(define input (make-refinement-binding 'x 'integer))
(define result (make-refinement-binding 'r 'integer))

(define predicate-true
  (make-refinement-predicate
   'error-domain (list input)
   (uplc (lam x (con bool #t)))))
(define predicate-false
  (make-refinement-predicate
   'error-domain (list input)
   (uplc (lam x (con bool #f)))))

(define (definition-with predicate)
  (let* ((clause
          (make-refinement-clause predicate (list (uplc x))))
         (contract
          (make-refinement-contract
           (list input) '() result '()
           (make-refinement-effect-errors-when clause))))
    ;; Keep the source identity, body, kinds, and fuel identical.  Only the
    ;; exact error-domain predicate differs.
    (make-refined-definition 'same-definition contract (uplc (error)))))

(define accepts-error (definition-with predicate-true))
(define rejects-error (definition-with predicate-false))

(when (string=? (refined-definition-fingerprint accepts-error)
                (refined-definition-fingerprint rejects-error))
  (error 'cache-z3 "error-domain clause is absent from the fingerprint"))

(define shared (make-refinement-verifier))
(define first (verify-refined accepts-error shared))
(define second (verify-refined rejects-error shared))

(unless (eq? (refinement-verification-status first) 'inconclusive)
  (display-refinement-report first)
  (error 'cache-z3 "true error domain should reach only the coverage gate"))
(unless (eq? (refinement-verification-status second) 'counterexample)
  (display-refinement-report second)
  (error 'cache-z3 "cache reused a different contract's result"))

(display "refinement-cache-z3: passed\n")
