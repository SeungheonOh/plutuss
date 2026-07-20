(import (chezscheme)
        (plutuss dsl)
        (plutuss refine)
        (plutuss smt compiler))

(define/refined (retry-identity (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:total
  x)

(define verifier (make-refinement-verifier))

(define first
  (parameterize ((z3-command "false"))
    (verify-refined retry-identity verifier)))
(unless (eq? (refinement-verification-status first) 'inconclusive)
  (display-refinement-report first)
  (error 'solver-retry-z3 "failed solver must be inconclusive"))

;; Reuse the identical verifier. A transient solver failure must not be cached.
(define second
  (parameterize ((z3-command "z3 -T:30 -smt2 -in"))
    (verify-refined retry-identity verifier)))
(unless (eq? (refinement-verification-status second) 'inconclusive)
  (display-refinement-report second)
  (error 'solver-retry-z3 "transient result poisoned verifier cache"))
(when
 (exists
  (lambda (obligation)
    (memq (refinement-obligation-actual obligation)
          '(unknown solver-failed compiler-rejected)))
  (refinement-verification-obligations second))
 (display-refinement-report second)
 (error 'solver-retry-z3 "second run did not reach only the proof gate"))

(guard (condition (else (display "refinement-solver-retry-z3: passed\n")))
  (verify-refinement-predicate 'not-a-predicate verifier 'extra)
  (error 'solver-retry-z3 "extra verifier arguments were accepted"))
