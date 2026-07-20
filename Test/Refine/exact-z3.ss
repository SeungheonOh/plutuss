#!/usr/bin/env chez --script
(import (chezscheme)
        (plutuss dsl)
        (plutuss refine)
        (plutuss smt compiler))

(z3-command "z3 -T:30 -smt2 -in")

(define-refinement (positive? (x integer))
  [(builtin lessThanInteger) (con integer 0) x])

(define-refinement (same? (x integer) (y integer))
  [(builtin equalsInteger) x y])

(define/refined (positive-identity (x integer))
  #:requires ((positive? x))
  #:returns (result integer)
  #:ensures ((same? result x))
  #:total
  x)

(define/refined (broken-positive-identity (x integer))
  #:requires ((positive? x))
  #:returns (result integer)
  #:ensures ((same? result x))
  #:total
  [(builtin addInteger) x (con integer 1)])

(define verifier (make-refinement-verifier))
(define good (verify-refined positive-identity verifier))
(define bad (verify-refined broken-positive-identity verifier))

(define (opaque-record? value)
  (guard (condition (else #t))
    (record-rtd value)
    #f))

(unless (and (opaque-record? good)
             (opaque-record? (car (refinement-verification-obligations good))))
  (error 'exact-z3 "verification diagnostics expose private record layout"))

(unless (eq? (refinement-verification-status good) 'inconclusive)
  (display-refinement-report good)
  (error 'exact-z3 "missing coverage theorem must gate universal success"))

(define good-obligations (refinement-verification-obligations good))
(define proof-gates
  (filter
   (lambda (obligation)
     (eq? (refinement-obligation-kind obligation) 'soundness-gate))
   good-obligations))

(define (obligation-named name obligations)
  (find (lambda (obligation)
          (string=? (refinement-obligation-name obligation) name))
        obligations))

(define coverage-gate
  (obligation-named
   "production-symbolic-outcomes-are-universally-covered" proof-gates))
(define representability-gate
  (obligation-named
   "every-public-kind-CEK-input-has-an-admissible-SMT-representation"
   proof-gates))

(unless
 (and
  (= (length proof-gates) 2)
  (equal?
   (list-sort string<? (map refinement-obligation-name proof-gates))
   (list-sort
    string<?
    '("every-public-kind-CEK-input-has-an-admissible-SMT-representation"
      "production-symbolic-outcomes-are-universally-covered")))
  coverage-gate
  (eq? (refinement-obligation-expected coverage-gate) 'unsat)
  (eq? (refinement-obligation-actual coverage-gate) 'proof-unavailable)
  representability-gate
  (refinement-obligation-ok? representability-gate)
  (eq? (refinement-obligation-actual representability-gate) 'unsat)
  (for-all
   (lambda (obligation)
     (or (eq? obligation coverage-gate)
         (refinement-obligation-ok? obligation)))
   good-obligations))
 (display-refinement-report good)
 (error 'exact-z3
        "the sound contract failed outside the remaining coverage gate"))

(unless (eq? (refinement-verification-status bad) 'counterexample)
  (display-refinement-report bad)
  (error 'exact-z3 "expected broken identity counterexample"))

;; Diagnostic collections and strings are observations, not mutation authority.
(let* ((first-copy (refinement-verification-obligations good))
       (original-count (length first-copy)))
  (set-car! first-copy (car (refinement-verification-obligations bad)))
  (unless (= (length (refinement-verification-obligations good))
             original-count)
    (error 'exact-z3 "obligation list accessor aliases sealed diagnostics")))

(let* ((sat-obligation
        (find (lambda (obligation)
                (eq? (refinement-obligation-actual obligation) 'sat))
              (refinement-verification-obligations bad)))
       (model-copy (and sat-obligation
                        (refinement-obligation-model sat-obligation))))
  (unless (and model-copy (> (string-length model-copy) 0))
    (error 'exact-z3 "counterexample did not retain copied model diagnostics"))
  (let ((first (string-ref model-copy 0)))
    (string-set! model-copy 0 (if (char=? first #\x) #\y #\x))
    (when (char=? (string-ref (refinement-obligation-model sat-obligation) 0)
                  (string-ref model-copy 0))
      (error 'exact-z3 "model accessor aliases sealed diagnostic text"))))

(printf "refinement exact Z3 checks passed (~a gated-good obligations, ~a bad obligations)\n"
        (length (refinement-verification-obligations good))
        (length (refinement-verification-obligations bad)))
