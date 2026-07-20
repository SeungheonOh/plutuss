#!/usr/bin/env chez --script
(import (chezscheme)
        (plutuss dsl)
        (plutuss refine)
        (plutuss smt compiler))

(z3-command "z3 -T:30 -smt2 -in")

;; Exercise every public refinement kind through the actual declaration,
;; positive input-kind guard, result-kind complement, and solver pipeline.
;; Each identity is universally sound, so production outcome coverage must be
;; the only unavailable obligation.
(define/refined (integer-id (x integer))
  #:requires () #:returns (r integer) #:ensures () #:total x)
(define/refined (bool-id (x bool))
  #:requires () #:returns (r bool) #:ensures () #:total x)
(define/refined (bytestring-id (x bytestring))
  #:requires () #:returns (r bytestring) #:ensures () #:total x)
(define/refined (string-id (x string))
  #:requires () #:returns (r string) #:ensures () #:total x)
(define/refined (unit-id (x unit))
  #:requires () #:returns (r unit) #:ensures () #:total x)
(define/refined (data-id (x data))
  #:requires () #:returns (r data) #:ensures () #:total x)
(define/refined (list-id (x list))
  #:requires () #:returns (r list) #:ensures () #:total x)
(define/refined (data-list-id (x data-list))
  #:requires () #:returns (r data-list) #:ensures () #:total x)
(define/refined (pair-data-list-id (x pair-data-list))
  #:requires () #:returns (r pair-data-list) #:ensures () #:total x)
(define/refined (pair-id (x pair))
  #:requires () #:returns (r pair) #:ensures () #:total x)
(define/refined (pair-data-id (x pair-data))
  #:requires () #:returns (r pair-data) #:ensures () #:total x)
(define/refined (array-id (x array))
  #:requires () #:returns (r array) #:ensures () #:total x)
(define/refined (constructor-id (x constructor))
  #:requires () #:returns (r constructor) #:ensures () #:total x)
(define/refined (any-id (x any))
  #:requires () #:returns (r any) #:ensures () #:total x)

(define checks 0)
(define failures 0)

(define coverage-name
  "production-symbolic-outcomes-are-universally-covered")
(define representation-name
  "every-public-kind-CEK-input-has-an-admissible-SMT-representation")

(define (named-obligations name obligations)
  (filter (lambda (obligation)
            (string=? (refinement-obligation-name obligation) name))
          obligations))

(define verifier (make-refinement-verifier))

(define (check-kind name definition)
  (set! checks (+ checks 1))
  (let* ((verification (verify-refined definition verifier))
         (obligations (refinement-verification-obligations verification))
         (coverage (named-obligations coverage-name obligations))
         (representation (named-obligations representation-name obligations)))
    (unless
     (and (eq? (refinement-verification-status verification) 'inconclusive)
          (= (length coverage) 1)
          (eq? (refinement-obligation-kind (car coverage)) 'soundness-gate)
          (eq? (refinement-obligation-expected (car coverage)) 'unsat)
          (eq? (refinement-obligation-actual (car coverage))
               'proof-unavailable)
          (= (length representation) 1)
          (refinement-obligation-ok? (car representation))
          (for-all
           (lambda (obligation)
             (or (eq? obligation (car coverage))
                 (refinement-obligation-ok? obligation)))
           obligations))
     (set! failures (+ failures 1))
     (printf "FAIL ~a identity did not discharge through the exact kind path\n"
             name)
     (display-refinement-report verification))))

(for-each
 (lambda (entry) (check-kind (car entry) (cdr entry)))
 (list (cons 'integer integer-id)
       (cons 'bool bool-id)
       (cons 'bytestring bytestring-id)
       (cons 'string string-id)
       (cons 'unit unit-id)
       (cons 'data data-id)
       (cons 'list list-id)
       (cons 'data-list data-list-id)
       (cons 'pair-data-list pair-data-list-id)
       (cons 'pair pair-id)
       (cons 'pair-data pair-data-id)
       (cons 'array array-id)
       (cons 'constructor constructor-id)
       (cons 'any any-id)))

(printf "refinement-all-kinds-z3: ~a checks, ~a failures\n" checks failures)
(when (> failures 0) (exit 1))
