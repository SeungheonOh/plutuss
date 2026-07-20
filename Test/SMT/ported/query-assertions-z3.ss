(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt solver)
        (plutuss smt syntax)
        (plutuss smt compiler declarations)
        (plutuss smt compiler query)
        (plutuss smt compiler validation))

(include "Test/SMT/ported/test-support.ss")

;;; Ported from UplcAssertions.lean and UplcAssertionsZ3.lean.  These checks
;;; exercise the general observable-result API, source-rooted query plans, and
;;; ordinary UPLC predicates used as independently fueled assertions.

(define true-assertion
  (assertion-returns-bool 20 #t (uplc-bool #t)))
(define false-assertion
  (assertion-returns-bool 20 #t (uplc-bool #f)))
(define nonboolean-assertion
  (assertion-returns-bool 20 #t (uplc-int 1)))
(define error-as-bool-assertion
  (assertion-returns-bool 20 #t (uplc (error))))
(define expected-error-assertion
  (assertion-errors 20 (uplc (error))))
(define timeout-assertion
  (assertion-returns-bool 0 #t (uplc-bool #t)))
(define succeeds-int-assertion
  (assertion-succeeds 20 (uplc-int 7)))
(define returns-false-assertion
  (assertion-returns-bool 20 #f (uplc-bool #f)))
(define returns-seven-assertion
  (assertion-returns-int 20 7 (uplc-int 7)))

(check-equal 'true-assertion-condition
             (uplc-assertion-condition '() true-assertion) smt-true)
(check-equal 'false-assertion-condition
             (uplc-assertion-condition '() false-assertion) smt-false)
(check-equal 'nonboolean-assertion-condition
             (uplc-assertion-condition '() nonboolean-assertion) smt-false)
(check-equal 'error-bool-assertion-condition
             (uplc-assertion-condition '() error-as-bool-assertion) smt-false)
(check-equal 'error-expectation-condition
             (uplc-assertion-condition '() expected-error-assertion) smt-true)
(check-equal 'timeout-is-not-success
             (uplc-assertion-condition '() timeout-assertion) smt-false)
(check-equal 'succeeds-accepts-nonboolean
             (uplc-assertion-condition '() succeeds-int-assertion) smt-true)
(check-equal 'bool-false-is-observable
             (uplc-assertion-condition '() returns-false-assertion) smt-true)
(check-equal 'integer-is-observable
             (uplc-assertion-condition '() returns-seven-assertion)
             (smt-eq (smt-int 7) (smt-int 7)))

;;; Assertions are conjoined with, but cannot replace, the target query.
(expect-compiled-status
 'true-assertion-allows-target 'sat
 (compile-with-assertions-checked
  (expectation-bool #t) 40 '() (list true-assertion) (uplc-bool #t)))
(expect-compiled-status
 'false-assertion-blocks-target 'unsat
 (compile-with-assertions-checked
  (expectation-bool #t) 40 '() (list false-assertion) (uplc-bool #t)))
(expect-compiled-status
 'error-expectation-can-hold 'sat
 (compile-assertions-satisfiable-checked
  '() (list expected-error-assertion)))
(expect-compiled-status
 'default-bool-rejects-error 'unsat
 (compile-assertions-satisfiable-checked
  '() (list error-as-bool-assertion)))
(expect-compiled-status
 'timeout-does-not-count-as-error 'unsat
 (compile-assertions-satisfiable-checked
  '() (list (assertion-errors 0 (uplc (error))))))

(define assertion-bundle
  (compile-assertion-queries-checked
   (expectation-int 7) 40 '()
   (list true-assertion succeeds-int-assertion)
   (uplc-int 7)))
(check-true 'assertion-bundle-created
            (compiled-assertion-queries? assertion-bundle))
(expect-compiled-status
 'assertions-alone-satisfiable 'sat
 (compiled-assertion-satisfiability assertion-bundle))
(expect-compiled-status
 'assertions-and-target-satisfiable 'sat
 (compiled-assertion-target assertion-bundle))

(define blocked-bundle
  (compile-assertion-queries-checked
   (expectation-int 7) 40 '() (list false-assertion) (uplc-int 7)))
(expect-compiled-status
 'blocked-assertions-alone 'unsat
 (compiled-assertion-satisfiability blocked-bundle))
(expect-compiled-status
 'blocked-target 'unsat
 (compiled-assertion-target blocked-bundle))

;;; General target observations distinguish success, value, and runtime error.
(expect-compiled-status 'integer-succeeds 'sat
                        (compile-succeeds 20 '() (uplc-int 7)))
(expect-compiled-status 'integer-seven 'sat
                        (compile-int-equal 20 '() (uplc-int 7) 7))
(expect-compiled-status 'integer-not-eight 'unsat
                        (compile-int-equal 20 '() (uplc-int 7) 8))
(expect-compiled-status 'integer-not-bool 'unsat
                        (compile-bool-true 20 '() (uplc-int 7)))
(expect-compiled-status 'integer-not-error 'unsat
                        (compile-error 20 '() (uplc-int 7)))
(expect-compiled-status 'error-observed 'sat
                        (compile-error 20 '() (uplc (error))))
(expect-compiled-status 'error-not-success 'unsat
                        (compile-succeeds 20 '() (uplc (error))))
(expect-compiled-status 'timeout-not-success 'unsat
                        (compile-succeeds 0 '() (uplc-int 7)))
(expect-compiled-status 'timeout-not-error 'unsat
                        (compile-error 0 '() (uplc (error))))
(expect-compiled-status
 'lambda-is-success 'sat
 (smt-compile-succeeds 20 '() (uplc (lam x x))))

;;; The source stays deployable while an explicitly rooted plan applies it
;;; and feeds its result into another ordinary UPLC program.
(define identity (uplc (lam x x)))
(define increment
  (uplc (lam x ((builtin addInteger) x (con integer 1)))))
(define identity-source
  (asserted-term-asserting (asserted-term-of identity) true-assertion))
(define applied-identity-query
  (asserted-term-applied-with
   identity-source (expectation-int 9) (list (uplc-int 9))))
(check-equal 'applied-query-erases-to-source
             (uplc-query-erase applied-identity-query) identity)
(check-equal 'attached-assertion-retained
             (asserted-term-assertions
              (uplc-query-source applied-identity-query))
             (list true-assertion))
(expect-compiled-status
 'named-dsl-application-query 'sat
 (smt-compile-query 80 '() applied-identity-query))

(define consumed-query
  (uplc-query-with-expectation
   (uplc-query-consume-result
    (uplc-query-apply-arguments
     (uplc-query-of-term identity) (list (uplc-int 9)))
    increment)
   (expectation-int 10)))
(check-equal 'consumed-query-erases-to-source
             (uplc-query-erase consumed-query) identity)
(expect-compiled-status
 'apply-then-consume-result 'sat
 (smt-compile-query 100 '() consumed-query))

(define mismatching-consumer-query
  (uplc-query-with-expectation consumed-query (expectation-int 8)))
(expect-compiled-status
 'consumer-result-mismatch 'unsat
 (smt-compile-query 100 '() mismatching-consumer-query))

;;; Arbitrary successful result shapes are matched by a UPLC consumer, so the
;;; API is not restricted to the primitive Bool/Int endpoint constructors.
(define bytes-source
  (asserted-term-of
   (uplc ((builtin appendByteString)
          (con bytestring "0102") (con bytestring "0304")))))
(define expected-bytes-predicate
  (uplc (lam bytes
          ((builtin equalsByteString) bytes
           (con bytestring "01020304")))))
(define bytes-result-query
  (asserted-term-result-satisfies bytes-source expected-bytes-predicate))
(expect-compiled-status
 'bytes-result-consumer 'sat
 (smt-compile-query 100 '() bytes-result-query))

;;; Parameter predicates use ordinary named DSL terms; facade normalization
;;; lowers them while preserving the declaration-index convention.
(define positive-predicate
  (uplc (lam x
          ((builtin lessThanInteger) (con integer 0) x))))
(define fixed-positive
  (let ((base (symbolic-integer "positive_x")))
    (symbolic-declaration-with-assumptions
     base
     (list (smt-eq (smt-sym (symbolic-declaration-name base))
                   (smt-int 4))))))
(define fixed-negative
  (let ((base (symbolic-integer "negative_x")))
    (symbolic-declaration-with-assumptions
     base
     (list (smt-eq (smt-sym (symbolic-declaration-name base))
                   (smt-int -1))))))
(define named-positive-parameter-assertion
  (assertion-on-parameter 60 positive-predicate 1))
;;; Facade normalization must handle the mixed AST produced by a named DSL
;;; predicate wrapped around the numeric declaration variable.
(define normalized-named-parameter-assertion
  (smt-normalize-assertion named-positive-parameter-assertion))
(check-true 'named-parameter-assertion-normalizes
            normalized-named-parameter-assertion)
(check-equal
 'named-parameter-exact-lowered-ast
 (uplc-assertion-term normalized-named-parameter-assertion)
 (vector
  'app
  (vector
   'lam "x"
   (vector
    'app
    (vector 'app
            (vector 'builtin 'lessThanInteger)
            (vector 'con (exact-const-integer 0)))
    (vector 'var 1)))
  (vector 'var 1)))
(define positive-parameter-assertion
  (assertion-on-parameter
   60 (smt-normalize-term positive-predicate) 1))
(check-true 'valid-parameter-index
            (assertion-on-parameter-checked
             (list fixed-positive) 60 (expectation-bool #t)
             (smt-normalize-term positive-predicate) 1))
(check-false 'zero-parameter-index
             (assertion-on-parameter-checked
              (list fixed-positive) 60 (expectation-bool #t)
              (smt-normalize-term positive-predicate) 0))
(check-false 'past-end-parameter-index
             (assertion-on-parameter-checked
              (list fixed-positive) 60 (expectation-bool #t)
              (smt-normalize-term positive-predicate) 2))
(check-false 'malformed-parameter-declarations
             (assertion-on-parameter-checked
              'not-a-list 60 (expectation-bool #t)
              (smt-normalize-term positive-predicate) 1))
(check-false 'malformed-parameter-indices
             (assertion-on-parameters-checked
              (list fixed-positive) 60 (expectation-bool #t)
              (smt-normalize-term positive-predicate) 'not-a-list))
(check-false 'normalizer-rejects-negative-assertion-fuel
             (smt-normalize-assertion
              (make-uplc-assertion
               -1 (uplc-bool #t) (expectation-bool #t))))
(check-false 'normalizer-rejects-invalid-assertion-expectation
             (smt-normalize-assertion
              (make-uplc-assertion 10 (uplc-bool #t) (vector 'bogus))))
(check-false 'normalizer-rejects-invalid-query-expectation
             (smt-normalize-query
              (make-uplc-query
               (asserted-term-of (uplc-bool #t)) query-target-source
               (vector 'bogus))))
(expect-compiled-status
 'positive-parameter-holds 'sat
 (compile-assertions-satisfiable-checked
  (list fixed-positive) (list positive-parameter-assertion)))
(expect-compiled-status
 'negative-parameter-rejected 'unsat
 (compile-assertions-satisfiable-checked
  (list fixed-negative) (list positive-parameter-assertion)))

;;; Source-rooted targets are explicitly acyclic.  A mutable Scheme vector
;;; cannot smuggle a cyclic plan through the checked compiler.
(define cyclic-target (vector 'applied #f '()))
(vector-set! cyclic-target 1 cyclic-target)
(check-false 'cyclic-target-shape-rejected
             (query-target? cyclic-target))
(define cyclic-query
  (make-uplc-query
   (asserted-term-of (uplc-int 1)) cyclic-target (expectation-int 1)))
(check-false 'cyclic-target-not-compiled
             (compile-uplc-query-checked 20 '() cyclic-query))

(finish-tests "query-assertions-z3")
