(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt solver)
        (plutuss smt syntax)
        (plutuss smt compiler value)
        (plutuss smt compiler declarations)
        (plutuss smt compiler evaluation))

(include "Test/SMT/ported/test-support.ss")

;;; Recursive typed-container regressions.  Data-specialized and generic
;;; internal constructors with the same UPLC BuiltinType interoperate, while
;;; generic lists must retain their element type even when empty.

(define (cek-errors? term)
  (guard (condition (else #t))
    (uplc-eval term)
    #f))

;;; mkNilPairData returns `(list (pair data data))`, so every polymorphic list
;;; builtin accepts it.
(define null-specialized-pair-data-list
  (uplc-call "nullList" 1
   (list (uplc-call "mkNilPairData" 0 (list uplc-unit)))))
(check-equal 'cek-null-mk-nil-pair-data
             (uplc-eval null-specialized-pair-data-list)
             (uplc-bool #t))
(expect-compiled-status
 'null-mk-nil-pair-data-succeeds 'sat
 (compile-bool-true 120 '() null-specialized-pair-data-list))
(expect-compiled-status
 'null-mk-nil-pair-data-does-not-error 'unsat
 (compile-error 120 '() null-specialized-pair-data-list))

;;; writeBits requires `(list integer)` even when the list is empty.
(define empty-integer-const-list
  (vector 'con (cons '(list integer) '())))
(define empty-bool-const-list
  (vector 'con (cons '(list bool) '())))
(define unchanged-by-empty-write
  (uplc-call
   "equalsByteString" 0
   (list
    (uplc-call "writeBits" 0
               (list (uplc-bytes (bytevector #x12 #x34))
                     empty-integer-const-list (uplc-bool #t)))
    (uplc-bytes (bytevector #x12 #x34)))))
(expect-compiled-status
 'write-bits-empty-integer-list-succeeds 'sat
 (compile-bool-true 120 '() unchanged-by-empty-write))
(expect-compiled-status
 'write-bits-empty-integer-list-not-error 'unsat
 (compile-error 120 '() unchanged-by-empty-write))

(define write-with-wrong-empty-list
  (uplc-call "writeBits" 0
             (list (uplc-bytes (bytevector #x12 #x34))
                   empty-bool-const-list (uplc-bool #t))))
(check-true 'cek-write-bits-rejects-empty-bool-list
            (cek-errors? write-with-wrong-empty-list))
(expect-compiled-status
 'write-bits-empty-bool-list-errors 'sat
 (compile-error 120 '() write-with-wrong-empty-list))
(expect-compiled-status
 'write-bits-empty-bool-list-does-not-succeed 'unsat
 (compile-succeeds 120 '() write-with-wrong-empty-list))

;;; mapData accepts the canonical generic `(list (pair data data))` used by the
;;; official Plutus conformance fixture.
(define pair-data-value
  (cons (list 'I 1) (list 'I 2)))
(define generic-pair-data-list-source
  (vector 'con
          (cons '(list (pair data data)) (list pair-data-value))))
(define map-data-on-generic-pair-list
  (uplc-call "mapData" 0 (list generic-pair-data-list-source)))
(check-equal
 'cek-map-data-generic-pair-list
 (uplc-eval map-data-on-generic-pair-list)
 (uplc-data (list 'Map (list pair-data-value))))
(expect-compiled-status
 'map-data-generic-pair-list-succeeds 'sat
 (smt-compile-succeeds 120 '() map-data-on-generic-pair-list))
(expect-compiled-status
 'map-data-generic-pair-list-does-not-error 'unsat
 (smt-compile-error 120 '() map-data-on-generic-pair-list))

;;; Build a genuinely generic ConstList whose homogeneous elements are
;;; PairData constants, then select it through a symbolic UPLC conditional.
;;; Every successful branch must retain the generic `constant-list` IR tag,
;;; whose first-order encoding is VList rather than VPairDataList.
(define pair-data-constant-12
  (vector 'con
          (cons '(pair data data)
                (cons (list 'I 1) (list 'I 2)))))
(define pair-data-constant-13
  (vector 'con
          (cons '(pair data data)
                (cons (list 'I 1) (list 'I 3)))))
(define empty-generic-pair-list
  (vector 'con (cons '(list (pair data data)) '())))
(define generic-pair-list-one
  (uplc-call "mkCons" 1
             (list pair-data-constant-12 empty-generic-pair-list)))
(define generic-pair-list-two
  (uplc-call "mkCons" 1
             (list pair-data-constant-13 generic-pair-list-one)))
(define selected-generic-pair-list
  (uplc-call "ifThenElse" 1
             (list (smt-parameter 1)
                   generic-pair-list-one generic-pair-list-two)))
(define selected-generic-pair-list-lowered
  (smt-normalize-term selected-generic-pair-list))
(define bool-declaration (symbolic-boolean "recursive_const_choice"))
(define selected-outcomes
  (symbolic-evaluate
   120 (declarations->environment (list bool-declaration))
   selected-generic-pair-list-lowered))
(define selected-success-values
  (map outcome-value
       (filter (lambda (outcome) (eq? (outcome-tag outcome) 'ok))
               selected-outcomes)))
(check-true 'symbolic-control-has-successes
            (pair? selected-success-values))
(for-each
 (lambda (value)
   (check-equal 'selected-value-is-constant
                (sym-value-tag value) 'constant)
   (check-equal 'selected-value-retains-generic-list
                (sym-constant-tag (vector-ref value 1)) 'constant-list)
   (check-true 'selected-value-encodes-as-vlist
               (string-prefix?
                "(VList "
                (smt-render-expr (encode-symbolic-value value))))
   (check-false 'selected-value-not-pair-data-list
                (string-prefix?
                 "(VPairDataList "
                 (smt-render-expr (encode-symbolic-value value)))))
 selected-success-values)

;;; A downstream generic-list consumer must still work on either symbolic
;;; branch and recover the first PairData field.
(define selected-first-field
  (uplc-call "unIData" 0
   (list (uplc-call "fstPair" 2
          (list (uplc-call "headList" 1
                           (list selected-generic-pair-list)))))))
(expect-compiled-status
 'selected-generic-list-head-is-one 'sat
 (smt-compile-int-equal
  120 (list bool-declaration) selected-first-field 1))
(expect-compiled-status
 'selected-generic-list-not-error 'unsat
 (smt-compile-error 120 (list bool-declaration) selected-first-field))

(define selected-map-data
  (uplc-call "mapData" 0 (list selected-generic-pair-list)))
(expect-compiled-status
 'selected-generic-map-data-succeeds 'sat
 (smt-compile-succeeds 120 (list bool-declaration) selected-map-data))
(expect-compiled-status
 'selected-generic-map-data-not-error 'unsat
 (smt-compile-error 120 (list bool-declaration) selected-map-data))

;;; The same PairData head cannot be inserted into `(list bool)` merely because
;;; that tail happens to be empty.
(define pair-data-into-bool-list
  (uplc-call "mkCons" 1
             (list pair-data-constant-12 empty-bool-const-list)))
(check-true 'cek-mk-cons-retains-empty-list-type
            (cek-errors? pair-data-into-bool-list))
(expect-compiled-status
 'mk-cons-wrong-element-type-errors 'sat
 (smt-compile-error 120 '() pair-data-into-bool-list))
(expect-compiled-status
 'mk-cons-wrong-element-type-does-not-succeed 'unsat
 (smt-compile-succeeds 120 '() pair-data-into-bool-list))

;;; Joining two generic lists must not erase their distinct element types.
(define selected-empty-index-list
  (uplc-call "ifThenElse" 1
             (list (smt-parameter 1)
                   empty-integer-const-list empty-bool-const-list)))
(define write-selected-empty-list
  (uplc-call "writeBits" 0
             (list (uplc-bytes (bytevector #x12))
                   selected-empty-index-list (uplc-bool #t))))
(define (fixed-bool name value)
  (let ((declaration (symbolic-boolean name)))
    (symbolic-declaration-with-assumptions
     declaration
     (list
      (smt-eq (smt-sym (symbolic-declaration-name declaration))
              (smt-bool value))))))
(define choose-integer-list (fixed-bool "choose_integer_list" #t))
(define choose-bool-list (fixed-bool "choose_bool_list" #f))
(expect-compiled-status
 'typed-list-join-success-branch 'sat
 (smt-compile-succeeds
  120 (list choose-integer-list) write-selected-empty-list))
(expect-compiled-status
 'typed-list-join-success-branch-not-error 'unsat
 (smt-compile-error
  120 (list choose-integer-list) write-selected-empty-list))
(expect-compiled-status
 'typed-list-join-error-branch 'sat
 (smt-compile-error 120 (list choose-bool-list) write-selected-empty-list))
(expect-compiled-status
 'typed-list-join-error-branch-not-success 'unsat
 (smt-compile-succeeds
  120 (list choose-bool-list) write-selected-empty-list))

(finish-tests "recursive-const-identity")
