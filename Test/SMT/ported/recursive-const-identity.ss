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

;;; Strict recursive-Const identity regressions.  The element type annotation
;;; is not a substitute for the actual Const constructor: ConstList,
;;; ConstPairDataList, and the other specialized list constants have different
;;; CEK observations even where their recursive builtin types coincide.

;;; A specialized pair-data list is not a generic ConstList.
(define null-specialized-pair-data-list
  (uplc-call "nullList" 1
   (list (uplc-call "mkNilPairData" 0 (list uplc-unit)))))
(expect-compiled-status
 'null-mk-nil-pair-data-errors 'sat
 (compile-error 120 '() null-specialized-pair-data-list))
(expect-compiled-status
 'null-mk-nil-pair-data-does-not-succeed 'unsat
 (compile-succeeds 120 '() null-specialized-pair-data-list))

;;; An empty generic ConstList remains valid regardless of its element type;
;;; WriteBits never observes an element when the list is empty.
(define empty-bool-const-list
  (vector 'con (cons '(list bool) '())))
(define unchanged-by-empty-write
  (uplc-call
   "equalsByteString" 0
   (list
    (uplc-call "writeBits" 0
               (list (uplc-bytes (bytevector #x12 #x34))
                     empty-bool-const-list (uplc-bool #t)))
    (uplc-bytes (bytevector #x12 #x34)))))
(expect-compiled-status
 'write-bits-empty-bool-list-succeeds 'sat
 (compile-bool-true 120 '() unchanged-by-empty-write))
(expect-compiled-status
 'write-bits-empty-bool-list-not-error 'unsat
 (compile-error 120 '() unchanged-by-empty-write))

;;; This source is a generic `(list (pair data data))`, not the specialized
;;; ConstPairDataList constructor consumed by MapData.  A recursive type match
;;; alone must not silently change the Const identity.
(define pair-data-value
  (cons (list 'I 1) (list 'I 2)))
(define generic-pair-data-list-source
  (vector 'con
          (cons '(list (pair data data)) (list pair-data-value))))
(define map-data-on-generic-pair-list
  (uplc-call "mapData" 0 (list generic-pair-data-list-source)))
(expect-compiled-status
 'map-data-generic-pair-list-errors 'sat
 (smt-compile-error 120 '() map-data-on-generic-pair-list))
(expect-compiled-status
 'map-data-generic-pair-list-does-not-succeed 'unsat
 (smt-compile-succeeds 120 '() map-data-on-generic-pair-list))

;;; Build a genuinely generic, heterogeneous ConstList whose elements are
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
(define generic-pair-list-one
  (uplc-call "mkCons" 1
             (list pair-data-constant-12 empty-bool-const-list)))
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

(finish-tests "recursive-const-identity")
