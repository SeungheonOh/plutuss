(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt solver)
        (plutuss smt syntax))

(include "Test/SMT/ported/test-support.ss")

;;; Ported from BasicBuiltinDifferential.lean and GroundBuiltinBoundary.lean.
;;; Each certified builtin has a saturated closed success case.  The checked
;;; compiler must fold it to an exact Boolean assertion, and Z3 must accept
;;; the expected observation while rejecting mutually exclusive ones.
(define-record-type
  (ground-case make-ground-case ground-case?)
  (fields name term expected))

(define (integer-result value) (list 'integer value))
(define (boolean-result value) (list 'boolean value))
(define error-result '(error))

(define (primary name term expected)
  (make-ground-case name term expected))

(define euro-bytes (bytevector #xe2 #x82 #xac))
(define data-i2 (list 'I 2))
(define data-b23 (list 'B (bytevector 2 3)))
(define data-map
  (list 'Map (list (cons (list 'I 1) data-b23))))
(define data-constr
  (list 'Constr 7 (list data-i2)))
(define data-list12
  (list 'List (list (list 'I 1) (list 'I 2))))

(define ground-success-cases
  (list
   (primary "addInteger"
            (uplc-call "addInteger" 0 (list (uplc-int 2) (uplc-int 3)))
            (integer-result 5))
   (primary "subtractInteger"
            (uplc-call "subtractInteger" 0
                       (list (uplc-int 2) (uplc-int 7)))
            (integer-result -5))
   (primary "multiplyInteger"
            (uplc-call "multiplyInteger" 0
                       (list (uplc-int -3) (uplc-int 7)))
            (integer-result -21))
   (primary "divideInteger"
            (uplc-call "divideInteger" 0
                       (list (uplc-int -5) (uplc-int 2)))
            (integer-result -3))
   (primary "quotientInteger"
            (uplc-call "quotientInteger" 0
                       (list (uplc-int -5) (uplc-int 2)))
            (integer-result -2))
   (primary "remainderInteger"
            (uplc-call "remainderInteger" 0
                       (list (uplc-int -5) (uplc-int 2)))
            (integer-result -1))
   (primary "modInteger"
            (uplc-call "modInteger" 0
                       (list (uplc-int -5) (uplc-int 2)))
            (integer-result 1))
   (primary "equalsInteger"
            (uplc-call "equalsInteger" 0
                       (list (uplc-int 4) (uplc-int 4)))
            (boolean-result #t))
   (primary "lessThanInteger"
            (uplc-call "lessThanInteger" 0
                       (list (uplc-int -1) (uplc-int 0)))
            (boolean-result #t))
   (primary "lessThanEqualsInteger"
            (uplc-call "lessThanEqualsInteger" 0
                       (list (uplc-int 3) (uplc-int 3)))
            (boolean-result #t))

   (primary "appendByteString"
            (uplc-call "lengthOfByteString" 0
             (list (uplc-call "appendByteString" 0
                    (list (uplc-bytes (bytevector 1 2))
                          (uplc-bytes (bytevector 3 4))))))
            (integer-result 4))
   (primary "consByteString"
            (uplc-call "indexByteString" 0
             (list (uplc-call "consByteString" 0
                    (list (uplc-int 255)
                          (uplc-bytes (bytevector 1 2))))
                   (uplc-int 0)))
            (integer-result 255))
   (primary "sliceByteString"
            (uplc-call "lengthOfByteString" 0
             (list (uplc-call "sliceByteString" 0
                    (list (uplc-int -2) (uplc-int 9)
                          (uplc-bytes (bytevector 1 2 3))))))
            (integer-result 3))
   (primary "lengthOfByteString"
            (uplc-call "lengthOfByteString" 0
                       (list (uplc-bytes (bytevector 1 2 3))))
            (integer-result 3))
   (primary "indexByteString"
            (uplc-call "indexByteString" 0
                       (list (uplc-bytes (bytevector 9 8)) (uplc-int 1)))
            (integer-result 8))
   (primary "equalsByteString"
            (uplc-call "equalsByteString" 0
                       (list (uplc-bytes (bytevector 1 2))
                             (uplc-bytes (bytevector 1 2))))
            (boolean-result #t))
   (primary "lessThanByteString"
            (uplc-call "lessThanByteString" 0
                       (list (uplc-bytes (bytevector 1))
                             (uplc-bytes (bytevector 1 0))))
            (boolean-result #t))
   (primary "lessThanEqualsByteString"
            (uplc-call "lessThanEqualsByteString" 0
                       (list (uplc-bytes (bytevector 1 255))
                             (uplc-bytes (bytevector 1 255))))
            (boolean-result #t))

   (primary "appendString"
            (uplc-call "equalsString" 0
             (list (uplc-call "appendString" 0
                    (list (uplc-string "a") (uplc-string "€")))
                   (uplc-string "a€")))
            (boolean-result #t))
   (primary "equalsString"
            (uplc-call "equalsString" 0
                       (list (uplc-string "same") (uplc-string "same")))
            (boolean-result #t))
   (primary "encodeUtf8"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "encodeUtf8" 0 (list (uplc-string "€")))
                   (uplc-bytes euro-bytes)))
            (boolean-result #t))
   (primary "decodeUtf8"
            (uplc-call "equalsString" 0
             (list (uplc-call "decodeUtf8" 0 (list (uplc-bytes euro-bytes)))
                   (uplc-string "€")))
            (boolean-result #t))

   (primary "ifThenElse"
            (uplc-call "ifThenElse" 1
                       (list (uplc-bool #t) (uplc-int 11) (uplc-int 22)))
            (integer-result 11))
   (primary "chooseUnit"
            (uplc-call "chooseUnit" 1 (list uplc-unit (uplc-int 9)))
            (integer-result 9))
   (primary "trace"
            (uplc-call "trace" 1
                       (list (uplc-string "message") (uplc-int 8)))
            (integer-result 8))
   (primary "fstPair"
            (uplc-call "fstPair" 2 (list (uplc-integer-pair 4 5)))
            (integer-result 4))
   (primary "sndPair"
            (uplc-call "sndPair" 2 (list (uplc-integer-pair 4 5)))
            (integer-result 5))
   (primary "chooseList"
            (uplc-call "chooseList" 2
                       (list (uplc-integer-list '())
                             (uplc-int 10) (uplc-int 20)))
            (integer-result 10))
   (primary "mkCons"
            (uplc-call "headList" 1
             (list (uplc-call "mkCons" 1
                    (list (uplc-int 7) (uplc-integer-list '(8))))))
            (integer-result 7))
   (primary "headList"
            (uplc-call "headList" 1 (list (uplc-integer-list '(9 8))))
            (integer-result 9))
   (primary "tailList"
            (uplc-call "headList" 1
             (list (uplc-call "tailList" 1
                              (list (uplc-integer-list '(9 8))))))
            (integer-result 8))
   (primary "nullList"
            (uplc-call "nullList" 1 (list (uplc-integer-list '())))
            (boolean-result #t))

   (primary "chooseData"
            (uplc-call "chooseData" 1
                       (list (uplc-data (list 'I 3))
                             (uplc-int 0) (uplc-int 1) (uplc-int 2)
                             (uplc-int 3) (uplc-int 4)))
            (integer-result 3))
   (primary "constrData"
            (uplc-call "equalsData" 0
             (list (uplc-call "constrData" 0
                    (list (uplc-int 7) (uplc-data-list (list data-i2))))
                   (uplc-data data-constr)))
            (boolean-result #t))
   (primary "mapData"
            (uplc-call "equalsData" 0
             (list (uplc-call "mapData" 0
                    ;; Source `(list (pair data data))` is a generic
                    ;; ConstList<PairData> in Moist.  Obtain the specialized
                    ;; ConstPairDataList accepted by MapData from UnMapData.
                    (list (uplc-call "unMapData" 0
                                     (list (uplc-data data-map)))))
                   (uplc-data data-map)))
            (boolean-result #t))
   (primary "listData"
            (uplc-call "equalsData" 0
             (list (uplc-call "listData" 0
                    (list (uplc-data-list
                           (list (list 'I 1) (list 'I 2)))))
                   (uplc-data data-list12)))
            (boolean-result #t))
   (primary "iData"
            (uplc-call "equalsData" 0
             (list (uplc-call "iData" 0 (list (uplc-int -12)))
                   (uplc-data (list 'I -12))))
            (boolean-result #t))
   (primary "bData"
            (uplc-call "equalsData" 0
             (list (uplc-call "bData" 0
                              (list (uplc-bytes (bytevector 1 2))))
                   (uplc-data (list 'B (bytevector 1 2)))))
            (boolean-result #t))
   (primary "unConstrData"
            (uplc-call "unIData" 0
             (list (uplc-call "fstPair" 2
                    (list (uplc-call "unConstrData" 0
                                     (list (uplc-data data-constr)))))))
            (integer-result 7))
   (primary "unMapData"
            (uplc-call "equalsData" 0
             (list (uplc-call "mapData" 0
                    (list (uplc-call "unMapData" 0
                                     (list (uplc-data data-map)))))
                   (uplc-data data-map)))
            (boolean-result #t))
   (primary "unListData"
            (uplc-call "nullList" 1
             (list (uplc-call "unListData" 0
                              (list (uplc-data (list 'List '()))))))
            (boolean-result #t))
   (primary "unIData"
            (uplc-call "unIData" 0 (list (uplc-data (list 'I -12))))
            (integer-result -12))
   (primary "unBData"
            (uplc-call "lengthOfByteString" 0
             (list (uplc-call "unBData" 0
                    (list (uplc-data (list 'B (bytevector 1 2)))))))
            (integer-result 2))
   (primary "equalsData"
            (uplc-call "equalsData" 0
                       (list (uplc-data data-constr)
                             (uplc-data data-constr)))
            (boolean-result #t))
   (primary "mkPairData"
            (uplc-call "unIData" 0
             (list (uplc-call "fstPair" 2
                    (list (uplc-call "mkPairData" 0
                           (list (uplc-data (list 'I 1))
                                 (uplc-data (list 'I 2))))))))
            (integer-result 1))
   (primary "mkNilData"
            (uplc-call "nullList" 1
             (list (uplc-call "mkNilData" 0 (list uplc-unit))))
            (boolean-result #t))
   (primary "mkNilPairData"
            (uplc-call "equalsData" 0
             (list (uplc-call "mapData" 0
                    (list (uplc-call "mkNilPairData" 0 (list uplc-unit))))
                   (uplc-data (list 'Map '()))))
            (boolean-result #t))

   (primary "integerToByteString"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "integerToByteString" 0
                    (list (uplc-bool #t) (uplc-int 2) (uplc-int 258)))
                   (uplc-bytes (bytevector 1 2))))
            (boolean-result #t))
   (primary "byteStringToInteger"
            (uplc-call "byteStringToInteger" 0
                       (list (uplc-bool #f)
                             (uplc-bytes (bytevector 1 2))))
            (integer-result 513))
   (primary "andByteString"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "andByteString" 0
                    (list (uplc-bool #t)
                          (uplc-bytes (bytevector #xf0 #x0f))
                          (uplc-bytes (bytevector #xaa))))
                   (uplc-bytes (bytevector #xa0 #x0f))))
            (boolean-result #t))
   (primary "orByteString"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "orByteString" 0
                    (list (uplc-bool #t)
                          (uplc-bytes (bytevector #xf0 #x0f))
                          (uplc-bytes (bytevector #xaa))))
                   (uplc-bytes (bytevector #xfa #x0f))))
            (boolean-result #t))
   (primary "xorByteString"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "xorByteString" 0
                    (list (uplc-bool #t)
                          (uplc-bytes (bytevector #xf0 #x0f))
                          (uplc-bytes (bytevector #xaa))))
                   (uplc-bytes (bytevector #x5a #x0f))))
            (boolean-result #t))
   (primary "complementByteString"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "complementByteString" 0
                    (list (uplc-bytes (bytevector #x00 #xaa #xff))))
                   (uplc-bytes (bytevector #xff #x55 #x00))))
            (boolean-result #t))
   (primary "readBit"
            (uplc-call "readBit" 0
                       (list (uplc-bytes (bytevector 1)) (uplc-int 0)))
            (boolean-result #t))
   (primary "writeBits"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "writeBits" 0
                    (list (uplc-bytes (bytevector 0 0))
                          (uplc-integer-list '(0 15))
                          (uplc-bool #t)))
                   (uplc-bytes (bytevector #x80 #x01))))
            (boolean-result #t))
   (primary "replicateByte"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "replicateByte" 0
                    (list (uplc-int 3) (uplc-int #xab)))
                   (uplc-bytes (bytevector #xab #xab #xab))))
            (boolean-result #t))
   (primary "shiftByteString"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "shiftByteString" 0
                    (list (uplc-bytes (bytevector #x12 #x34))
                          (uplc-int 4)))
                   (uplc-bytes (bytevector #x23 #x40))))
            (boolean-result #t))
   (primary "rotateByteString"
            (uplc-call "equalsByteString" 0
             (list (uplc-call "rotateByteString" 0
                    (list (uplc-bytes (bytevector #x12 #x34))
                          (uplc-int -4)))
                   (uplc-bytes (bytevector #x41 #x23))))
            (boolean-result #t))
   (primary "countSetBits"
            (uplc-call "countSetBits" 0
                       (list (uplc-bytes (bytevector #x00 #xff #x81))))
            (integer-result 10))
   (primary "findFirstSetBit"
            (uplc-call "findFirstSetBit" 0
                       (list (uplc-bytes (bytevector #x04 #x00))))
            (integer-result 10))
   (primary "expModInteger"
            (uplc-call "expModInteger" 0
                       (list (uplc-int 3) (uplc-int 4) (uplc-int 5)))
            (integer-result 1))

   (primary "dropList"
            (uplc-call "headList" 1
             (list (uplc-call "dropList" 1
                    (list (uplc-int 1) (uplc-integer-list '(6 7))))))
            (integer-result 7))
   (primary "indexArray"
            (uplc-call "indexArray" 1
                       (list (uplc-integer-array '(4 5 6)) (uplc-int 2)))
            (integer-result 6))
   (primary "lengthOfArray"
            (uplc-call "lengthOfArray" 1
                       (list (uplc-integer-array '(4 5 6))))
            (integer-result 3))
   (primary "listToArray"
            (uplc-call "lengthOfArray" 1
             (list (uplc-call "listToArray" 1
                              (list (uplc-integer-list '(1 2 3 4))))))
            (integer-result 4))))

(define ground-error-cases
  (list
   (primary "divide-by-zero"
            (uplc-call "divideInteger" 0
                       (list (uplc-int 7) (uplc-int 0))) error-result)
   (primary "cons-byte-out-of-range"
            (uplc-call "consByteString" 0
                       (list (uplc-int 256) (uplc-bytes (bytevector))))
            error-result)
   (primary "index-byte-negative"
            (uplc-call "indexByteString" 0
                       (list (uplc-bytes (bytevector 1)) (uplc-int -1)))
            error-result)
   (primary "decode-overlong-utf8"
            (uplc-call "decodeUtf8" 0
                       (list (uplc-bytes (bytevector #xc0 #x80))))
            error-result)
   (primary "head-empty-list"
            (uplc-call "headList" 1 (list (uplc-integer-list '())))
            error-result)
   (primary "un-i-data-wrong-constructor"
            (uplc-call "unIData" 0
                       (list (uplc-data (list 'B (bytevector 1)))))
            error-result)
   (primary "integer-to-bytes-overflow"
            (uplc-call "integerToByteString" 0
                       (list (uplc-bool #t) (uplc-int 1) (uplc-int 256)))
            error-result)
   (primary "read-bit-out-of-range"
            (uplc-call "readBit" 0
                       (list (uplc-bytes (bytevector 0)) (uplc-int 8)))
            error-result)
   (primary "write-bits-out-of-range"
            (uplc-call "writeBits" 0
                       (list (uplc-bytes (bytevector 0))
                             (uplc-integer-list '(8)) (uplc-bool #t)))
            error-result)
   (primary "negative-replicate"
            (uplc-call "replicateByte" 0
                       (list (uplc-int -1) (uplc-int 0)))
            error-result)
   (primary "negative-exp-mod-exponent"
            (uplc-call "expModInteger" 0
                       (list (uplc-int 2) (uplc-int -1) (uplc-int 4)))
            error-result)
   (primary "index-array-at-end"
            (uplc-call "indexArray" 1
                       (list (uplc-integer-array '(4)) (uplc-int 1)))
            error-result)))

(define (query-for expected term)
  (case (car expected)
    ((integer) (smt-compile-int-equal 120 '() term (cadr expected)))
    ((boolean) (smt-compile-bool-equal 120 '() term (cadr expected)))
    ((error) (smt-compile-error 120 '() term))))

(define (wrong-query-for expected term)
  (case (car expected)
    ((integer) (smt-compile-int-equal 120 '() term (+ (cadr expected) 1)))
    ((boolean) (smt-compile-bool-equal 120 '() term (not (cadr expected))))
    ((error) (smt-compile-succeeds 120 '() term))))

(define (only-assertion compiled)
  (let ((assertions
         (smt-script-assertions (compiled-query-script-copy compiled))))
    (and (= (length assertions) 1) (car assertions))))

(define (expected-static-assertion expected right?)
  (case (car expected)
    ((integer)
     (smt-eq (smt-int (cadr expected))
             (smt-int (if right?
                          (cadr expected)
                          (+ (cadr expected) 1)))))
    ((boolean error) (smt-bool right?))))

(define (check-ground-case test)
  (let* ((name (ground-case-name test))
         (term (ground-case-term test))
         (expected (ground-case-expected test))
         (right (query-for expected term))
         (wrong (wrong-query-for expected term)))
    (check-true (list name 'expected-compiled) (compiled-smt-query? right))
    (check-true (list name 'wrong-compiled) (compiled-smt-query? wrong))
    (check-equal (list name 'static-expected-residual)
                 (only-assertion right)
                 (expected-static-assertion expected #t))
    (check-equal (list name 'static-wrong-residual)
                 (only-assertion wrong)
                 (expected-static-assertion expected #f))
    (expect-compiled-status (list name 'expected-z3) 'sat right)
    (expect-compiled-status (list name 'wrong-z3) 'unsat wrong)
    (if (eq? (car expected) 'error)
        (expect-compiled-status
         (list name 'bool-z3) 'unsat
         (smt-compile-bool-true 120 '() term))
        (expect-compiled-status
         (list name 'error-z3) 'unsat
         (smt-compile-error 120 '() term)))))

(define (recover-data-constructor-tag data-term)
  (uplc-call
   "unIData" 0
   (list
    (uplc-call
     "fstPair" 2
     (list (uplc-call "unConstrData" 0 (list data-term)))))))

(unless (equal? (getenv "PLUTUSS_SMT_GROUND_FIXTURE_ONLY") "1")
  (check-equal 'certified-ground-success-count
               (length ground-success-cases) 65)
  (check-equal 'ground-success-primary-names
               (map ground-case-name ground-success-cases)
               '("addInteger" "subtractInteger" "multiplyInteger"
               "divideInteger" "quotientInteger" "remainderInteger"
               "modInteger" "equalsInteger" "lessThanInteger"
               "lessThanEqualsInteger" "appendByteString" "consByteString"
               "sliceByteString" "lengthOfByteString" "indexByteString"
               "equalsByteString" "lessThanByteString"
               "lessThanEqualsByteString" "appendString" "equalsString"
               "encodeUtf8" "decodeUtf8" "ifThenElse" "chooseUnit" "trace"
               "fstPair" "sndPair" "chooseList" "mkCons" "headList"
               "tailList" "nullList" "chooseData" "constrData" "mapData"
               "listData" "iData" "bData" "unConstrData" "unMapData"
               "unListData" "unIData" "unBData" "equalsData" "mkPairData"
               "mkNilData" "mkNilPairData" "integerToByteString"
               "byteStringToInteger" "andByteString" "orByteString"
               "xorByteString" "complementByteString" "readBit" "writeBits"
               "replicateByte" "shiftByteString" "rotateByteString"
               "countSetBits" "findFirstSetBit" "expModInteger" "dropList"
                 "indexArray" "lengthOfArray" "listToArray"))

  (for-each check-ground-case
            (append ground-success-cases ground-error-cases))

  ;;; Data.Constr carries an Integer tag.  This is deliberately distinct from
  ;;; the Nat tag on the UPLC `constr` term/VConstr runtime value.
  (let* ((negative-literal-tag
          (recover-data-constructor-tag
           (uplc-data (list 'Constr -1 '()))))
         (negative-tag-base (symbolic-integer "negative Data tag"))
         (negative-tag-declaration
          (symbolic-declaration-with-assumptions
           negative-tag-base
           (list
            (smt-eq
             (smt-sym (symbolic-declaration-name negative-tag-base))
             (smt-int -1)))))
         (negative-symbolic-tag
          (recover-data-constructor-tag
           (uplc-call
            "constrData" 0
            (list (smt-parameter 1)
                  (uplc-call "mkNilData" 0 (list uplc-unit)))))))
    (expect-compiled-status
     'negative-data-literal-tag-sat 'sat
     (smt-compile-int-equal 120 '() negative-literal-tag -1))
    (expect-compiled-status
     'negative-data-literal-wrong-tag-unsat 'unsat
     (smt-compile-int-equal 120 '() negative-literal-tag 0))
    (expect-compiled-status
     'negative-data-symbolic-tag-sat 'sat
     (smt-compile-int-equal
      120 (list negative-tag-declaration) negative-symbolic-tag -1))
    (expect-compiled-status
     'negative-data-symbolic-wrong-tag-unsat 'unsat
     (smt-compile-int-equal
      120 (list negative-tag-declaration) negative-symbolic-tag 0)))

  (finish-tests "ground-builtins-z3"))
