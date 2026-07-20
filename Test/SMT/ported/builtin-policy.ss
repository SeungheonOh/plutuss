(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt solver)
        (plutuss smt syntax)
        (plutuss smt compiler prelude)
        (plutuss smt compiler validation))

(include "Test/SMT/ported/test-support.ss")

;;; Ported from SupportedQueries.lean and CheckedCompiler.lean.  This pins the
;;; complete ledger, rather than sampling whichever builtins a test happens
;;; to mention.
(define unsupported-builtins
  '("sha2_256" "sha3_256" "blake2b_256" "verifyEd25519Signature"
    "verifyEcdsaSecp256k1Signature" "verifySchnorrSecp256k1Signature"
    "bls12_381_G1_add" "bls12_381_G1_neg" "bls12_381_G1_scalarMul"
    "bls12_381_G1_equal" "bls12_381_G1_hashToGroup"
    "bls12_381_G1_compress" "bls12_381_G1_uncompress"
    "bls12_381_G2_add" "bls12_381_G2_neg" "bls12_381_G2_scalarMul"
    "bls12_381_G2_equal" "bls12_381_G2_hashToGroup"
    "bls12_381_G2_compress" "bls12_381_G2_uncompress"
    "bls12_381_millerLoop" "bls12_381_mulMlResult"
    "bls12_381_finalVerify" "keccak_256" "blake2b_224" "ripemd_160"
    "bls12_381_G1_multiScalarMul" "bls12_381_G2_multiScalarMul"
    "serialiseData" "insertCoin" "lookupCoin" "scaleValue" "unionValue"
    "valueContains" "valueData" "unValueData"))

(define all-builtins
  (map bdesc-name (vector->list builtins-vector)))

(define expected-supported
  (filter (lambda (name) (not (member name unsupported-builtins)))
          all-builtins))

(define (same-string-set? left right)
  (and (= (length left) (length right))
       (for-all (lambda (item) (and (member item right) #t)) left)
       (for-all (lambda (item) (and (member item left) #t)) right)))

(check-equal 'complete-ledger-count (length all-builtins) 101)
(check-equal 'supported-ledger-count (length supported-builtin-names) 65)
(check-equal 'unsupported-ledger-count (length unsupported-builtins) 36)
(check-true 'complete-ledger-unique (unique-strings? all-builtins))
(check-true 'supported-ledger-unique
            (unique-strings? supported-builtin-names))
(check-true 'unsupported-ledger-unique
            (unique-strings? unsupported-builtins))
(check-true 'policy-is-exact
            (same-string-set? expected-supported supported-builtin-names))

(for-each
 (lambda (name)
   (let ((term (vector 'builtin (builtin-lookup name))))
     (check-true (list 'allowed name) (builtin-allowed? name))
     (check-true (list 'term-valid name) (uplc-term-valid? term))
     ;; All public result observations must admit exactly the same source
     ;; fragment, even when the bare builtin is not yet saturated.
     (check-true (list 'compile-succeeds name)
                 (compiled-smt-query? (compile-succeeds 1 '() term)))
     (check-true (list 'compile-bool name)
                 (compiled-smt-query? (compile-bool-true 1 '() term)))
     (check-true (list 'compile-int name)
                 (compiled-smt-query? (compile-int-equal 1 '() term 0)))
     (check-true (list 'compile-error name)
                 (compiled-smt-query? (compile-error 1 '() term)))))
 supported-builtin-names)

(for-each
 (lambda (name)
   (let ((term (vector 'builtin (builtin-lookup name))))
     (check-false (list 'opaque-not-allowed name) (builtin-allowed? name))
     (check-false (list 'opaque-term-invalid name) (uplc-term-valid? term))
     (check-false (list 'reject-succeeds name)
                  (compile-succeeds 1 '() term))
     (check-false (list 'reject-bool name)
                  (compile-bool-true 1 '() term))
     (check-false (list 'reject-int name)
                  (compile-int-equal 1 '() term 0))
     (check-false (list 'reject-error name)
                  (compile-error 1 '() term))))
 unsupported-builtins)

;;; Rejection traverses inactive-looking syntax; it is not merely a check on
;;; the root builtin constructor.
(define nested-opaque
  (vector 'case (vector 'constr 0 '())
          (list (vector 'lam "ignored"
                        (vector 'builtin (builtin-lookup "sha2_256"))))))
(check-false 'nested-opaque-invalid (uplc-term-valid? nested-opaque))
(check-false 'nested-opaque-rejected
             (compile-bool-true 20 '() nested-opaque))

;;; Unsupported operations must not survive as callable uninterpreted
;;; functions in the reviewed prelude.
(define unsupported-function-heads
  '("uplc_serializeData" "uplc_sha2_256" "uplc_sha3_256"
    "uplc_blake2b_256" "uplc_keccak_256" "uplc_blake2b_224"
    "uplc_ripemd_160" "uplc_verifyEd25519Signature"
    "uplc_verifyEcdsaSecp256k1Signature" "uplc_verifySchnorrSecp256k1Signature"
    "uplc_g1_add" "uplc_g1_neg" "uplc_g1_scalarMul" "uplc_g1_equal"
    "uplc_g1_hashToGroup" "uplc_g1_compress" "uplc_g1_uncompress"
    "uplc_g2_add" "uplc_g2_neg" "uplc_g2_scalarMul" "uplc_g2_equal"
    "uplc_g2_hashToGroup" "uplc_g2_compress" "uplc_g2_uncompress"
    "uplc_millerLoop" "uplc_mulMlResult" "uplc_finalVerify"
    "uplc_g1_multiScalarMul" "uplc_g2_multiScalarMul" "uplc_insertCoin"
    "uplc_lookupCoin" "uplc_scaleValue" "uplc_unionValue"
    "uplc_valueContains" "uplc_valueData" "uplc_unValueData"))

(define rendered-full-prelude
  (apply string-append
         (map (lambda (command)
                (string-append (smt-render-command command) "\n"))
              compiler-full-prelude-commands)))

(check-equal 'unsupported-function-head-count
             (length unsupported-function-heads) 36)
(for-each
 (lambda (head)
   (check-false (list 'not-callable head)
                (string-contains? rendered-full-prelude head)))
 unsupported-function-heads)

(finish-tests "builtin-policy")
