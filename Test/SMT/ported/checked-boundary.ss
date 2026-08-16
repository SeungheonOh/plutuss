(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt solver)
        (plutuss smt syntax)
        (plutuss smt compiler value)
        (plutuss smt compiler declarations)
        (plutuss smt compiler query)
        (plutuss smt compiler validation))

(include "Test/SMT/ported/test-support.ss")

;;; Ported from SupportedQueries.lean, OutputContract.lean,
;;; RendererBoundaryQA.lean, and CheckedCompiler.lean.

(define canonical-suffix
  (list (smt-assert smt-true)
        (smt-check-sat-using z3-query-tactic-form)
        smt-get-model))

(define (script commands) (make-smt-command-script commands))

(check-true 'canonical-control-suffix
            (output-accepted? '() (script canonical-suffix)))
(check-false 'raw-command-rejected
             (output-accepted?
              '() (script (cons (smt-raw "(reset)") canonical-suffix))))
(check-false 'missing-solver-query
             (output-accepted?
              '() (script (list (smt-assert smt-true) smt-get-model))))
(check-false 'duplicate-solver-query
             (output-accepted?
              '() (script
                   (list (smt-assert smt-true)
                         (smt-check-sat-using z3-query-tactic-form)
                         (smt-check-sat-using z3-query-tactic-form)
                         smt-get-model))))
(check-false 'early-model-request
             (output-accepted?
              '() (script
                   (list (smt-assert smt-true) smt-get-model
                         (smt-check-sat-using z3-query-tactic-form)
                         smt-get-model))))
(check-false 'caller-controlled-tactic
             (output-accepted?
              '() (script
                   (list (smt-assert smt-true)
                         (smt-check-sat-using
                          '(then smt reset check-sat))
                         smt-get-model))))
(check-false 'undeclared-output-declaration
             (output-accepted?
              '() (script
                   (cons (smt-declare-const (smt-sanitize "x") 'int)
                         canonical-suffix))))

(define forbidden-commands
  (list (smt-comment "hidden")
        (smt-set-logic "ALL")
        (smt-declare-fun "rogue" '() 'bool)
        (smt-define-fun "rogue" '() 'bool smt-true)
        smt-check-sat
        (smt-get-value (list smt-true))))
(for-each
 (lambda (command)
   (check-false (list 'forbidden-command (smt-command-tag command))
                (generated-command-safe? '() command)))
 forbidden-commands)

;;; Renderer injection, reserved SMT atoms, arity, and CEK-sort separation.
(check-false 'delimiter-injection
             (expression-renderer-safe?
              (smt-app "and"
                       (list smt-true
                             (smt-sym "x) (assert false) ;")))))
(for-each
 (lambda (atom)
   (check-false (list 'reserved-atom atom)
                (expression-renderer-safe? (smt-sym atom))))
 '("true" "false" "0" "VUnit" "DNil"))
(check-false 'literal-as-nullary-app
             (expression-renderer-safe? (smt-app "true" '())))
(check-true 'known-nullary-constructor
            (expression-renderer-safe? (smt-app "VUnit" '())))
(check-true 'sanitized-symbol
            (expression-renderer-safe? (smt-sym (smt-sanitize "x"))))
(check-true 'typed-sequence-empty-token
            (expression-renderer-safe?
             (smt-sym "(as seq.empty UString)")))
(check-false 'invented-sequence-empty-token
             (expression-renderer-safe?
              (smt-sym "(as seq.empty (Seq Int))")))
(check-false 'wrong-known-arity
             (expression-has-sort? '()
                                   (smt-app "+" (list (smt-int 1)))
                                   'bool))
(check-false 'bytes-string-equality
             (expression-has-sort?
              '() (smt-eq (smt-bytes (bytevector)) (smt-string ""))
              'bool))
(check-false 'unknown-helper-sort
             (expression-has-sort?
              '() (smt-app "uplc_typo" (list (smt-int 1))) 'bool))
(check-false 'non-boolean-assertion
             (generated-assertions-sort-safe?
              '() (script (list (smt-assert (smt-int 1))))))

;;; Public validation helpers must fail closed on cyclic Scheme data rather
;;; than recurse forever (Lean inductive expressions cannot contain cycles).
(define cyclic-expression (vector 'ite smt-true smt-false #f))
(vector-set! cyclic-expression 3 cyclic-expression)
(check-false 'cyclic-expression-renderer
             (expression-renderer-safe? cyclic-expression))
(check-false 'cyclic-expression-sort
             (expression-sort '() cyclic-expression))
(define negative-constructor-data (list 'Constr -1 '()))
;;; Plutus Data constructor tags are Integer, unlike UPLC/VConstr tags, which
;;; are Nat.  Negative Data tags are valid and must survive source validation.
(check-true 'negative-data-constructor-expression
            (expression-renderer-safe?
             (smt-data-lit negative-constructor-data)))
(check-true 'negative-data-constructor-term
            (compiled-smt-query?
             (compile-succeeds
              20 '() (vector 'con (cons 'data negative-constructor-data)))))

;;; Caller expressions may be sorted yet partial.  Z3 assigns values outside
;;; their CEK domains, so all such declaration assumptions stay fail closed.
(define wrong-selector
  (smt-app "unVBool"
           (list (smt-app "VInt" (list (smt-int 0))))))
(define out-of-range-nth
  (smt-seq-nth (smt-bytes (bytevector 1)) (smt-int 1)))
(define invalid-singleton (smt-seq-unit (smt-int 300)))
(define zero-division
  (smt-app "uplc_tdiv" (list (smt-int 1) (smt-int 0))))
(define invalid-decode
  (smt-app "uplc_decodeUtf8" (list (smt-bytes (bytevector 255)))))
(define negative-extract
  (smt-seq-extract (smt-bytes (bytevector 1 2))
                   (smt-int -1) (smt-int 1)))
(for-each
 (lambda (entry)
   (check-false (car entry)
                (expression-totality-safe? (cdr entry))))
 (list (cons 'wrong-selector-partial wrong-selector)
       (cons 'out-of-range-nth-partial out-of-range-nth)
       (cons 'invalid-singleton-partial invalid-singleton)
       (cons 'zero-division-partial zero-division)
       (cons 'invalid-decode-partial invalid-decode)
       (cons 'negative-extract-partial negative-extract)))

;;; Mandatory decoder guards cannot be omitted or replaced by a lookalike.
(define guard-name (smt-sanitize "guard input"))
(define missing-byte-guard
  (make-symbolic-declaration
   guard-name 'bytes
   (sym-value-constant (sym-constant-bytes (smt-sym guard-name)))
   '()))
(define missing-string-guard
  (make-symbolic-declaration
   guard-name 'string
   (sym-value-constant (sym-constant-string (smt-sym guard-name)))
   '()))
(define missing-data-guard
  (make-symbolic-declaration
   guard-name 'data
   (sym-value-constant (sym-constant-data (smt-sym guard-name)))
   '()))
(define missing-val-guard
  (make-symbolic-declaration
   guard-name 'val (sym-value-dynamic (smt-sym guard-name)) '()))
(define forged-typed-val
  (make-symbolic-declaration
   guard-name 'val
   (sym-value-dynamic (smt-sym guard-name) '(list integer))
   (list (smt-app "val_valid" (list (smt-sym guard-name))))))
(define missing-constructor-guard
  (make-symbolic-declaration
   guard-name 'int (sym-value-constructor (smt-sym guard-name) '()) '()))

(for-each
 (lambda (declaration)
   (check-false (list 'missing-mandatory-guard
                      (symbolic-declaration-sort declaration))
                (declarations-input-safe? (list declaration)))
   (check-false (list 'missing-guard-compile
                      (symbolic-declaration-sort declaration))
                (compile-bool-true 20 (list declaration)
                                   (uplc-bool #t))))
 (list missing-byte-guard missing-string-guard missing-data-guard
       missing-val-guard missing-constructor-guard))

;;; BuiltinType metadata is trusted only when the compiler derives it.  An
;;; arbitrary Val declaration cannot claim a type that its SMT value does not
;;; encode or prove.
(check-false 'caller-cannot-assert-dynamic-builtin-type
             (declarations-input-safe? (list forged-typed-val)))
(check-false 'forged-dynamic-builtin-type-does-not-compile
             (compile-bool-true 20 (list forged-typed-val)
                                (uplc-bool #t)))

(define guarded-declarations
  (list (symbolic-bytes "bytes") (symbolic-string "string")
        (symbolic-data "data") (symbolic-value "value")
        (symbolic-constructor-tag "tag")))
(check-true 'all-required-guards-present
            (declarations-input-safe? guarded-declarations))
(check-true 'guarded-declarations-compile
            (compiled-smt-query?
             (compile-bool-true 20 guarded-declarations (uplc-bool #t))))

(check-false 'duplicate-declaration-name
             (declaration-names-distinct?
              (list (symbolic-integer "x") (symbolic-integer "x"))))
(check-false 'cross-sort-duplicate-name
             (compile-bool-true
              20 (list (symbolic-integer "x") (symbolic-bytes "x"))
              (uplc-bool #t)))

(define injected-declaration
  (symbolic-declaration-with-assumptions
   (symbolic-integer "x")
   (list (smt-sym "true) (assert false) ; renderer injection"))))
(check-false 'injected-declaration-renderer
             (declarations-renderer-safe? (list injected-declaration)))
(check-false 'injected-declaration-compile
             (compile-bool-true 20 (list injected-declaration)
                                (uplc-bool #t)))

;;; Opaque values nested inside otherwise well-shaped constructors are still
;;; outside the production fragment.
(define opaque-field-declaration
  (symbolic-constructor-tag
   "opaque"
   (list (sym-value-lambda
          (vector 'builtin (builtin-lookup "sha2_256")) '()))))
(check-false 'opaque-declaration-input
             (input-accepted? (list opaque-field-declaration)
                              (uplc-bool #t)))
(check-false 'opaque-declaration-compile
             (compile-bool-true 20 (list opaque-field-declaration)
                                (uplc-bool #t)))

;;; The public checked artifact is a snapshot: mutating a returned script or
;;; string cannot alter the solver input captured at compilation time.
(define sealed-query (compile-bool-true 20 '() (uplc-bool #t)))
(define sealed-before (compiled-query-smtlib sealed-query))
(define exposed-script (compiled-query-script-copy sealed-query))
(define exposed-assert
  (find (lambda (command) (eq? (smt-command-tag command) 'assert))
        (smt-script-commands exposed-script)))
(vector-set! exposed-assert 1 smt-false)
(check-equal 'script-copy-mutation-isolated
             (compiled-query-smtlib sealed-query) sealed-before)
(define exposed-text (compiled-query-smtlib sealed-query))
(string-set! exposed-text 0 #\;)
(check-equal 'string-copy-mutation-isolated
             (compiled-query-smtlib sealed-query) sealed-before)
(expect-compiled-status 'sealed-query-still-sat 'sat sealed-query)

;; Reflection must not recover private mutable solver text from the checked
;; capability.  Opaque records make `record-rtd` itself unavailable outside
;; the defining library; sealed prevents any derived record from extending the
;; authority if an RTD is ever intentionally exposed later.
(check-true
 'checked-query-record-is-opaque
 (guard (condition (else #t))
   (record-rtd sealed-query)
   #f))

(define sealed-bundle
  (compile-assertion-queries-checked
   (expectation-bool #t) 20 '() '() (uplc-bool #t)))
(check-true
 'checked-query-bundle-record-is-opaque
 (guard (condition (else #t))
   (record-rtd sealed-bundle)
   #f))

;;; The artifact also snapshots caller-owned literal payloads before checking
;;; and rendering.  Mutating a source bytevector after compilation must not
;;; alter either the solver authority or the structural inspection copy.
(define aliased-bytes (bytevector 1 2 3))
(define aliased-declaration (symbolic-bytes "aliased input"))
(define aliased-query
  (smt-compile-bool-true
   30 (list aliased-declaration)
   (uplc-call "equalsByteString" 0
              (list (smt-parameter 1)
                    (uplc-bytes aliased-bytes)))))
(define aliased-before (compiled-query-smtlib aliased-query))
(check-equal 'input-alias-script-initially-matches-seal
             (smt-render-script-dag
              (compiled-query-script-copy aliased-query))
             aliased-before)
(bytevector-u8-set! aliased-bytes 0 99)
(check-equal 'input-bytevector-mutation-isolated
             (compiled-query-smtlib aliased-query) aliased-before)
(check-equal 'input-alias-script-remains-snapshot
             (smt-render-script-dag
              (compiled-query-script-copy aliased-query))
             aliased-before)

;;; Cyclic host data is not a Lean concern, but Scheme must reject it without
;;; recursing forever or accepting a malformed finite-term witness.
(define cyclic-term (vector 'force #f))
(vector-set! cyclic-term 1 cyclic-term)
(check-false 'cyclic-uplc-rejected (uplc-term-valid? cyclic-term))
(check-false 'cyclic-uplc-not-compiled
             (compile-succeeds 20 '() cyclic-term))

(finish-tests "checked-boundary")
