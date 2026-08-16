;;; (plutuss) — convenience aggregate: re-exports the public API so callers can
;;; just (import (plutuss)) instead of importing each sub-library.
(library (plutuss)
  (export ;; front-end / machine
          parse-program name->debruijn machine-run
          ;; output
          pretty-program pretty-term term-alpha-eq? const-eq? bytevector->hex
          ;; flat / cbor codecs
          flat-encode-program flat-decode-program cbor-encode cbor-decode
          ;; syntax DSL (+ auxiliary keywords)
          uplc uplc-program uplc-eval uplc-run hex ->bytes
          define-uplc-syntax
          lam con builtin constr I B List Map Constr
          integer bytestring bool unit data pair
          ;; budget + errors + misc
          get-cpu-spent get-mem-spent get-mach-logs i64-max i64-min
          parse-err? eval-fail? parse-err-msg eval-fail-msg
          parse-error eval-failure builtin-lookup hex->bytevector
          ;; Current refinement-independent UPLC -> SMT compiler
          smt-parameter smt-normalize-term smt-normalize-text-term
          smt-normalize-flat-term smt-normalize-assertion
          smt-normalize-flat-assertion smt-normalize-query
          smt-normalize-flat-query
          symbolic-integer symbolic-boolean symbolic-bytes symbolic-string
          symbolic-data symbolic-arbitrary-data
          symbolic-bounded-bytes symbolic-bounded-data
          symbolic-bounded-data-list symbolic-data-composed
          symbolic-value symbolic-constructor-tag
          symbolic-declaration? symbolic-declaration-name
          symbolic-declaration-sort symbolic-declaration-value
          symbolic-declaration-assumptions
          symbolic-declaration-with-assumptions
          expectation-succeeds expectation-error
          expectation-bool expectation-int expectation-kind expectation-not-kind
          assertion-expecting assertion-succeeds assertion-returns-bool
          assertion-returns-int assertion-errors assertion-applied-with
          assertion-applied assertion-result-satisfies
          assertion-result-satisfies-with assertion-on-parameter
          assertion-on-parameter-with assertion-on-parameters
          assertion-on-parameters-with assertion-result-and-parameters-satisfy
          assertion-result-and-parameters-satisfy-with
          assertion-on-parameter-checked assertion-on-parameters-checked
          asserted-term-of asserted-term-erase asserted-term-asserting
          asserted-term-asserting-all asserted-term-expecting
          asserted-term-succeeds asserted-term-returns-bool
          asserted-term-returns-int asserted-term-errors
          asserted-term-applied-with asserted-term-applied
          asserted-term-applied-to-declarations-with
          asserted-term-applied-to-declarations
          asserted-term-result-satisfies-with asserted-term-result-satisfies
          asserted-term-applied-result-satisfies-with
          asserted-term-applied-result-satisfies
          uplc-query-of-term uplc-query-erase uplc-query-target
          uplc-query-with-expectation uplc-query-apply-arguments
          uplc-query-consume-result uplc-query-asserting
          uplc-query-asserting-all
          compile-checked compile-succeeds compile-bool-true
          compile-bool-equal compile-int-equal compile-error
          compile-with-assertions-checked
          compile-assertions-satisfiable-checked
          compile-assertion-queries-checked compile-uplc-query-checked
          compile-uplc-query-queries-checked
          current-value-builtin-unroll-limit
          current-value-token-unroll-limit
          smt-compile smt-compile-succeeds smt-compile-bool-true
          smt-compile-bool-equal smt-compile-int-equal smt-compile-error
          smt-compile-flat smt-compile-flat-succeeds
          smt-compile-flat-bool-true smt-compile-flat-bool-equal
          smt-compile-flat-int-equal smt-compile-flat-error
          smt-compile-query smt-compile-flat-query
          compiled-smt-query? compiled-query-smtlib
          compiled-query-status-smtlib compiled-query-script-copy
          compiled-assertion-queries? compiled-assertion-satisfiability
          compiled-assertion-target
          smt-command-script? smt-script-commands smt-script-assertions
          smt-render-script smt-render-script-dag
          smt-render-expr smt-render-expr-dag smt-render-expr-dag-result
          smt-dag-render-result? smt-dag-render-text
          smt-dag-render-bindings
          solve-compiled-query solve-uplc-query solve-flat-uplc-query z3-result?
          z3-result-status z3-result-model-output z3-command
          ;; Refinement types (ordinary `(plutuss dsl)` syntax)
          current-refinement-fuel refinement-kind? refinement-kinds
          define-refinement define/refined refined-call
          refined-function-term refined-apply
          refinement-binding? refinement-binding-name refinement-binding-kind
          refinement-predicate? refinement-predicate-name
          refinement-predicate-bindings refinement-predicate-term
          refinement-predicate-fuel refinement-predicate-fingerprint
          refinement-clause? refinement-clause-predicate
          refinement-clause-arguments
          refinement-effect? refinement-effect-tag
          refinement-effect-error-clause
          refinement-contract? refinement-contract-inputs
          refinement-contract-requires refinement-contract-result
          refinement-contract-ensures refinement-contract-effect
          refined-definition? refined-definition-name refined-definition-contract
          refined-definition-term refined-definition-fuel
          refined-definition-fingerprint
          refinement-verifier? make-refinement-verifier
          verify-refinement-predicate verify-refined verify-refined!
          refinement-verification? refinement-verification-definition
          refinement-verification-status refinement-verification-obligations
          refinement-verification-verified? refinement-verification-fingerprint
          refinement-obligation? refinement-obligation-name
          refinement-obligation-kind refinement-obligation-expected
          refinement-obligation-actual refinement-obligation-ok?
          refinement-obligation-query refinement-obligation-model
          refinement-obligation-detail
          refinement-report display-refinement-report
          refinement-invariant-bundle? make-refinement-invariant-bundle
          compose-refinement-invariant-bundles
          refinement-invariant-bundle-name
          refinement-invariant-bundle-predicates
          refinement-invariant-bundle-components
          refinement-invariant-bundle-fingerprint
          refinement-invariant-use? make-refinement-invariant-use
          refinement-invariant-use-phase refinement-invariant-use-bundle
          refinement-case? make-refinement-case
          refinement-case-name refinement-case-definition
          refinement-case-invariant-uses refinement-case-fingerprint
          refinement-workflow? make-refinement-workflow
          refinement-workflow-name refinement-workflow-cases
          refinement-workflow-fingerprint
          refinement-case-verification?
          refinement-case-verification-case
          refinement-case-verification-result
          refinement-workflow-verification?
          refinement-workflow-verification-workflow
          refinement-workflow-verification-cases
          refinement-workflow-verification-status
          verify-refinement-workflow
          refinement-interface-entailment?
          make-refinement-interface-entailment
          refinement-interface-entailment-name
          refinement-interface-entailment-workflow
          refinement-interface-entailment-source-case
          refinement-interface-entailment-target-case
          refinement-interface-entailment-wiring
          refinement-interface-entailment-fingerprint
          refinement-interface-entailment-verification?
          refinement-interface-entailment-verification-entailment
          refinement-interface-entailment-verification-workflow
          refinement-interface-entailment-verification-source
          refinement-interface-entailment-verification-target
          refinement-interface-entailment-verification-bridge
          refinement-interface-entailment-verification-status
          refinement-interface-entailment-verification-non-vacuity-actual
          verify-refinement-interface-entailment
          refinement-evidence-sexp refinement-evidence-string
          write-refinement-evidence)
  (import (plutuss base) (plutuss value) (plutuss cbor) (plutuss cost)
          (plutuss state) (plutuss builtins) (plutuss machine)
          (plutuss frontend) (plutuss output) (plutuss flat) (plutuss dsl)
          (plutuss refine) (plutuss smt compiler)))
