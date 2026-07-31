;;; Production refinement-type facade.
;;;
;;; Import `(plutuss dsl)` alongside this library.  Predicate and function
;;; bodies are expanded by that one shared UPLC DSL; this facade deliberately
;;; does not provide a second source language or any legacy compatibility API.
(library (plutuss refine)
  (export
   ;; syntax and deployable terms
   define-refinement define/refined refined-call
   refined-function-term refined-apply
   ;; immutable descriptor inspection
   current-refinement-fuel refinement-kind? refinement-kinds
   refinement-binding? refinement-binding-name refinement-binding-kind
   refinement-predicate? refinement-predicate-name
   refinement-predicate-bindings refinement-predicate-term
   refinement-predicate-fuel refinement-predicate-fingerprint
   refinement-clause? refinement-clause-predicate
   refinement-clause-arguments
   refinement-effect? refinement-effect-tag refinement-effect-error-clause
   refinement-contract? refinement-contract-inputs
   refinement-contract-requires refinement-contract-result
   refinement-contract-ensures refinement-contract-effect
   refined-definition? refined-definition-name refined-definition-contract
   refined-definition-term refined-definition-fuel
   refined-definition-fingerprint
   ;; verification
   refinement-verifier? make-refinement-verifier
   verify-refinement-predicate verify-refined verify-refined!
   ;; structured diagnostics
   refinement-obligation? refinement-obligation-name
   refinement-obligation-kind refinement-obligation-expected
   refinement-obligation-actual refinement-obligation-ok?
   refinement-obligation-query refinement-obligation-model
   refinement-obligation-detail
   refinement-verification? refinement-verification-definition
   refinement-verification-status refinement-verification-obligations
   refinement-verification-verified? refinement-verification-fingerprint
   refinement-report display-refinement-report
   ;; workflow composition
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
   ;; explicit contract-interface entailment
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
   ;; canonical machine-readable evidence
   refinement-evidence-sexp refinement-evidence-string
   write-refinement-evidence)
  (import (plutuss refine core)
          (plutuss refine syntax)
          (plutuss refine backend)
          (plutuss refine workflow)
          (plutuss refine interface-entailment)
          (only (plutuss refine diagnostics)
                refinement-evidence-sexp refinement-evidence-string
                write-refinement-evidence)))
