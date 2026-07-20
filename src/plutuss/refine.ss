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
   refinement-report display-refinement-report)
  (import (plutuss refine core)
          (plutuss refine syntax)
          (plutuss refine backend)))
