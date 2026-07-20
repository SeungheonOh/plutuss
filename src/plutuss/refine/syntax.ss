;;; Hygienic refinement syntax layered on the existing Plutuss UPLC DSL.
(library (plutuss refine syntax)
  (export
   define-refinement define/refined refined-call
   refined-function-term refined-apply)
  (import (chezscheme)
          (plutuss dsl core)
          (plutuss refine core))

  (define (option-name=? value expected)
    (and (symbol? value)
         (string=? (symbol->string value) expected)))

  (define (require-option value expected who)
    (unless (option-name=? value expected)
      (assertion-violation who
                           (string-append "expected #:" expected)
                           value)))

  (define (effect-from-option option)
    (cond
     ((option-name=? option "total") refinement-effect-total)
     ((option-name=? option "may-error")
      refinement-effect-may-error)
     (else
      (assertion-violation 'define/refined
                           "expected #:total or #:may-error"
                           option))))

  (define-syntax refinement-clause-syntax
    (syntax-rules ()
      ((_ (predicate argument ...))
       (make-refinement-clause predicate
                               (list (uplc argument) ...)))))

  (define-syntax refinement-clauses-syntax
    (syntax-rules ()
      ((_ (clause ...))
       (list (refinement-clause-syntax clause) ...))))

  (define-syntax define-refinement
    (syntax-rules ()
      ((_ (name (argument kind) ...) option fuel body)
       (define name
         (begin
           (require-option 'option "fuel" 'define-refinement)
           (make-refinement-predicate
            'name
            (list (make-refinement-binding 'argument 'kind) ...)
            (uplc-lambda* '(argument ...) (uplc body))
            fuel))))
      ((_ (name (argument kind) ...) body)
       (define name
         (make-refinement-predicate
          'name
          (list (make-refinement-binding 'argument 'kind) ...)
          (uplc-lambda* '(argument ...) (uplc body)))))))

  ;; Options are deliberately ordered and unambiguous.  This keeps malformed
  ;; contracts out of a permissive option parser and makes the macro expansion
  ;; a transparent constructor call.
  (define-syntax define/refined
    (syntax-rules ()
      ;; Exact error domain with an explicit per-definition fuel budget.
      ((_ (name (argument kind) ...)
          requires-option (requirement ...)
          returns-option (result result-kind)
          ensures-option (postcondition ...)
          errors-option error-clause
          fuel-option fuel
          body)
       (define name
         (begin
           (require-option 'requires-option "requires" 'define/refined)
           (require-option 'returns-option "returns" 'define/refined)
           (require-option 'ensures-option "ensures" 'define/refined)
           (require-option 'errors-option "errors-when" 'define/refined)
           (require-option 'fuel-option "fuel" 'define/refined)
           (let* ((inputs
                   (list (make-refinement-binding 'argument 'kind) ...))
                  (requires
                   (refinement-clauses-syntax (requirement ...)))
                  (return-binding
                   (make-refinement-binding 'result 'result-kind))
                  (ensures
                   (refinement-clauses-syntax (postcondition ...)))
                  (effect
                   (make-refinement-effect-errors-when
                    (refinement-clause-syntax error-clause)))
                  (contract
                   (make-refinement-contract inputs requires return-binding
                                             ensures effect)))
             (make-refined-definition 'name contract (uplc body) fuel)))))
      ;; Explicit total/may-error effect and per-definition fuel.
      ((_ (name (argument kind) ...)
          requires-option (requirement ...)
          returns-option (result result-kind)
          ensures-option (postcondition ...)
          effect-option
          fuel-option fuel
          body)
       (define name
         (begin
           (require-option 'requires-option "requires" 'define/refined)
           (require-option 'returns-option "returns" 'define/refined)
           (require-option 'ensures-option "ensures" 'define/refined)
           (require-option 'fuel-option "fuel" 'define/refined)
           (let* ((inputs
                   (list (make-refinement-binding 'argument 'kind) ...))
                  (requires
                   (refinement-clauses-syntax (requirement ...)))
                  (return-binding
                   (make-refinement-binding 'result 'result-kind))
                  (ensures
                   (refinement-clauses-syntax (postcondition ...)))
                  (effect (effect-from-option 'effect-option))
                  (contract
                   (make-refinement-contract inputs requires return-binding
                                             ensures effect)))
             (make-refined-definition 'name contract (uplc body) fuel)))))
      ;; Exact error domain.
      ((_ (name (argument kind) ...)
          requires-option (requirement ...)
          returns-option (result result-kind)
          ensures-option (postcondition ...)
          errors-option error-clause
          body)
       (define name
         (begin
           (require-option 'requires-option "requires" 'define/refined)
           (require-option 'returns-option "returns" 'define/refined)
           (require-option 'ensures-option "ensures" 'define/refined)
           (require-option 'errors-option "errors-when" 'define/refined)
           (let* ((inputs
                   (list (make-refinement-binding 'argument 'kind) ...))
                  (requires
                   (refinement-clauses-syntax (requirement ...)))
                  (return-binding
                   (make-refinement-binding 'result 'result-kind))
                  (ensures
                   (refinement-clauses-syntax (postcondition ...)))
                  (effect
                   (make-refinement-effect-errors-when
                    (refinement-clause-syntax error-clause)))
                  (contract
                   (make-refinement-contract inputs requires return-binding
                                             ensures effect)))
             (make-refined-definition 'name contract (uplc body))))))
      ;; Explicit total/may-error effect.
      ((_ (name (argument kind) ...)
          requires-option (requirement ...)
          returns-option (result result-kind)
          ensures-option (postcondition ...)
          effect-option
          body)
       (define name
         (begin
           (require-option 'requires-option "requires" 'define/refined)
           (require-option 'returns-option "returns" 'define/refined)
           (require-option 'ensures-option "ensures" 'define/refined)
           (let* ((inputs
                   (list (make-refinement-binding 'argument 'kind) ...))
                  (requires
                   (refinement-clauses-syntax (requirement ...)))
                  (return-binding
                   (make-refinement-binding 'result 'result-kind))
                  (ensures
                   (refinement-clauses-syntax (postcondition ...)))
                  (effect (effect-from-option 'effect-option))
                  (contract
                   (make-refinement-contract inputs requires return-binding
                                             ensures effect)))
             (make-refined-definition 'name contract (uplc body))))))
      ;; Default total effect.
      ((_ (name (argument kind) ...)
          requires-option (requirement ...)
          returns-option (result result-kind)
          ensures-option (postcondition ...)
          body)
       (define name
         (begin
           (require-option 'requires-option "requires" 'define/refined)
           (require-option 'returns-option "returns" 'define/refined)
           (require-option 'ensures-option "ensures" 'define/refined)
           (let* ((inputs
                   (list (make-refinement-binding 'argument 'kind) ...))
                  (requires
                   (refinement-clauses-syntax (requirement ...)))
                  (return-binding
                   (make-refinement-binding 'result 'result-kind))
                  (ensures
                   (refinement-clauses-syntax (postcondition ...)))
                  (contract
                   (make-refinement-contract
                    inputs requires return-binding ensures
                    refinement-effect-total)))
             (make-refined-definition 'name contract (uplc body))))))))

  (%define-uplc-transformer refined-call
    (lambda (stx)
      (define (option=? identifier expected)
        (let ((datum (syntax->datum identifier)))
          (and (symbol? datum)
               (string=? (symbol->string datum) expected))))
      (syntax-case stx ()
        ((_ mode-option argument ...)
         (option=? #'mode-option "mode")
         (syntax-error stx
                       "refined-call has exact semantics; call modes are not part of the API"))
        ((_ callee argument ...)
         #'(refined-apply callee (list (uplc argument) ...))))))

  (define refined-function-term refined-definition-term)

  (define (refined-apply definition arguments)
    (unless (refined-definition? definition)
      (assertion-violation 'refined-apply
                           "expected a refined definition" definition))
    (unless (list? arguments)
      (assertion-violation 'refined-apply
                           "expected a proper argument list" arguments))
    (let ((expected
           (length
            (refinement-contract-inputs
             (refined-definition-contract definition)))))
      (unless (= expected (length arguments))
        (assertion-violation 'refined-apply
                             "refined application arity mismatch"
                             (refined-definition-name definition)
                             expected (length arguments))))
    (uplc-apply* (refined-definition-term definition)
                 (map snapshot-uplc-term arguments)))
)
