;;; Lower immutable refinement descriptors to ordinary UPLC query terms.
(library (plutuss refine lower)
  (export
   substitute-free-names
   clause-application clause-application-with-environment
   clauses-conjunction-with-environment
   refined-input-terms refined-input-environment refined-target-term
   result-consumer-term
   binding->symbolic-declaration binding-requires-kind-observation?)
  (import (chezscheme)
          (plutuss smt compiler)
          (plutuss refine core)
          (plutuss refine syntax))

  (define (environment-ref environment name)
    (let ((entry (assq name environment)))
      (and entry (cdr entry))))

  ;; Replace only free named UPLC variables.  Numeric de Bruijn variables and
  ;; names shadowed by a UPLC lambda retain their source meaning.
  (define (substitute-free-names term environment)
    (define (walk current bound)
      (unless (vector? current)
        (assertion-violation 'substitute-free-names
                             "expected an ordinary UPLC term" current))
      (case (vector-ref current 0)
        ((var)
         (let ((value (vector-ref current 1)))
           (let ((replacement
                  (and (string? value)
                       (not (memq (string->symbol value) bound))
                       (environment-ref environment (string->symbol value)))))
             (if replacement
                 (snapshot-uplc-term replacement)
                 (snapshot-uplc-term current)))))
        ((lam)
         (let ((binder (vector-ref current 1)))
           (immutable-vector
            'lam binder
            (walk (vector-ref current 2)
                  (cons (string->symbol binder) bound)))))
        ((app)
         (immutable-vector 'app
                           (walk (vector-ref current 1) bound)
                           (walk (vector-ref current 2) bound)))
        ((delay force)
         (immutable-vector (vector-ref current 0)
                           (walk (vector-ref current 1) bound)))
        ((con builtin uerror) (snapshot-uplc-term current))
        ((constr)
         (immutable-vector
          'constr (vector-ref current 1)
          (map (lambda (field) (walk field bound))
               (vector-ref current 2))))
        ((case)
         (immutable-vector
          'case
          (walk (vector-ref current 1) bound)
          (map (lambda (branch) (walk branch bound))
               (vector-ref current 2))))
        (else
         (assertion-violation 'substitute-free-names
                              "unsupported UPLC node" current))))
    (walk term '()))

  (define (clause-application clause)
    (uplc-apply*
     (refinement-predicate-term (refinement-clause-predicate clause))
     (refinement-clause-arguments clause)))

  (define (clause-application-with-environment clause environment)
    (substitute-free-names (clause-application clause) environment))

  (define true-term (immutable-vector 'con (cons 'bool #t)))
  (define false-term (immutable-vector 'con (cons 'bool #f)))

  (define (builtin-term name) (immutable-vector 'builtin name))
  (define (apply-term function argument)
    (immutable-vector 'app function argument))
  (define (delay-term term) (immutable-vector 'delay term))
  (define (force-term term) (immutable-vector 'force term))

  ;; Ordinary lazy UPLC conjunction.  If LEFT is not a Boolean the expression
  ;; errors, which is a refinement violation rather than host-side false.
  (define (uplc-and left right)
    (force-term
     (apply-term
      (apply-term
       (apply-term (force-term (builtin-term 'ifThenElse))
                   left)
       (delay-term right))
      (delay-term false-term))))

  (define (clauses-conjunction-with-environment clauses environment)
    (fold-right
     (lambda (clause rest)
       (uplc-and
        (clause-application-with-environment clause environment)
        rest))
     true-term clauses))

  (define (refined-input-terms definition)
    (let ((count
           (length
            (refinement-contract-inputs
             (refined-definition-contract definition)))))
      (let loop ((index 1) (result '()))
        (if (> index count)
            (reverse result)
            (loop (+ index 1) (cons (smt-parameter index) result))))))

  (define (refined-target-term definition)
    (refined-apply definition (refined-input-terms definition)))

  (define (refined-input-environment definition)
    (map cons
         (map refinement-binding-name
              (refinement-contract-inputs
               (refined-definition-contract definition)))
         (refined-input-terms definition)))

  (define (result-consumer-term definition)
    (let* ((contract (refined-definition-contract definition))
           (result-name
            (refinement-binding-name (refinement-contract-result contract)))
           (environment
            (cons (cons result-name
                        (immutable-vector 'var
                                          (symbol->string result-name)))
                  (refined-input-environment definition)))
           (body
            (clauses-conjunction-with-environment
             (refinement-contract-ensures contract) environment)))
      (immutable-vector 'lam (symbol->string result-name) body)))

  (define (binding->symbolic-declaration binding)
    (let ((name (symbol->string (refinement-binding-name binding))))
      (case (refinement-binding-kind binding)
        ((integer) (symbolic-integer name))
        ((bool) (symbolic-boolean name))
        ((bytestring) (symbolic-bytes name))
        ((string) (symbolic-string name))
        ((data) (symbolic-data name))
        ;; These constructors are represented through the checked dynamic Val
        ;; declaration and an exact kind observation in the refinement query.
        ((unit list data-list pair-data-list pair pair-data array constructor any)
         (symbolic-value name))
        (else
         (assertion-violation 'binding->symbolic-declaration
                              "unsupported refinement kind"
                              (refinement-binding-kind binding))))))

  (define (binding-requires-kind-observation? binding)
    (memq (refinement-binding-kind binding)
          '(unit list data-list pair-data-list pair pair-data array constructor))))
