;;; Public, refinement-independent SMT compiler facade.
;;;
;;; Use `(plutuss dsl)` to construct ordinary UPLC syntax.  The normalization
;;; helpers below lower closed named DSL terms into Plutuss's existing AST.
;;; `smt-parameter` creates a facade-only provenance node for a
;;; one-based declaration parameter; normalization turns it into a de Bruijn
;;; variable and shifts it safely through any surrounding named lambdas.
(library (plutuss smt compiler)
  (export
   ;; UPLC/DSL bridge
   smt-parameter smt-normalize-term smt-normalize-text-term
   smt-normalize-flat-term smt-normalize-assertion
   smt-normalize-flat-assertion smt-normalize-query
   smt-normalize-flat-query
   ;; symbolic declarations
   symbolic-integer symbolic-boolean symbolic-bytes symbolic-string
   symbolic-data symbolic-arbitrary-data symbolic-data-shaped symbolic-data-list
   symbolic-bounded-bytes symbolic-bounded-data symbolic-bounded-data-list
   symbolic-data-composed
   symbolic-data-pair-list
   symbolic-value symbolic-constructor-tag
   symbolic-declaration? symbolic-declaration-name symbolic-declaration-sort
   symbolic-declaration-value symbolic-declaration-assumptions
   symbolic-declaration-with-assumptions
   ;; result expectations and UPLC assertions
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
   ;; source-attached query API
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
   uplc-query-consume-result uplc-query-asserting uplc-query-asserting-all
   ;; production compilation (de Bruijn terms)
   compile-checked compile-succeeds compile-bool-true compile-bool-equal
   compile-int-equal compile-error compile-with-assertions-checked
   compile-assertions-satisfiable-checked
   compile-assertion-queries-checked compile-uplc-query-checked
   compile-uplc-query-queries-checked
   current-value-builtin-unroll-limit
   current-value-token-unroll-limit
   ;; convenience compilation accepting closed named DSL terms
   smt-compile smt-compile-succeeds smt-compile-bool-true
   smt-compile-bool-equal smt-compile-int-equal smt-compile-error
   smt-compile-flat smt-compile-flat-succeeds
   smt-compile-flat-bool-true smt-compile-flat-bool-equal
   smt-compile-flat-int-equal smt-compile-flat-error
   smt-compile-query smt-compile-flat-query
   ;; scripts and renderers
   compiled-smt-query? compiled-query-smtlib compiled-query-status-smtlib
   compiled-query-script-copy
   compiled-assertion-queries? compiled-assertion-satisfiability
   compiled-assertion-target
   smt-command-script? smt-script-commands smt-script-assertions
   smt-render-script smt-render-script-dag
   smt-render-expr smt-render-expr-dag smt-render-expr-dag-result
   smt-dag-render-result? smt-dag-render-text smt-dag-render-bindings
   ;; strict solver bridge
   solve-compiled-query solve-uplc-query solve-flat-uplc-query z3-result?
   z3-result-status z3-result-model-output z3-command)
  (import (chezscheme)
          (plutuss smt syntax)
          (plutuss smt dag-render)
          (plutuss smt solver)
          (plutuss smt compiler declarations)
          (plutuss smt compiler value)
          (plutuss smt compiler evaluation)
          (plutuss smt compiler query)
          (plutuss smt compiler validation)
          (plutuss smt compiler checked))

  (define (exact-positive-integer? value)
    (and (integer? value) (exact? value) (> value 0)))
  (define (exact-nonnegative-integer? value)
    (and (integer? value) (exact? value) (>= value 0)))
  (define (smt-parameter index)
    (unless (exact-positive-integer? index)
      (assertion-violation 'smt-parameter
                           "parameter index must be a positive exact integer"
                           index))
    ;; Keep declaration parameters distinct until facade normalization.  A
    ;; raw `(var 1)` underneath a lambda is already a valid local de Bruijn
    ;; reference, so its provenance cannot be recovered from shape alone.
    (immutable-vector 'smt-param index))

  ;; Query builders intentionally compose two representations: ordinary
  ;; `(plutuss dsl)` terms carry named variables, while symbolic parameters
  ;; are already positive de Bruijn indices into the declaration environment.
  ;; Lower only the named variables.  Sending the combined tree through the
  ;; frontend's all-named converter would try to compare an integer variable
  ;; with a string binder and reject otherwise valid assertions.
  (define (mixed-name->debruijn term constant-adapter)
    (define (bound-index name scope)
      (let loop ((remaining scope) (index 1))
        (cond ((null? remaining) #f)
              ((string=? (car remaining) name) index)
              (else (loop (cdr remaining) (+ index 1))))))
    (define (convert current scope)
      (unless (and (vector? current) (> (vector-length current) 0))
        (assertion-violation 'smt-normalize-term
                             "invalid UPLC term node" current))
      (case (vector-ref current 0)
        ((smt-param)
         (unless (and (= (vector-length current) 2)
                      (exact-positive-integer? (vector-ref current 1)))
           (assertion-violation 'smt-normalize-term
                                "malformed symbolic SMT parameter" current))
         ;; Declaration parameters live outside every UPLC lambda on the
         ;; current path.
         (vector 'var (+ (vector-ref current 1) (length scope))))
        ((var)
         (unless (= (vector-length current) 2)
           (assertion-violation 'smt-normalize-term
                                "malformed UPLC variable" current))
         (let ((variable (vector-ref current 1)))
           (cond
            ;; Numeric `var` nodes are already de Bruijn references.  Only the
            ;; distinct `smt-param` node above denotes the outer declaration
            ;; environment and is shifted through named binders.
            ((exact-nonnegative-integer? variable) current)
            ((string? variable)
             (let ((index (bound-index variable scope)))
               (unless index
                 (assertion-violation 'smt-normalize-term
                                      "free named UPLC variable" variable))
               (vector 'var index)))
            (else
             (assertion-violation 'smt-normalize-term
                                  "invalid UPLC variable" variable)))))
        ((lam)
         (unless (and (= (vector-length current) 3)
                      (string? (vector-ref current 1)))
           (assertion-violation 'smt-normalize-term
                                "malformed UPLC lambda" current))
         (let ((name (vector-ref current 1)))
           (vector 'lam name
                   (convert (vector-ref current 2) (cons name scope)))))
        ((app)
         (unless (= (vector-length current) 3)
           (assertion-violation 'smt-normalize-term
                                "malformed UPLC application" current))
         (vector 'app
                 (convert (vector-ref current 1) scope)
                 (convert (vector-ref current 2) scope)))
        ((delay force)
         (unless (= (vector-length current) 2)
           (assertion-violation 'smt-normalize-term
                                "malformed unary UPLC term" current))
         (vector (vector-ref current 0)
                 (convert (vector-ref current 1) scope)))
        ((case)
         (unless (and (= (vector-length current) 3)
                      (list? (vector-ref current 2)))
           (assertion-violation 'smt-normalize-term
                                "malformed UPLC case" current))
         (vector 'case
                 (convert (vector-ref current 1) scope)
                 (map (lambda (branch) (convert branch scope))
                      (vector-ref current 2))))
        ((constr)
         (unless (and (= (vector-length current) 3)
                      (list? (vector-ref current 2)))
           (assertion-violation 'smt-normalize-term
                                "malformed UPLC constructor" current))
         (vector 'constr (vector-ref current 1)
                 (map (lambda (field) (convert field scope))
                      (vector-ref current 2))))
        ((con)
         (unless (= (vector-length current) 2)
           (assertion-violation 'smt-normalize-term
                                "malformed UPLC constant term" current))
         (let ((constant (vector-ref current 1)))
           (vector 'con
                   (if (exact-const? constant)
                       constant
                       (begin
                         ;; Elaboration must not erase malformed source type
                         ;; syntax and thereby launder it into valid exact IR.
                         (unless (uplc-constant-valid? constant)
                           (assertion-violation
                            'smt-normalize-term
                            "invalid conventional UPLC constant" constant))
                         (constant-adapter constant))))))
        ((builtin uerror) current)
        (else
         (assertion-violation 'smt-normalize-term
                              "unknown UPLC term node" current))))
    (convert term '()))

  (define (normalize-term-with-constant-adapter term constant-adapter)
    (guard (condition (else #f))
      (and (compiler-datum-acyclic? term)
           (let ((lowered
                  (mixed-name->debruijn term constant-adapter)))
             (and (uplc-term-valid? lowered) lowered)))))

  ;; Keep source-specific entry points for API compatibility and so each
  ;; frontend can perform its own validation.  Both preserve the same UPLC
  ;; BuiltinType-directed constant semantics.
  (define (smt-normalize-text-term term)
    (normalize-term-with-constant-adapter
     term exact-constant-from-text-uplc))
  (define (smt-normalize-flat-term term)
    (normalize-term-with-constant-adapter
     term exact-constant-from-flat-uplc))

  ;; Flat-decoded terms should use `smt-normalize-flat-term` or one of the
  ;; `smt-compile-flat-*` conveniences below, even though constant semantics
  ;; are now intentionally identical at both boundaries.
  (define smt-normalize-term smt-normalize-text-term)

  (define (normalize-assertion-with-constant-adapter
           assertion constant-adapter)
    (and (uplc-assertion? assertion)
         (exact-nonnegative-integer? (uplc-assertion-fuel assertion))
         (uplc-expectation? (uplc-assertion-expectation assertion))
         (let ((term
                (normalize-term-with-constant-adapter
                 (uplc-assertion-term assertion) constant-adapter)))
           (and term
                (make-uplc-assertion
                 (uplc-assertion-fuel assertion) term
                 (uplc-assertion-expectation assertion))))))

  (define (smt-normalize-assertion assertion)
    (normalize-assertion-with-constant-adapter
     assertion exact-constant-from-text-uplc))
  (define (smt-normalize-flat-assertion assertion)
    (normalize-assertion-with-constant-adapter
     assertion exact-constant-from-flat-uplc))

  (define (normalize-assertions assertions constant-adapter)
    (and (list? assertions)
         (let loop ((remaining assertions) (result '()))
           (if (null? remaining) (reverse result)
               (let ((assertion
                      (normalize-assertion-with-constant-adapter
                       (car remaining) constant-adapter)))
                 (and assertion
                      (loop (cdr remaining) (cons assertion result))))))))

  (define (normalize-target target constant-adapter)
    (and (query-target? target)
         (case (vector-ref target 0)
           ((source) query-target-source)
           ((applied)
            (let ((base
                   (normalize-target
                    (vector-ref target 1) constant-adapter)))
              (and base
                   (let loop ((remaining (vector-ref target 2))
                              (arguments '()))
                     (if (null? remaining)
                         (query-target-applied base (reverse arguments))
                         (let ((argument
                                (normalize-term-with-constant-adapter
                                 (car remaining) constant-adapter)))
                           (and argument
                                (loop (cdr remaining)
                                      (cons argument arguments)))))))))
           ((consumed)
            (let ((consumer
                   (normalize-term-with-constant-adapter
                    (vector-ref target 1) constant-adapter))
                  (base
                   (normalize-target
                    (vector-ref target 2) constant-adapter)))
              (and consumer base (query-target-consumed consumer base))))
           (else #f))))

  (define (normalize-query-with-constant-adapter query constant-adapter)
    (and
     (uplc-query? query)
     (uplc-expectation? (uplc-query-expectation query))
     (let* ((source (uplc-query-source query))
            (term (and (asserted-term? source)
                       (normalize-term-with-constant-adapter
                        (asserted-term-term source) constant-adapter)))
            (assertions
             (and term
                  (normalize-assertions
                   (asserted-term-assertions source) constant-adapter)))
            (target (and assertions
                         (normalize-target
                          (uplc-query-target-plan query)
                          constant-adapter))))
       (and target
            (make-uplc-query
             (make-asserted-term term assertions) target
             (uplc-query-expectation query))))))

  (define (smt-normalize-query query)
    (normalize-query-with-constant-adapter
     query exact-constant-from-text-uplc))
  (define (smt-normalize-flat-query query)
    (normalize-query-with-constant-adapter
     query exact-constant-from-flat-uplc))

  (define (smt-compile expectation fuel declarations term)
    (let ((lowered (smt-normalize-term term)))
      (and lowered (compile-checked expectation fuel declarations lowered))))
  (define (smt-compile-succeeds fuel declarations term)
    (smt-compile expectation-succeeds fuel declarations term))
  (define (smt-compile-bool-true fuel declarations term)
    (smt-compile (expectation-bool #t) fuel declarations term))
  (define (smt-compile-bool-equal fuel declarations term expected)
    (smt-compile (expectation-bool expected) fuel declarations term))
  (define (smt-compile-int-equal fuel declarations term expected)
    (smt-compile (expectation-int expected) fuel declarations term))
  (define (smt-compile-error fuel declarations term)
    (smt-compile expectation-error fuel declarations term))

  (define (smt-compile-flat expectation fuel declarations term)
    (let ((lowered (smt-normalize-flat-term term)))
      (and lowered (compile-checked expectation fuel declarations lowered))))
  (define (smt-compile-flat-succeeds fuel declarations term)
    (smt-compile-flat expectation-succeeds fuel declarations term))
  (define (smt-compile-flat-bool-true fuel declarations term)
    (smt-compile-flat (expectation-bool #t) fuel declarations term))
  (define (smt-compile-flat-bool-equal fuel declarations term expected)
    (smt-compile-flat
     (expectation-bool expected) fuel declarations term))
  (define (smt-compile-flat-int-equal fuel declarations term expected)
    (smt-compile-flat
     (expectation-int expected) fuel declarations term))
  (define (smt-compile-flat-error fuel declarations term)
    (smt-compile-flat expectation-error fuel declarations term))
  (define (smt-compile-query fuel declarations query)
    (let ((normalized (smt-normalize-query query)))
      (and normalized
           (compile-uplc-query-checked fuel declarations normalized))))
  (define (smt-compile-flat-query fuel declarations query)
    (let ((normalized (smt-normalize-flat-query query)))
      (and normalized
           (compile-uplc-query-checked fuel declarations normalized))))

  ;; The facade accepts the same named/mixed query representation as
  ;; `smt-compile-query`.  The lower-level `(plutuss smt solver)` library uses
  ;; the distinct name `solve-uplc-query-checked` for already-de-Bruijn input.
  (define (solve-uplc-query fuel declarations query)
    (let ((compiled (smt-compile-query fuel declarations query)))
      (and compiled (solve-compiled-query compiled))))
  (define (solve-flat-uplc-query fuel declarations query)
    (let ((compiled (smt-compile-flat-query fuel declarations query)))
      (and compiled (solve-compiled-query compiled))))
)
