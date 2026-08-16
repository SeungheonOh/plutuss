;;; Observable CEK queries, source UPLC assertions, and canonical SMT scripts.
;;;
;;; This is the executable port of Moist.SMT.UPLC.Query.  Assertions remain
;;; ordinary UPLC terms evaluated by the same symbolic evaluator as the target;
;;; callers cannot smuggle an unrelated raw SMT predicate across this layer.
(library (plutuss smt compiler query)
  (export
   ;; observable result expectations
   expectation-succeeds expectation-error
   expectation-bool expectation-int expectation-kind expectation-not-kind
   uplc-expectation? expectation-tag expectation-value
   expectation-condition ok-condition ok-bool-true-condition
   ok-bool-equal-condition ok-int-equal-condition error-condition
   unresolved-condition kind-condition
   ;; independently fueled source assertions
   make-uplc-assertion uplc-assertion? uplc-assertion-fuel
   uplc-assertion-term uplc-assertion-expectation
   assertion-expecting assertion-succeeds assertion-returns-bool
   assertion-returns-int assertion-errors assertion-applied-with
   assertion-applied assertion-result-satisfies
   assertion-result-satisfies-with assertion-on-parameter
   assertion-on-parameter-with assertion-on-parameters
   assertion-on-parameters-with assertion-result-and-parameters-satisfy
   assertion-result-and-parameters-satisfy-with
   parameter-index-accepted? parameter-indices-accepted?
   assertion-on-parameter-checked assertion-on-parameters-checked
   uplc-assertion-condition uplc-assertion-conditions
   ;; source-attached metadata and source-rooted query plans
   make-asserted-term asserted-term? asserted-term-term
   asserted-term-assertions asserted-term-of asserted-term-erase
   asserted-term-asserting asserted-term-asserting-all
   query-target-source query-target-applied query-target-consumed
   query-target? resolve-query-target
   make-uplc-query uplc-query? uplc-query-source uplc-query-target-plan
   uplc-query-expectation uplc-query-target uplc-query-erase
   asserted-term-expecting asserted-term-succeeds
   asserted-term-returns-bool asserted-term-returns-int asserted-term-errors
   asserted-term-applied-with asserted-term-applied
   declaration-arguments asserted-term-applied-to-declarations-with
   asserted-term-applied-to-declarations
   asserted-term-result-satisfies-with asserted-term-result-satisfies
   asserted-term-applied-result-satisfies-with
   asserted-term-applied-result-satisfies
   uplc-query-of-term uplc-query-with-expectation
   uplc-query-apply-arguments uplc-query-consume-result
   uplc-query-asserting uplc-query-asserting-all
   ;; canonical logical/script assembly
   assertion-conjunction grouped-assertions grouped-assertion-commands
   z3-query-tactic-form script-with-tactic script-with
   script-with-full-prelude script-with-simplified
   script-for-assertions-satisfiable script-for
   script-for-with-assertions scripts-for-with-assertions
   script-for-unresolved-with-assertions
   scripts-for-unresolved-with-assertions
   make-assertion-query-scripts assertion-query-scripts?
   assertion-query-satisfiability assertion-query-target)
  (import (chezscheme)
          (plutuss smt syntax)
          (plutuss smt compiler value)
          (plutuss smt compiler declarations)
          (plutuss smt compiler evaluation)
          (plutuss smt compiler prelude))

  ;;; ---- Observable CEK result expectations -----------------------------

  (define expectation-succeeds (immutable-vector 'succeeds))
  (define expectation-error (immutable-vector 'error))
  (define observable-kinds
    '(integer bool bytestring string unit data list data-list pair-data-list
      pair pair-data array constructor any))
  (define (exact-integer? value)
    (and (integer? value) (exact? value)))
  (define (expectation-bool expected)
    (unless (boolean? expected)
      (assertion-violation 'expectation-bool "expected a Boolean" expected))
    (immutable-vector 'bool-eq expected))
  (define (expectation-int expected)
    (unless (exact-integer? expected)
      (assertion-violation 'expectation-int
                           "expected an exact integer" expected))
    (immutable-vector 'int-eq expected))
  (define (checked-observable-kind kind who)
    (unless (and (symbol? kind) (memq kind observable-kinds))
      (assertion-violation who "unknown observable CEK kind" kind))
    kind)
  (define (expectation-kind kind)
    (immutable-vector 'kind
                      (checked-observable-kind kind 'expectation-kind)))
  (define (expectation-not-kind kind)
    (immutable-vector 'not-kind
                      (checked-observable-kind kind 'expectation-not-kind)))

  (define (uplc-expectation? expectation)
    (and (vector? expectation)
         (> (vector-length expectation) 0)
         (case (vector-ref expectation 0)
           ((succeeds error)
            (= (vector-length expectation) 1))
           ((bool-eq)
            (and (= (vector-length expectation) 2)
                 (boolean? (vector-ref expectation 1))))
           ((int-eq)
            (and (= (vector-length expectation) 2)
                 (exact-integer? (vector-ref expectation 1))))
           ((kind not-kind)
            (and (= (vector-length expectation) 2)
                 (symbol? (vector-ref expectation 1))
                 (memq (vector-ref expectation 1) observable-kinds)
                 #t))
           (else #f))))

  (define (expectation-tag expectation)
    (unless (uplc-expectation? expectation)
      (assertion-violation 'expectation-tag
                           "invalid UPLC result expectation" expectation))
    (vector-ref expectation 0))

  (define (expectation-value expectation)
    (and (> (vector-length expectation) 1) (vector-ref expectation 1)))

  (define (filter-map procedure values)
    (let loop ((remaining values) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((mapped (procedure (car remaining))))
            (loop (cdr remaining)
                  (if mapped (cons mapped result) result))))))

  (define (ok-condition outcomes)
    (smt-any
     (filter-map
      (lambda (outcome)
        (and (eq? (outcome-tag outcome) 'ok) (outcome-path outcome)))
      outcomes)))

  (define (ok-bool-true-condition outcomes)
    (smt-any
     (filter-map
      (lambda (outcome)
        (and
         (eq? (outcome-tag outcome) 'ok)
         (let ((projected (project-bool (outcome-value outcome))))
           (smt-all
            (list (outcome-path outcome)
                  (projection-guard projected)
                  (projection-value projected))))))
      outcomes)))

  (define (ok-bool-equal-condition outcomes expected)
    (if expected
        (ok-bool-true-condition outcomes)
        (smt-any
         (filter-map
          (lambda (outcome)
            (and
             (eq? (outcome-tag outcome) 'ok)
             (let ((projected (project-bool (outcome-value outcome))))
               (smt-all
                (list (outcome-path outcome)
                      (projection-guard projected)
                      (smt-not (projection-value projected)))))))
          outcomes))))

  (define (ok-int-equal-condition outcomes expected-expression)
    (smt-any
     (filter-map
      (lambda (outcome)
        (and
         (eq? (outcome-tag outcome) 'ok)
         (let ((projected (project-integer (outcome-value outcome))))
           (smt-all
            (list (outcome-path outcome)
                  (projection-guard projected)
                  (smt-eq (projection-value projected)
                          expected-expression))))))
      outcomes)))

  (define (error-condition outcomes)
    (smt-any
     (filter-map
      (lambda (outcome)
        (and (eq? (outcome-tag outcome) 'error) (outcome-path outcome)))
      outcomes)))

  (define (unresolved-condition outcomes)
    (smt-any
     (filter-map
      (lambda (outcome)
        (and (eq? (outcome-tag outcome) 'timeout) (outcome-path outcome)))
      outcomes)))

  (define (constructor-value-guard value)
    (case (sym-value-tag value)
      ((constructor) smt-true)
      ((dynamic runtime)
       ;; Match Lean's `SExpr.isCtor "VConstr"`: SMT-LIB datatype testers
       ;; use the indexed `(_ is VConstr)` head, not an undeclared
       ;; `is-VConstr` function symbol.
       (smt-is-ctor "VConstr" (vector-ref value 1)))
      (else smt-false)))

  (define (first-order-value-guard value)
    (if (eq? (sym-value-tag value) 'runtime)
        (smt-app "val_valid" (list (vector-ref value 1)))
        (if (encode-symbolic-value value) smt-true smt-false)))

  (define (value-kind-guard value kind)
    (case kind
      ((integer) (projection-guard (project-integer value)))
      ((bool) (projection-guard (project-bool value)))
      ((bytestring) (projection-guard (project-bytes value)))
      ((string) (projection-guard (project-string value)))
      ((unit) (unit-value-guard value))
      ((data) (projection-guard (project-data value)))
      ((list) (projection-guard (project-constant-list value)))
      ((data-list) (projection-guard (project-data-list value)))
      ((pair-data-list) (projection-guard (project-pair-data-list value)))
      ((pair) (projection-guard (project-pair value)))
      ((pair-data) (projection-guard (project-pair-data value)))
      ((array) (projection-guard (project-array value)))
      ((constructor) (constructor-value-guard value))
      ((any) (first-order-value-guard value))
      (else
       (assertion-violation 'value-kind-guard
                            "unknown observable CEK kind" kind))))

  (define (kind-condition outcomes kind expected?)
    (checked-observable-kind kind 'kind-condition)
    (smt-any
     (filter-map
      (lambda (outcome)
        (and
         (eq? (outcome-tag outcome) 'ok)
         (smt-all
          (list
           (outcome-path outcome)
           (let* ((value (outcome-value outcome))
                  ;; Public kinds classify recursively encodable first-order
                  ;; CEK values, not just an outer constructor tag.  Thus a
                  ;; constructor or pair containing a closure does not match.
                  (guard
                   (smt-and
                    (first-order-value-guard value)
                    (value-kind-guard value kind))))
             ;; The negative form is the genuine complement over all
             ;; successful values, including higher-order results.
             (if expected? guard (smt-not guard)))))))
      outcomes)))

  (define (expectation-condition expectation outcomes)
    (case (expectation-tag expectation)
      ((succeeds) (ok-condition outcomes))
      ((bool-eq)
       (ok-bool-equal-condition outcomes (expectation-value expectation)))
      ((int-eq)
       (ok-int-equal-condition outcomes
                               (smt-int (expectation-value expectation))))
      ((error) (error-condition outcomes))
      ((kind) (kind-condition outcomes (expectation-value expectation) #t))
      ((not-kind)
       (kind-condition outcomes (expectation-value expectation) #f))))

  ;;; ---- UPLC assertions -------------------------------------------------

  (define-record-type
    (uplc-assertion make-uplc-assertion uplc-assertion?)
    (fields
     (immutable fuel uplc-assertion-fuel)
     (immutable term uplc-assertion-term)
     (immutable expectation uplc-assertion-expectation)))

  (define (assertion-expecting fuel expectation term)
    (unless (and (exact-integer? fuel) (>= fuel 0))
      (assertion-violation 'assertion-expecting
                           "fuel must be a nonnegative exact integer" fuel))
    (unless (uplc-expectation? expectation)
      (assertion-violation 'assertion-expecting
                           "invalid expectation" expectation))
    (make-uplc-assertion fuel term expectation))

  (define (assertion-succeeds fuel term)
    (assertion-expecting fuel expectation-succeeds term))
  (define (assertion-returns-bool fuel expected term)
    (assertion-expecting fuel (expectation-bool expected) term))
  (define (assertion-returns-int fuel expected term)
    (assertion-expecting fuel (expectation-int expected) term))
  (define (assertion-errors fuel term)
    (assertion-expecting fuel expectation-error term))

  (define (apply-terms function arguments)
    (fold-left (lambda (result argument) (vector 'app result argument))
               function arguments))

  (define (assertion-applied-with fuel expectation predicate arguments)
    (assertion-expecting fuel expectation
                         (apply-terms predicate arguments)))
  (define (assertion-applied fuel predicate arguments)
    (assertion-applied-with fuel (expectation-bool #t)
                            predicate arguments))
  (define (assertion-result-satisfies fuel term predicate)
    (assertion-applied fuel predicate (list term)))
  (define (assertion-result-satisfies-with fuel expectation term predicate)
    (assertion-applied-with fuel expectation predicate (list term)))
  (define (assertion-on-parameter fuel predicate parameter-index)
    (assertion-applied fuel predicate (list (vector 'var parameter-index))))
  (define (assertion-on-parameter-with fuel expectation predicate
                                       parameter-index)
    (assertion-applied-with
     fuel expectation predicate (list (vector 'var parameter-index))))
  (define (assertion-on-parameters fuel predicate parameter-indices)
    (assertion-applied
     fuel predicate
     (map (lambda (index) (vector 'var index)) parameter-indices)))
  (define (assertion-on-parameters-with fuel expectation predicate
                                        parameter-indices)
    (assertion-applied-with
     fuel expectation predicate
     (map (lambda (index) (vector 'var index)) parameter-indices)))
  (define (assertion-result-and-parameters-satisfy
           fuel term predicate parameter-indices)
    (assertion-applied
     fuel predicate
     (cons term (map (lambda (index) (vector 'var index))
                     parameter-indices))))
  (define (assertion-result-and-parameters-satisfy-with
           fuel expectation term predicate parameter-indices)
    (assertion-applied-with
     fuel expectation predicate
     (cons term (map (lambda (index) (vector 'var index))
                     parameter-indices))))

  (define (parameter-index-accepted? declarations index)
    (and (list? declarations)
         (exact-integer? index) (> index 0)
         (<= index (length declarations))))
  (define (parameter-indices-accepted? declarations indices)
    (and (list? declarations) (list? indices)
         (for-all (lambda (index)
                    (parameter-index-accepted? declarations index))
                  indices)))
  (define (assertion-on-parameter-checked declarations fuel expectation
                                          predicate parameter-index)
    (and (parameter-index-accepted? declarations parameter-index)
         (assertion-on-parameter-with
          fuel expectation predicate parameter-index)))
  (define (assertion-on-parameters-checked declarations fuel expectation
                                           predicate parameter-indices)
    (and (parameter-indices-accepted? declarations parameter-indices)
         (assertion-on-parameters-with
          fuel expectation predicate parameter-indices)))

  (define (uplc-assertion-condition declarations assertion)
    (expectation-condition
     (uplc-assertion-expectation assertion)
     (symbolic-evaluate
      (uplc-assertion-fuel assertion)
      (declarations->environment declarations)
      (uplc-assertion-term assertion))))

  (define (uplc-assertion-conditions declarations assertions)
    (map (lambda (assertion)
           (uplc-assertion-condition declarations assertion))
         assertions))

  ;;; ---- Source metadata and rooted query plans -------------------------

  (define-record-type
    (asserted-term make-asserted-term asserted-term?)
    (fields
     (immutable term asserted-term-term)
     (immutable assertions asserted-term-assertions)))

  (define (asserted-term-of term) (make-asserted-term term '()))
  (define (asserted-term-erase source) (asserted-term-term source))
  (define (asserted-term-asserting source assertion)
    (make-asserted-term
     (asserted-term-term source)
     (append (asserted-term-assertions source) (list assertion))))
  (define (asserted-term-asserting-all source assertions)
    (make-asserted-term
     (asserted-term-term source)
     (append (asserted-term-assertions source) assertions)))

  (define query-target-source (immutable-vector 'source))
  (define (query-target-applied target arguments)
    (immutable-vector 'applied target arguments))
  (define (query-target-consumed consumer target)
    (immutable-vector 'consumed consumer target))

  (define (acyclic-pair/vector-datum? root)
    (call/cc
     (lambda (reject)
       (let ((states (make-eq-hashtable)))
         (let loop ((work (list (vector 'enter root))))
           (if (null? work) #t
               (let* ((item (car work))
                      (kind (vector-ref item 0))
                      (datum (vector-ref item 1))
                      (rest (cdr work)))
                 (if (not (or (pair? datum) (vector? datum)))
                     (loop rest)
                     (case kind
                       ((finish)
                        (hashtable-set! states datum 'done)
                        (loop rest))
                       ((enter)
                        (case (hashtable-ref states datum #f)
                          ((visiting) (reject #f))
                          ((done) (loop rest))
                          (else
                           (hashtable-set! states datum 'visiting)
                           (loop
                            (append
                             (map (lambda (child) (vector 'enter child))
                                  (if (pair? datum)
                                      (list (car datum) (cdr datum))
                                      (vector->list datum)))
                             (cons (vector 'finish datum) rest)))))))))))))))

  (define (query-target-shape? target)
    (and (vector? target) (> (vector-length target) 0)
         (case (vector-ref target 0)
           ((source) (= (vector-length target) 1))
           ((applied)
            (and (= (vector-length target) 3)
                 (query-target-shape? (vector-ref target 1))
                 (list? (vector-ref target 2))
                 (for-all (lambda (term)
                            (and (vector? term)
                                 (> (vector-length term) 0)))
                          (vector-ref target 2))))
           ((consumed)
            (and (= (vector-length target) 3)
                 (vector? (vector-ref target 1))
                 (> (vector-length (vector-ref target 1)) 0)
                 (query-target-shape? (vector-ref target 2))))
           (else #f))))

  (define (query-target? target)
    (and (acyclic-pair/vector-datum? target)
         (guard (condition (else #f)) (query-target-shape? target))))

  (define (resolve-query-target source-term target)
    (unless (query-target? target)
      (assertion-violation 'resolve-query-target
                           "invalid or cyclic source-rooted target" target))
    (let resolve ((current target))
      (case (vector-ref current 0)
        ((source) source-term)
        ((applied)
         (apply-terms
          (resolve (vector-ref current 1)) (vector-ref current 2)))
        ((consumed)
         (vector 'app (vector-ref current 1)
                 (resolve (vector-ref current 2)))))))

  (define-record-type
    (uplc-query make-uplc-query uplc-query?)
    (fields
     (immutable source uplc-query-source)
     (immutable target-plan uplc-query-target-plan)
     (immutable expectation uplc-query-expectation)))

  (define (uplc-query-target query)
    (resolve-query-target
     (asserted-term-term (uplc-query-source query))
     (uplc-query-target-plan query)))
  (define (uplc-query-erase query)
    (asserted-term-term (uplc-query-source query)))

  (define (asserted-term-expecting source expectation)
    (make-uplc-query source query-target-source expectation))
  (define (asserted-term-succeeds source)
    (asserted-term-expecting source expectation-succeeds))
  (define (asserted-term-returns-bool source expected)
    (asserted-term-expecting source (expectation-bool expected)))
  (define (asserted-term-returns-int source expected)
    (asserted-term-expecting source (expectation-int expected)))
  (define (asserted-term-errors source)
    (asserted-term-expecting source expectation-error))
  (define (asserted-term-applied-with source expectation arguments)
    (make-uplc-query source
                     (query-target-applied query-target-source arguments)
                     expectation))
  (define (asserted-term-applied source arguments)
    (asserted-term-applied-with source expectation-succeeds arguments))

  (define (declaration-arguments declarations)
    (let loop ((index 1) (remaining declarations))
      (if (null? remaining) '()
          (cons (vector 'var index)
                (loop (+ index 1) (cdr remaining))))))

  (define (asserted-term-applied-to-declarations-with
           source expectation declarations)
    (asserted-term-applied-with
     source expectation (declaration-arguments declarations)))
  (define (asserted-term-applied-to-declarations source declarations)
    (asserted-term-applied-to-declarations-with
     source expectation-succeeds declarations))
  (define (asserted-term-result-satisfies-with source expectation predicate)
    (make-uplc-query source
                     (query-target-consumed predicate query-target-source)
                     expectation))
  (define (asserted-term-result-satisfies source predicate)
    (asserted-term-result-satisfies-with
     source (expectation-bool #t) predicate))
  (define (asserted-term-applied-result-satisfies-with
           source expectation arguments predicate)
    (make-uplc-query
     source
     (query-target-consumed
      predicate (query-target-applied query-target-source arguments))
     expectation))
  (define (asserted-term-applied-result-satisfies source arguments predicate)
    (asserted-term-applied-result-satisfies-with
     source (expectation-bool #t) arguments predicate))

  (define uplc-query-of-term
    (case-lambda
      ((term) (asserted-term-succeeds (asserted-term-of term)))
      ((term expectation)
       (asserted-term-expecting (asserted-term-of term) expectation))))
  (define (uplc-query-with-expectation query expectation)
    (make-uplc-query (uplc-query-source query)
                     (uplc-query-target-plan query) expectation))
  (define (uplc-query-apply-arguments query arguments)
    (make-uplc-query
     (uplc-query-source query)
     (query-target-applied (uplc-query-target-plan query) arguments)
     (uplc-query-expectation query)))
  (define (uplc-query-consume-result query consumer)
    (make-uplc-query
     (uplc-query-source query)
     (query-target-consumed consumer (uplc-query-target-plan query))
     (uplc-query-expectation query)))
  (define (uplc-query-asserting query assertion)
    (make-uplc-query
     (asserted-term-asserting (uplc-query-source query) assertion)
     (uplc-query-target-plan query) (uplc-query-expectation query)))
  (define (uplc-query-asserting-all query assertions)
    (make-uplc-query
     (asserted-term-asserting-all (uplc-query-source query) assertions)
     (uplc-query-target-plan query) (uplc-query-expectation query)))

  ;;; ---- Canonical scripts ----------------------------------------------

  (define (assertion-conjunction assertions)
    (if (null? assertions)
        smt-true
        (smt-and (car assertions)
                 (assertion-conjunction (cdr assertions)))))

  (define (grouped-assertions assertions)
    (cond ((null? assertions) '())
          ((null? (cdr assertions)) assertions)
          (else (list (assertion-conjunction assertions)))))

  (define (grouped-assertion-commands assertions)
    (map smt-assert (grouped-assertions assertions)))

  (define-record-type
    (compiled-assertion-set make-compiled-assertion-set
                            compiled-assertion-set?)
    (fields
     (immutable conditions compiled-assertion-set-conditions)
     (immutable definitions compiled-assertion-set-definitions)
     (immutable next-prefix compiled-assertion-set-next-prefix)))

  ;; Recursion is deliberately reduced by the ordinary fueled symbolic
  ;; evaluator.  The resulting query contains the fully unrolled UPLC outcome
  ;; expression and no generated recursive function definitions.
  (define (evaluate/automatic prefix fuel environment term)
    (make-automatic-evaluation
     (call-with-smt-expression-sharing
      (lambda () (symbolic-evaluate fuel environment term)))
     '() #f))

  (define (compile-assertions/automatic declarations assertions start-prefix)
    (let ((environment (declarations->environment declarations)))
      (let loop ((remaining assertions) (prefix start-prefix)
                 (conditions '()) (definitions '()))
        (if (null? remaining)
            (make-compiled-assertion-set
             (reverse conditions) definitions prefix)
            (let* ((assertion (car remaining))
                   (evaluation
                    (evaluate/automatic
                     prefix
                     (uplc-assertion-fuel assertion)
                     environment
                     (uplc-assertion-term assertion))))
              (loop
               (cdr remaining) (+ prefix 1)
               (cons
                (expectation-condition
                 (uplc-assertion-expectation assertion)
                 (automatic-evaluation-outcomes evaluation))
                conditions)
               (append definitions
                       (automatic-evaluation-definitions evaluation))))))))

  (define (generated-definition-bodies definitions)
    (apply append
           (map (lambda (definition)
                  (case (smt-command-tag definition)
                    ((define-fun) (list (vector-ref definition 4)))
                    ((define-funs-rec)
                     (smt-command-recursive-bodies definition))
                    (else '())))
                definitions)))

  (define (declaration-prelude-expressions declarations)
    ;; Declarations with no domain assumptions still require their SMT sort
    ;; declarations.  Seed demand analysis from the semantic sort so a query
    ;; such as `(declare-const x Data) (assert false)` cannot omit the Data
    ;; datatype prelude merely because the assertion never inspects x.
    (filter-map
     (lambda (declaration)
       (case (declaration-semantic-sort
              (symbolic-declaration-sort declaration))
         ((bytes) (smt-sym "(as seq.empty Bytes)"))
         ((string) (smt-sym "(as seq.empty UString)"))
         ((data) (smt-data-lit '(I 0)))
         ((data-list) (smt-data-list-lit '()))
         ((data-pair-list) (smt-data-pair-list-lit '()))
         ((val) (smt-app "VUnit" '()))
         (else #f)))
     declarations))

  ;; This is syntax, not an opaque renderer fragment.
  (define (fresh-z3-query-tactic-form)
    (list 'or-else
          (list 'try-for
                (list 'then 'simplify 'propagate-values 'smt)
                1000)
          (list 'par-or
                (list 'then 'simplify 'ctx-solver-simplify 'smt)
                'smt)))
  ;; The tactic contains pairs, which Chez permits callers to mutate.  Make
  ;; every identifier reference produce a fresh structural S-expression so
  ;; an imported API value cannot affect a later compiler run.
  (define-syntax z3-query-tactic-form
    (identifier-syntax (fresh-z3-query-tactic-form)))

  (define (script-with-tactic-and-definitions
           tactic-form declarations definitions assertions)
    (let (;; Generated bodies are definitions, not assertions, but their
          ;; builtin/projection vocabulary must participate in structural
          ;; prelude slicing.
          (prelude-expressions
           (append
            (declaration-prelude-expressions declarations)
            (apply append
                   (map symbolic-declaration-assumptions declarations))
            (grouped-assertions assertions)
            (generated-definition-bodies definitions))))
      (make-smt-command-script
       (append
        (compiler-prelude-commands-for-assertions prelude-expressions)
        (declaration-commands declarations)
        definitions
        (declaration-assumption-commands declarations)
        (grouped-assertion-commands assertions)
        (list (smt-check-sat-using tactic-form) smt-get-model)))))

  (define (script-with-tactic tactic-form declarations assertions)
    (script-with-tactic-and-definitions
     tactic-form declarations '() assertions))

  (define (script-with-definitions declarations definitions assertions)
    (script-with-tactic-and-definitions
     z3-query-tactic-form declarations definitions assertions))

  (define (script-with declarations assertions)
    (script-with-tactic z3-query-tactic-form declarations assertions))

  (define (script-with-full-prelude declarations assertions)
    (make-smt-command-script
     (append compiler-full-prelude-commands
             (declaration-commands declarations)
             (declaration-assumption-commands declarations)
             (map smt-assert assertions)
             (list (smt-check-sat-using z3-query-tactic-form)
                   smt-get-model))))

  (define (script-with-simplified declarations assertions)
    (script-with declarations (map smt-simplify-bool assertions)))

  (define (script-for-assertions-satisfiable declarations assertions)
    (let ((compiled
           (compile-assertions/automatic declarations assertions 0)))
      (script-with-definitions
       declarations
       (compiled-assertion-set-definitions compiled)
       (compiled-assertion-set-conditions compiled))))

  (define (script-for expectation fuel declarations term)
    (let ((evaluation
           (evaluate/automatic
            0 fuel (declarations->environment declarations) term)))
      (script-with-definitions
       declarations
       (automatic-evaluation-definitions evaluation)
       (list
        (expectation-condition
         expectation (automatic-evaluation-outcomes evaluation))))))

  (define (script-for-with-assertions expectation fuel declarations
                                      assertions term)
    (let* ((compiled
            (compile-assertions/automatic declarations assertions 0))
           (target
            (evaluate/automatic
             (compiled-assertion-set-next-prefix compiled)
             fuel (declarations->environment declarations) term)))
      (script-with-definitions
       declarations
       (append (compiled-assertion-set-definitions compiled)
               (automatic-evaluation-definitions target))
       (append
        (compiled-assertion-set-conditions compiled)
        (list
         (expectation-condition
          expectation (automatic-evaluation-outcomes target)))))))

  ;; Internal fail-closed diagnostic, deliberately outside
  ;; `uplc-expectation?`.  A satisfying condition means only that symbolic
  ;; compilation did not resolve a path; it is never exposed as a CEK result
  ;; observation or accepted inside a source UPLC assertion.
  (define (script-for-unresolved-with-assertions fuel declarations assertions
                                                 term)
    (let* ((compiled
            (compile-assertions/automatic declarations assertions 0))
           (target
            (evaluate/automatic
             (compiled-assertion-set-next-prefix compiled)
             fuel (declarations->environment declarations) term)))
      (script-with-definitions
       declarations
       (append (compiled-assertion-set-definitions compiled)
               (automatic-evaluation-definitions target))
       (append
        (compiled-assertion-set-conditions compiled)
        (list
         (unresolved-condition
          (automatic-evaluation-outcomes target)))))))

  (define-record-type
    (assertion-query-scripts make-assertion-query-scripts
                             assertion-query-scripts?)
    (fields
     (immutable satisfiability assertion-query-satisfiability)
     (immutable target assertion-query-target)))

  (define (scripts-for-with-assertions expectation fuel declarations
                                       assertions term)
    (let* ((compiled
            (compile-assertions/automatic declarations assertions 0))
           (target
            (evaluate/automatic
             (compiled-assertion-set-next-prefix compiled)
             fuel (declarations->environment declarations) term))
           (assertion-conditions
            (compiled-assertion-set-conditions compiled))
           (assertion-definitions
            (compiled-assertion-set-definitions compiled))
           (all-definitions
            (append assertion-definitions
                    (automatic-evaluation-definitions target))))
      (make-assertion-query-scripts
       (script-with-definitions
        declarations assertion-definitions assertion-conditions)
       (script-with-definitions
        declarations
        all-definitions
        (append assertion-conditions
                (list (expectation-condition
                       expectation
                       (automatic-evaluation-outcomes target))))))))

  (define (scripts-for-unresolved-with-assertions fuel declarations assertions
                                                  term)
    (let* ((compiled
            (compile-assertions/automatic declarations assertions 0))
           (target
            (evaluate/automatic
             (compiled-assertion-set-next-prefix compiled)
             fuel (declarations->environment declarations) term))
           (assertion-conditions
            (compiled-assertion-set-conditions compiled))
           (assertion-definitions
            (compiled-assertion-set-definitions compiled))
           (all-definitions
            (append assertion-definitions
                    (automatic-evaluation-definitions target))))
      (make-assertion-query-scripts
       (script-with-definitions
        declarations assertion-definitions assertion-conditions)
       (script-with-definitions
        declarations
        all-definitions
        (append assertion-conditions
                (list
                 (unresolved-condition
                  (automatic-evaluation-outcomes target))))))))
)
