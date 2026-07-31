#!/usr/bin/env chez --script
(import (chezscheme)
        (plutuss)
        (only (plutuss refine core) make-refinement-predicate))

(z3-command "z3 -T:30 -smt2 -in")

(define checks 0)

(define (check name condition)
  (set! checks (+ checks 1))
  (unless condition
    (error 'workflow-z3 name)))

(define (rejected? thunk)
  (guard (condition (else #t))
    (thunk)
    #f))

(define (field name fields)
  (let ((entry (assq name fields)))
    (and entry (cadr entry))))

(define (contains-symbol? datum target)
  (cond
   ((symbol? datum) (eq? datum target))
   ((pair? datum)
    (or (contains-symbol? (car datum) target)
        (contains-symbol? (cdr datum) target)))
   ((vector? datum)
    (exists
     (lambda (item) (contains-symbol? item target))
     (vector->list datum)))
   (else #f)))

(define (opaque-record? value)
  (guard (condition (else #t))
    (record-rtd value)
    #f))

(define-uplc-syntax (bool-and left right)
  (force
   [[[(force (builtin ifThenElse)) left]
     (delay right)]
    (delay (con bool #f))]))

(define-uplc-syntax (bool-not value)
  (force
   [[[(force (builtin ifThenElse)) value]
     (delay (con bool #f))]
    (delay (con bool #t))]))

(define-uplc-syntax (bool-equal left right)
  (force
   [[[(force (builtin ifThenElse)) left]
     (delay right)]
    (delay (bool-not right))]))

(define-uplc-syntax
    (authorized-batch approvals threshold batch-size max-batch)
  (bool-and
   [[(builtin lessThanEqualsInteger) threshold] approvals]
   [[(builtin lessThanEqualsInteger) batch-size] max-batch]))

(define-refinement (non-negative? (x integer))
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanInteger) x (con integer 0)]]
     (delay (con bool #f))]
    (delay (con bool #t))]))

(define-refinement (positive? (x integer))
  [(builtin lessThanInteger) (con integer 0) x])

(define-refinement (same? (x integer) (y integer))
  [(builtin equalsInteger) x y])

(define-refinement
    (authorization-decision?
     (decision bool)
     (approvals integer)
     (threshold integer)
     (batch-size integer)
     (max-batch integer))
  (bool-equal
   decision
   (authorized-batch approvals threshold batch-size max-batch)))

(define/refined (bounded-identity (x integer))
  #:requires ((non-negative? x) (positive? x))
  #:returns (result integer)
  #:ensures ((same? result x))
  #:total
  x)

(define/refined (bounded-identity-again (x integer))
  #:requires ((non-negative? x) (positive? x))
  #:returns (result integer)
  #:ensures ((same? result x))
  #:total
  x)

(define/refined
    (broken-treasury-batch
     (approvals integer)
     (threshold integer)
     (batch-size integer)
     (max-batch integer))
  #:requires
  ((non-negative? approvals)
   (positive? threshold)
   (non-negative? batch-size)
   (positive? max-batch))
  #:returns (decision bool)
  #:ensures
  ((authorization-decision?
    decision approvals threshold batch-size max-batch))
  #:total
  ;; Intentionally broken: approval is checked, but the batch bound is omitted.
  [[(builtin lessThanEqualsInteger) threshold] approvals])

(define/refined (unsupported-workflow-case (payload bytestring))
  #:requires ()
  #:returns (result bytestring)
  #:ensures ()
  #:total
  [(builtin sha2_256) payload])

(define counts
  (make-refinement-invariant-bundle 'counts (list non-negative?)))
(define limits
  (make-refinement-invariant-bundle 'limits (list positive?)))
(define inputs
  (compose-refinement-invariant-bundles
   'bounded-inputs (list counts limits)))
(define decision
  (make-refinement-invariant-bundle 'identity-decision (list same?)))
(define treasury-decision
  (make-refinement-invariant-bundle
   'treasury-decision (list authorization-decision?)))

(define requires-use
  (make-refinement-invariant-use 'requires inputs))
(define ensures-use
  (make-refinement-invariant-use 'ensures decision))
(define treasury-ensures-use
  (make-refinement-invariant-use 'ensures treasury-decision))

;; Caller order is intentionally reversed.  Stored uses and evidence are
;; canonical by phase while predicate order inside the composed bundle remains
;; the declared counts-then-limits order.
(define first-case
  (make-refinement-case
   'bounded-identity-case bounded-identity
   (list ensures-use requires-use)))
(define second-case
  (make-refinement-case
   'bounded-identity-again-case bounded-identity-again
   (list requires-use ensures-use)))
(define broken-case
  (make-refinement-case
   'broken-treasury-batch-case broken-treasury-batch
   (list requires-use treasury-ensures-use)))
(define invalid-case
  (make-refinement-case
   'unsupported-workflow-case unsupported-workflow-case '()))

(check
 "composed bundle preserves predicate and component order"
 (and
  (equal?
   (map refinement-predicate-name
        (refinement-invariant-bundle-predicates inputs))
   '(non-negative? positive?))
  (equal?
   (map refinement-invariant-bundle-name
        (refinement-invariant-bundle-components inputs))
   '(counts limits))))

(check
 "case use order is canonical"
 (equal?
  (map refinement-invariant-use-phase
       (refinement-case-invariant-uses first-case))
  '(requires ensures)))

(let ((same-name-different-identity
       (make-refinement-predicate
        'non-negative?
        (refinement-predicate-bindings non-negative?)
        (refinement-predicate-term non-negative?))))
  (check
   "bundle construction rejects duplicate and ambiguous identities"
   (and
    (rejected?
     (lambda ()
       (make-refinement-invariant-bundle 'empty '())))
    (rejected?
     (lambda ()
       (make-refinement-invariant-bundle
        'duplicate (list non-negative? non-negative?))))
    (rejected?
     (lambda ()
       (make-refinement-invariant-bundle
        'ambiguous
        (list non-negative? same-name-different-identity))))
    (rejected?
     (lambda ()
       (compose-refinement-invariant-bundles
        'overlap (list counts counts))))
    (rejected?
     (lambda ()
       (compose-refinement-invariant-bundles
        'counts (list counts limits)))))))

(check
 "case and workflow construction reject incomplete structure"
 (and
  (rejected?
   (lambda ()
     (make-refinement-case
      'mislabeled bounded-identity
      (list
       (make-refinement-invariant-use 'requires decision)
       (make-refinement-invariant-use 'ensures inputs)))))
  (rejected?
   (lambda ()
     (make-refinement-workflow 'one-case (list first-case))))))

(let* ((same-name-output
        (make-refinement-invariant-bundle 'counts (list same?)))
       (ambiguous-case-rejected?
        (rejected?
         (lambda ()
           (make-refinement-case
            'ambiguous-bundles bounded-identity
            (list
             requires-use
             (make-refinement-invariant-use
              'ensures same-name-output))))))
       (duplicate-target-case
        (make-refinement-case
         'duplicate-target bounded-identity
         (list requires-use ensures-use))))
  (check
   "case and workflow graphs reject name aliases and duplicate targets"
   (and
    ambiguous-case-rejected?
    (rejected?
     (lambda ()
       (make-refinement-workflow
        'duplicate-definition (list first-case duplicate-target-case)))))))

(let* ((counts-copy
        (make-refinement-invariant-bundle 'counts (list non-negative?)))
       (limits-copy
        (make-refinement-invariant-bundle 'limits (list positive?)))
       (inputs-copy
        (compose-refinement-invariant-bundles
         'bounded-inputs (list counts-copy limits-copy)))
       (decision-copy
        (make-refinement-invariant-bundle 'identity-decision (list same?)))
       (aliased-case
        (make-refinement-case
         'aliased-graph bounded-identity-again
         (list
          (make-refinement-invariant-use 'requires inputs-copy)
          (make-refinement-invariant-use 'ensures decision-copy)))))
  (check
   "workflow graph requires one descriptor identity per bundle name"
   (rejected?
    (lambda ()
      (make-refinement-workflow
       'ambiguous-graph (list first-case aliased-case))))))

(define good-workflow
  (make-refinement-workflow
   'bounded-identities (list first-case second-case)))
(define broken-workflow
  (make-refinement-workflow
   'broken-bounded-identities (list broken-case second-case)))
(define mixed-workflow
  (make-refinement-workflow
   'mixed-workflow-outcomes (list invalid-case broken-case)))
(define verifier (make-refinement-verifier))
(define good-result (verify-refinement-workflow good-workflow verifier))
(define broken-result (verify-refinement-workflow broken-workflow verifier))
(define mixed-result (verify-refinement-workflow mixed-workflow verifier))

(check
 "workflow and result records are sealed and reflection opaque"
 (and (opaque-record? good-workflow)
      (opaque-record? good-result)
      (for-all opaque-record?
               (refinement-workflow-verification-cases good-result))))

(check
 "all sound cases run and preserve the conservative backend status"
 (and
  (= (length (refinement-workflow-verification-cases good-result)) 2)
  (eq? (refinement-workflow-verification-status good-result) 'inconclusive)
  (for-all
   (lambda (case-result)
     (eq?
      (refinement-verification-status
       (refinement-case-verification-result case-result))
      'inconclusive))
   (refinement-workflow-verification-cases good-result))))

(check
 "a witnessed violation outranks an unrelated inconclusive case"
 (eq? (refinement-workflow-verification-status broken-result)
      'counterexample))

(define evidence (refinement-evidence-sexp broken-result))
(define evidence-fields (cdr evidence))
(define evidence-cases (field 'cases evidence-fields))
(define evidence-limitations (field 'limitations evidence-fields))

(check
 "canonical workflow evidence labels the unreplayed violation honestly"
 (and
  (eq? (car evidence) 'plutuss-refinement-evidence)
 (eq? (field 'subject evidence-fields) 'workflow)
  (eq? (field 'aggregate-status evidence-fields) 'counterexample)
  (eq? (field 'status-origin evidence-fields) 'workflow-aggregation)
  (eq? (field 'verification-scope evidence-fields)
       'independent-case-aggregation)
  (equal? (field 'case-statuses evidence-fields)
          '(counterexample inconclusive))
  (eq? (field 'evidence-kind evidence-fields) 'violation-model)
  (eq? (field 'claim evidence-fields)
       'mixed-case-outcomes-see-cases)
  (eq? (field 'replay-status evidence-fields) 'not-run)
  (memq 'model-not-decoded-or-replayed evidence-limitations)
  (memq 'cross-case-properties-not-proved evidence-limitations)
  (memq 'fingerprints-are-diagnostic-noncryptographic
        evidence-limitations)
  (memq 'solver-identity-not-recorded evidence-limitations)
  (memq 'artifact-identity-not-bound evidence-limitations)))

(check
 "evidence contains every case and every backend obligation"
 (and
  (= (length evidence-cases) 2)
  (for-all
   (lambda (case-datum case-result)
     (let* ((definition-fields (field 'definition case-datum))
            (obligation-data (field 'obligations definition-fields))
            (obligations
             (refinement-verification-obligations
              (refinement-case-verification-result case-result))))
       (= (length obligation-data) (length obligations))))
   evidence-cases
   (refinement-workflow-verification-cases broken-result))))

(let* ((broken-case-datum (car evidence-cases))
       (definition-fields (field 'definition broken-case-datum))
       (obligation-data (field 'obligations definition-fields))
       (violation-obligation
        (find
         (lambda (datum)
           (eq? (field 'model-role datum) 'violation-model))
         obligation-data)))
  (check
   "retained violation model is distinguished from a domain witness"
   (and violation-obligation
        (eq? (field 'expected violation-obligation) 'unsat)
        (eq? (field 'actual violation-obligation) 'sat)
        (not (eq? (field 'kind violation-obligation) 'fuel))
        (string? (field 'model violation-obligation))
        (> (string-length (field 'model violation-obligation)) 0)
        (eq? (field 'model-replay-status violation-obligation) 'not-run)
        (exists
         (lambda (datum)
           (eq? (field 'model-role datum) 'domain-witness-model))
         obligation-data))))

(let* ((mixed-evidence (refinement-evidence-sexp mixed-result))
       (fields (cdr mixed-evidence))
       (counts (field 'case-status-counts fields)))
  (check
   "mixed invalid and counterexample evidence does not mask the violation"
   (and
    (eq? (refinement-workflow-verification-status mixed-result) 'invalid)
    (eq? (field 'aggregate-status fields) 'invalid)
    (equal? (field 'case-statuses fields) '(invalid counterexample))
    (= (cadr (assq 'invalid counts)) 1)
    (= (cadr (assq 'counterexample counts)) 1)
    (eq? (field 'claim fields) 'mixed-case-outcomes-see-cases)
    (eq? (field 'replay-status fields) 'not-run))))

(let* ((first-case-fields (car evidence-cases))
       (first-use-fields (car (field 'invariant-uses first-case-fields)))
       (definition-fields (field 'definition first-case-fields)))
  (check
   "every exposed fingerprint is explicitly non-cryptographic diagnostic data"
   (and
    (eq? (field 'fingerprint-kind evidence-fields)
         'diagnostic-fnv1a-64-noncryptographic)
    (eq? (field 'fingerprint-kind first-case-fields)
         'diagnostic-fnv1a-64-noncryptographic)
    (eq? (field 'fingerprint-kind first-use-fields)
         'diagnostic-fnv1a-64-noncryptographic)
    (eq? (field 'fingerprint-kind definition-fields)
         'diagnostic-fnv1a-64-noncryptographic)
    (eq? (field 'status-origin definition-fields)
         'refinement-backend))))

(check
 "canonical evidence never serializes executable query objects"
 (not (contains-symbol? evidence 'query)))

(let ((first (refinement-evidence-string broken-result))
      (second (refinement-evidence-string broken-result)))
  (check
   "evidence serialization is byte-stable with exactly one trailing newline"
   (and (string=? first second)
        (> (string-length first) 1)
        (char=? (string-ref first (- (string-length first) 1)) #\newline)
        (not
         (char=?
          (string-ref first (- (string-length first) 2))
          #\newline)))))

(let* ((definition-result
        (refinement-case-verification-result
         (car (refinement-workflow-verification-cases broken-result))))
       (definition-evidence (refinement-evidence-sexp definition-result)))
  (check
   "definition evidence remains available without changing human reports"
   (and
    (eq? (field 'subject (cdr definition-evidence)) 'definition)
    (eq? (field 'backend-status (cdr definition-evidence))
         'counterexample)
    (eq? (field 'status-origin (cdr definition-evidence))
         'refinement-backend)
    (string? (refinement-report definition-result)))))

(printf "refinement workflow Z3 checks passed (~a checks)\n" checks)
