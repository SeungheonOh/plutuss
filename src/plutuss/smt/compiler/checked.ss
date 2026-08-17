;;; Fully checked, proof-free production boundary for the Scheme port.
(library (plutuss smt compiler checked)
  (export
   compiled-smt-query? compiled-query-smtlib compiled-query-status-smtlib
   compiled-query-script-copy
   compiled-assertion-queries? compiled-assertion-satisfiability
   compiled-assertion-target
   compile-checked compile-succeeds compile-bool-true compile-bool-equal
   compile-int-equal compile-error
   compile-with-assertions-checked
   compile-succeeds-with-assertions compile-bool-true-with-assertions
   compile-bool-equal-with-assertions compile-int-equal-with-assertions
   compile-error-with-assertions
   compile-assertions-satisfiable-checked
   compile-assertion-queries-checked
   compile-uplc-query-checked compile-uplc-query-queries-checked
   compile-uplc-query-unresolved-diagnostic
   compile-uplc-query-unresolved-queries-diagnostic
   compile-unresolved-with-assertions-diagnostic
   compile-asserted-term-checked compile-asserted-term-queries-checked
   compile-result-program-checked compile-result-satisfies-checked
   compile-result-program-with-assertions-checked
   compile-result-satisfies-with-assertions-checked)
  (import (chezscheme)
          (plutuss smt syntax)
          (plutuss smt dag-render)
          (plutuss smt compiler query)
          (plutuss smt compiler validation))

  (define (exact-nonnegative-integer? value)
    (and (integer? value) (exact? value) (>= value 0)))
  (define (attempt thunk)
    (guard (condition (else #f)) (thunk)))

  ;; Checked results are sealed because Scheme vectors are mutable.  The
  ;; constructor and internal fields stay private; public renderers return
  ;; copies, and the solver consumes the captured strings rather than a
  ;; caller-accessible command vector.
  (define-record-type
    (compiled-smt-query make-compiled-smt-query compiled-smt-query?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable script compiled-query-internal-script)
     (immutable smtlib compiled-query-internal-smtlib)
     (immutable status-smtlib compiled-query-internal-status-smtlib)))

  (define-record-type
    (compiled-assertion-queries make-compiled-assertion-queries
                                compiled-assertion-queries?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable satisfiability compiled-assertion-satisfiability)
     (immutable target compiled-assertion-target)))

  (define (deep-copy datum)
    ;; Preserve compiler-created DAG sharing while breaking every alias to
    ;; caller-owned mutable data.  Losing sharing here made repeated recursive
    ;; calls expand independently before the DAG-aware renderer could recover
    ;; them.
    (let ((copies (make-eq-hashtable)))
      (define (copy current)
        (cond
         ((vector? current)
          (or (hashtable-ref copies current #f)
              (let* ((length (vector-length current))
                     (result (make-vector length)))
                (hashtable-set! copies current result)
                (do ((index 0 (+ index 1))) ((= index length) result)
                  (vector-set! result index
                               (copy (vector-ref current index)))))))
         ((pair? current)
          (or (hashtable-ref copies current #f)
              (let ((result (cons #f #f)))
                (hashtable-set! copies current result)
                (set-car! result (copy (car current)))
                (set-cdr! result (copy (cdr current)))
                result)))
         ((bytevector? current)
          (or (hashtable-ref copies current #f)
              (let* ((length (bytevector-length current))
                     (result (make-bytevector length)))
                (hashtable-set! copies current result)
                (bytevector-copy! current 0 result 0 length)
                result)))
         ((string? current)
          (or (hashtable-ref copies current #f)
              (let ((result (string-copy current)))
                (hashtable-set! copies current result)
                result)))
         (else current)))
      (copy datum)))

  (define (compiled-query-smtlib compiled)
    (and (compiled-smt-query? compiled)
         (string-copy (compiled-query-internal-smtlib compiled))))
  (define (compiled-query-status-smtlib compiled)
    (and (compiled-smt-query? compiled)
         (string-copy (compiled-query-internal-status-smtlib compiled))))
  (define (compiled-query-script-copy compiled)
    (and (compiled-smt-query? compiled)
         (make-smt-command-script
          (deep-copy
           (smt-script-commands (compiled-query-internal-script compiled))))))

  (define (status-only-script script)
    (let ((reversed (reverse (smt-script-commands script))))
      (and (pair? reversed)
           (equal? (car reversed) smt-get-model)
           (make-smt-command-script (reverse (cdr reversed))))))

  (define (seal-output declarations script)
    ;; Snapshot every nested mutable payload before validation.  Generated
    ;; expressions can still refer to caller-owned strings/bytevectors from a
    ;; source literal or assumption; retaining those aliases would make the
    ;; inspection copy drift from the sealed solver text and would leave a
    ;; validation/render TOCTOU window under concurrent caller mutation.
    (let ((snapshot
           (make-smt-command-script
            (deep-copy (smt-script-commands script)))))
      (and
       (output-accepted? declarations snapshot)
       (let ((status-script (status-only-script snapshot)))
         (and status-script
              (make-compiled-smt-query
               snapshot
               (smt-render-script-dag snapshot)
               (smt-render-script-dag status-script)))))))

  (define (compile-checked expectation fuel declarations term)
    (attempt
     (lambda ()
       (and (uplc-expectation? expectation)
            (exact-nonnegative-integer? fuel)
            (input-accepted? declarations term)
            (let ((script (script-for expectation fuel declarations term)))
              (seal-output declarations script))))))

  (define (compile-succeeds fuel declarations term)
    (compile-checked expectation-succeeds fuel declarations term))
  (define (compile-bool-true fuel declarations term)
    (compile-checked (expectation-bool #t) fuel declarations term))
  (define (compile-bool-equal fuel declarations term expected)
    (compile-checked (expectation-bool expected) fuel declarations term))
  (define (compile-int-equal fuel declarations term expected)
    (compile-checked (expectation-int expected) fuel declarations term))
  (define (compile-error fuel declarations term)
    (compile-checked expectation-error fuel declarations term))

  (define (compile-with-assertions-checked expectation fuel declarations
                                           assertions term)
    (attempt
     (lambda ()
       (and (uplc-expectation? expectation)
            (exact-nonnegative-integer? fuel)
            (input-with-assertions-accepted?
             declarations assertions term)
              (let ((script
                   (script-for-with-assertions
                    expectation fuel declarations assertions term)))
              (seal-output declarations script))))))

  (define (compile-succeeds-with-assertions fuel declarations assertions term)
    (compile-with-assertions-checked
     expectation-succeeds fuel declarations assertions term))
  (define (compile-bool-true-with-assertions fuel declarations assertions term)
    (compile-with-assertions-checked
     (expectation-bool #t) fuel declarations assertions term))
  (define (compile-bool-equal-with-assertions
           fuel declarations assertions term expected)
    (compile-with-assertions-checked
     (expectation-bool expected) fuel declarations assertions term))
  (define (compile-int-equal-with-assertions
           fuel declarations assertions term expected)
    (compile-with-assertions-checked
     (expectation-int expected) fuel declarations assertions term))
  (define (compile-error-with-assertions fuel declarations assertions term)
    (compile-with-assertions-checked
     expectation-error fuel declarations assertions term))

  (define (compile-assertions-satisfiable-checked declarations assertions)
    (attempt
     (lambda ()
       (and (assertion-set-input-accepted? declarations assertions)
            (let ((script
                   (script-for-assertions-satisfiable
                    declarations assertions)))
              (seal-output declarations script))))))

  (define (compile-assertion-queries-checked expectation fuel declarations
                                             assertions term)
    (attempt
     (lambda ()
       (and (uplc-expectation? expectation)
            (exact-nonnegative-integer? fuel)
            (input-with-assertions-accepted?
             declarations assertions term)
            (let ((scripts
                   (scripts-for-with-assertions
                    expectation fuel declarations assertions term)))
              (let ((satisfiability
                     (seal-output
                      declarations (assertion-query-satisfiability scripts)))
                    (target
                     (seal-output declarations
                                  (assertion-query-target scripts))))
                (and satisfiability target
                     (make-compiled-assertion-queries
                      satisfiability target))))))))

  (define (compile-uplc-query-checked fuel declarations query)
    (attempt
     (lambda ()
       (and (uplc-query? query)
            (compile-with-assertions-checked
             (uplc-query-expectation query) fuel declarations
             (asserted-term-assertions (uplc-query-source query))
             (uplc-query-target query))))))

  (define (compile-uplc-query-queries-checked fuel declarations query)
    (attempt
     (lambda ()
       (and (uplc-query? query)
            (compile-assertion-queries-checked
             (uplc-query-expectation query) fuel declarations
             (asserted-term-assertions (uplc-query-source query))
             (uplc-query-target query))))))

  ;; These diagnostic entry points are intentionally not re-exported by the
  ;; public `(plutuss smt compiler)` facade. Their SAT result means a conservative
  ;; symbolic frontier, not a CEK evaluation result.  The refinement backend
  ;; uses them only to force an `inconclusive` status.
  (define (compile-uplc-query-unresolved-diagnostic fuel declarations query)
    (attempt
     (lambda ()
       (and (uplc-query? query)
            (exact-nonnegative-integer? fuel)
            (input-with-assertions-accepted?
             declarations
             (asserted-term-assertions (uplc-query-source query))
             (uplc-query-target query))
            (seal-output
             declarations
             (script-for-unresolved-with-assertions
              fuel declarations
              (asserted-term-assertions (uplc-query-source query))
              (uplc-query-target query)))))))

  ;; Internal diagnostic companion to `compile-with-assertions-checked`.
  ;; SAT means that the target evaluation can reach a compiler timeout after
  ;; all supplied assertions have completed successfully.  It is deliberately
  ;; named and exported only by this low-level checked module: callers must not
  ;; interpret SAT as a CEK result or as a property counterexample.
  (define (compile-unresolved-with-assertions-diagnostic
           fuel declarations assertions term)
    (attempt
     (lambda ()
       (and
        (exact-nonnegative-integer? fuel)
        (input-with-assertions-accepted? declarations assertions term)
        (seal-output
         declarations
         (script-for-unresolved-with-assertions
          fuel declarations assertions term))))))

  (define (compile-uplc-query-unresolved-queries-diagnostic
           fuel declarations query)
    (attempt
     (lambda ()
       (and (uplc-query? query)
            (exact-nonnegative-integer? fuel)
            (input-with-assertions-accepted?
             declarations
             (asserted-term-assertions (uplc-query-source query))
             (uplc-query-target query))
            (let* ((scripts
                    (scripts-for-unresolved-with-assertions
                     fuel declarations
                     (asserted-term-assertions (uplc-query-source query))
                     (uplc-query-target query)))
                   (satisfiability
                    (seal-output
                     declarations (assertion-query-satisfiability scripts)))
                   (target
                    (seal-output declarations
                                 (assertion-query-target scripts))))
              (and satisfiability target
                   (make-compiled-assertion-queries
                    satisfiability target)))))))

  (define (compile-asserted-term-checked expectation fuel declarations source)
    (attempt
     (lambda ()
       (and (asserted-term? source)
            (compile-with-assertions-checked
             expectation fuel declarations
             (asserted-term-assertions source)
             (asserted-term-term source))))))
  (define (compile-asserted-term-queries-checked
           expectation fuel declarations source)
    (attempt
     (lambda ()
       (and (asserted-term? source)
            (compile-assertion-queries-checked
             expectation fuel declarations
             (asserted-term-assertions source)
             (asserted-term-term source))))))

  (define (compile-result-program-checked
           expectation fuel declarations term consumer)
    (compile-checked expectation fuel declarations
                     (vector 'app consumer term)))
  (define (compile-result-satisfies-checked
           fuel declarations term predicate)
    (compile-result-program-checked
     (expectation-bool #t) fuel declarations term predicate))
  (define (compile-result-program-with-assertions-checked
           expectation fuel declarations assertions term consumer)
    (compile-with-assertions-checked
     expectation fuel declarations assertions (vector 'app consumer term)))
  (define (compile-result-satisfies-with-assertions-checked
           fuel declarations assertions term predicate)
    (compile-result-program-with-assertions-checked
     (expectation-bool #t) fuel declarations assertions term predicate))
)
