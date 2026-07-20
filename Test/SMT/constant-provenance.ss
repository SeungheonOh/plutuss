(import (chezscheme)
        (plutuss base)
        (plutuss flat)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt syntax)
        (plutuss smt compiler validation))

(z3-command
 (if (file-exists? "/usr/bin/taskset")
     "/usr/bin/taskset -c 0-7 z3 -T:30 -smt2 -in"
     "z3 -T:30 -smt2 -in"))

(define checks 0)
(define failures '())
(define (record! name ok)
  (set! checks (+ checks 1))
  (unless ok
    (set! failures (cons name failures))
    (display "FAIL ") (write name) (newline)))
(define (check-true name value) (record! name (and value #t)))
(define (check-false name value) (record! name (not value)))
(define (check-equal name actual expected)
  (record! name (equal? actual expected)))

(define (force-n term count)
  (if (= count 0) term
      (force-n (vector 'force term) (- count 1))))
(define (uplc-call name force-count arguments)
  (fold-left
   (lambda (function argument) (vector 'app function argument))
   (force-n (vector 'builtin (builtin-lookup name)) force-count)
   arguments))
(define (compiled-status compiled)
  (and compiled
       (let ((result (solve-compiled-query compiled)))
         (and result (z3-result-status result)))))

;;; This is the canonical Flat encoding of UPLC 1.1.0's constant
;;; `(con (list data) [I 1])`.  Plutuss's Flat decoder necessarily returns the
;;; conventional `(BuiltinType . value)` source shape; that shape alone cannot
;;; say whether Moist should apply text-parser or Flat-decoder Const rules.
(define flat-list-data-bytes
  (hex->bytevector "010100374E97AE1101010001"))
(define decoded-list-data
  (let-values (((version term)
                (flat-decode-program flat-list-data-bytes)))
    (check-equal 'flat-version version (vector 1 1 0))
    term))
(define decoded-list-data-constant-term (vector-ref decoded-list-data 2))
(define raw-list-data (vector-ref decoded-list-data-constant-term 1))
(check-equal 'flat-source-type (car raw-list-data) '(list data))
(check-equal 'flat-source-value (cdr raw-list-data) '((I 1)))

(define text-list-data
  (smt-normalize-text-term decoded-list-data-constant-term))
(define flat-list-data
  (smt-normalize-flat-term decoded-list-data-constant-term))
(check-equal 'text-list-data-constructor
             (exact-const-tag (vector-ref text-list-data 1))
             'data-list)
(check-equal 'flat-list-data-constructor
             (exact-const-tag (vector-ref flat-list-data 1))
             'const-list)
(check-equal 'default-is-explicit-text-semantics
             (smt-normalize-term decoded-list-data)
             (smt-normalize-text-term decoded-list-data))

;;; Provenance elaboration is not a repair step.  A conventional constant
;;; with malformed source type syntax must be rejected before either adapter
;;; can erase the malformed suffix while constructing exact Const IR.
(for-each
 (lambda (entry)
   (let ((name (car entry))
         (term (vector 'con (cdr entry))))
     (check-false (list name 'text) (smt-normalize-text-term term))
     (check-false (list name 'flat) (smt-normalize-flat-term term))
     (check-true
      (list name 'direct-text-adapter-rejects)
      (guard (condition (else #t))
        (exact-constant-from-text-uplc (cdr entry))
        #f))
     (check-true
      (list name 'direct-flat-adapter-rejects)
      (guard (condition (else #t))
        (exact-constant-from-flat-uplc (cdr entry))
        #f))))
 (list
  (cons 'malformed-list-type
        (cons '(list data extra) '()))
  (cons 'malformed-array-type
        (cons '(array integer extra) (vector)))
  (cons 'malformed-pair-type
        (cons '(pair integer bool extra) (cons 1 #t)))))

;;; Pair specialization has the same provenance distinction, recursively.
(define raw-pair-data
  (vector 'con
          (cons '(pair data data)
                (cons (list 'I 1) (list 'I 2)))))
(check-equal 'text-pair-data-constructor
             (exact-const-tag
              (vector-ref (smt-normalize-text-term raw-pair-data) 1))
             'pair-data)
(check-equal 'flat-pair-data-constructor
             (exact-const-tag
              (vector-ref (smt-normalize-flat-term raw-pair-data) 1))
             'pair)

(define raw-nested-pair-list
  (vector 'con
          (cons '(list (pair data data))
                (list (cons (list 'I 1) (list 'I 2))))))
(define text-nested-pair-list
  (vector-ref (smt-normalize-text-term raw-nested-pair-list) 1))
(define flat-nested-pair-list
  (vector-ref (smt-normalize-flat-term raw-nested-pair-list) 1))
(check-equal 'text-nested-list-outer
             (exact-const-tag text-nested-pair-list) 'const-list)
(check-equal 'flat-nested-list-outer
             (exact-const-tag flat-nested-pair-list) 'const-list)
(check-equal 'text-nested-pair-constructor
             (exact-const-tag
              (car (vector-ref text-nested-pair-list 1)))
             'pair-data)
(check-equal 'flat-nested-pair-constructor
             (exact-const-tag
              (car (vector-ref flat-nested-pair-list 1)))
             'pair)

;;; The checked boundary accepts raw constants only where both Moist input
;;; paths choose identical recursive constructors.
(check-true 'integer-origin-unambiguous
            (uplc-constant-origin-unambiguous? (cons 'integer 1)))
(check-true 'integer-list-origin-unambiguous
            (uplc-constant-origin-unambiguous?
             (cons '(list integer) '(1 2))))
(check-false 'data-list-origin-ambiguous
             (uplc-constant-origin-unambiguous? raw-list-data))
(check-false 'data-pair-origin-ambiguous
             (uplc-constant-origin-unambiguous?
              (vector-ref raw-pair-data 1)))
(check-false 'nested-data-pair-origin-ambiguous
             (uplc-constant-origin-unambiguous?
              (vector-ref raw-nested-pair-list 1)))
(check-false 'checked-rejects-ambiguous-raw-constant
             (compile-succeeds 80 '() decoded-list-data))
(check-true 'checked-accepts-exact-flat-constant
            (compiled-smt-query?
             (compile-succeeds 80 '() flat-list-data)))
(check-true 'checked-accepts-unambiguous-raw-constant
            (compiled-smt-query?
             (compile-succeeds
              80 '() (vector 'con (cons '(list integer) '(1 2))))))

;;; ListData observes the difference.  Text/DSL parsing makes ConstDataList and
;;; succeeds; Flat decoding makes ConstList[Data] and the actual CEK builtin
;;; fails.  Both positive and negative solver polarities are checked.
(define list-data-program decoded-list-data)
(check-equal 'text-list-data-succeeds
             (compiled-status
              (smt-compile-succeeds 120 '() list-data-program))
             'sat)
(check-equal 'text-list-data-not-error
             (compiled-status
              (smt-compile-error 120 '() list-data-program))
             'unsat)
(check-equal 'flat-list-data-errors
             (compiled-status
              (smt-compile-flat-error 120 '() list-data-program))
             'sat)
(check-equal 'flat-list-data-does-not-succeed
             (compiled-status
              (smt-compile-flat-succeeds 120 '() list-data-program))
             'unsat)

;;; The explicit provenance boundary also covers assertion terms and every
;;; term position in a source-rooted query plan.
(define raw-flat-assertion
  (assertion-errors 120 list-data-program))
(check-equal 'flat-assertion-satisfiable
             (compiled-status
              (compile-assertions-satisfiable-checked
               '() (list (smt-normalize-flat-assertion
                          raw-flat-assertion))))
             'sat)
(check-equal 'text-assertion-not-satisfiable
             (compiled-status
              (compile-assertions-satisfiable-checked
               '() (list (smt-normalize-assertion raw-flat-assertion))))
             'unsat)

(define raw-flat-query
  (uplc-query-of-term list-data-program expectation-error))
(check-equal 'flat-query-errors
             (compiled-status
              (smt-compile-flat-query 120 '() raw-flat-query))
             'sat)
(check-equal 'text-query-does-not-error
             (compiled-status
              (smt-compile-query 120 '() raw-flat-query))
             'unsat)
(let ((result (solve-flat-uplc-query 120 '() raw-flat-query)))
  (check-equal 'flat-query-solver-wrapper
               (and result (z3-result-status result)) 'sat))

(define identity-term (vector 'lam "x" (vector 'var "x")))
(define flat-argument-query
  (uplc-query-apply-arguments
   (uplc-query-of-term identity-term expectation-error)
   (list list-data-program)))
(check-equal 'flat-query-normalizes-target-argument
             (compiled-status
              (smt-compile-flat-query 160 '() flat-argument-query))
             'sat)
(check-equal 'text-query-target-argument-differs
             (compiled-status
              (smt-compile-query 160 '() flat-argument-query))
             'unsat)

(define flat-consumer
  (vector 'lam "ignored" list-data-program))
(define flat-consumer-query
  (uplc-query-consume-result
   (uplc-query-of-term (vector 'con (cons 'integer 0))
                       expectation-error)
   flat-consumer))
(check-equal 'flat-query-normalizes-result-consumer
             (compiled-status
              (smt-compile-flat-query 160 '() flat-consumer-query))
             'sat)
(check-equal 'text-query-result-consumer-differs
             (compiled-status
              (smt-compile-query 160 '() flat-consumer-query))
             'unsat)

(define flat-attached-assertion-query
  (uplc-query-asserting
   (uplc-query-of-term (vector 'con (cons 'bool #t))
                       (expectation-bool #t))
   raw-flat-assertion))
(check-equal 'flat-query-normalizes-attached-assertion
             (compiled-status
              (smt-compile-flat-query
               160 '() flat-attached-assertion-query))
             'sat)
(check-equal 'text-query-attached-assertion-differs
             (compiled-status
              (smt-compile-query 160 '() flat-attached-assertion-query))
             'unsat)

(display "constant-provenance: ")
(display checks)
(display " checks, ")
(display (length failures))
(display " failures")
(newline)
(unless (null? failures)
  (error 'constant-provenance (reverse failures)))
