;;; Shared support for the executable tests ported from Moist/Test/SMT.
;;;
;;; Every test is run with the live compiler source directory first in
;;; CHEZSCHEMELIBDIRS.  The helpers deliberately build ordinary Plutuss UPLC
;;; nodes (and use `(plutuss dsl)` for constants) rather than a test-only AST.

(define tests-run 0)
(define test-failures '())

(define (record-test!)
  (set! tests-run (+ tests-run 1)))

(define (check-equal label actual expected)
  (record-test!)
  (unless (equal? actual expected)
    (set! test-failures (cons label test-failures))
    (display "FAIL " (current-error-port))
    (write label (current-error-port))
    (display ": expected " (current-error-port))
    (write expected (current-error-port))
    (display ", got " (current-error-port))
    (write actual (current-error-port))
    (newline (current-error-port))))

(define (check-true label actual)
  (check-equal label (and actual #t) #t))

(define (check-false label actual)
  (check-equal label (and actual #t) #f))

(define (check-raises label thunk)
  (record-test!)
  (unless (guard (condition (else #t))
            (thunk)
            #f)
    (set! test-failures (cons label test-failures))
    (display "FAIL " (current-error-port))
    (write label (current-error-port))
    (display ": expected an exception\n" (current-error-port))))

(define (string-contains? text needle)
  (let ((text-length (string-length text))
        (needle-length (string-length needle)))
    (let loop ((index 0))
      (cond
       ((> (+ index needle-length) text-length) #f)
       ((string=? needle
                  (substring text index (+ index needle-length))) #t)
       (else (loop (+ index 1)))))))

(define (string-prefix? prefix text)
  (and (<= (string-length prefix) (string-length text))
       (string=? prefix
                 (substring text 0 (string-length prefix)))))

(define (unique-strings? strings)
  (let loop ((remaining strings) (seen '()))
    (cond
     ((null? remaining) #t)
     ((exists (lambda (candidate)
                (string=? (car remaining) candidate))
              seen)
      #f)
     (else (loop (cdr remaining) (cons (car remaining) seen))))))

;;; The compiler's tactic contains a parallel fallback.  Pin every Z3 child
;;; to the user-approved core set and give small regressions a hard deadline.
(z3-command
 (if (file-exists? "/usr/bin/taskset")
     "/usr/bin/taskset -c 0-7 z3 -T:30 -smt2 -in"
     "z3 -T:30 -smt2 -in"))

(define (compiled-status compiled)
  (and compiled
       (let ((result (solve-compiled-query compiled)))
         (and result (z3-result-status result)))))

(define (expect-compiled-status label expected compiled)
  (check-equal label (compiled-status compiled) expected))

(define (trim-whitespace text)
  (let ((length (string-length text)))
    (let find-start ((start 0))
      (if (and (< start length)
               (char-whitespace? (string-ref text start)))
          (find-start (+ start 1))
          (let find-end ((end length))
            (if (and (> end start)
                     (char-whitespace? (string-ref text (- end 1))))
                (find-end (- end 1))
                (substring text start end)))))))

(define (raw-z3-status script)
  (let ((run (run-z3-raw script)))
    (and run
         (= (z3-run-exit-status run) 0)
         (string=? (trim-whitespace (z3-run-stderr run)) "")
         (let ((output (trim-whitespace (z3-run-stdout run))))
           (cond
            ((string=? output "sat") 'sat)
            ((string=? output "unsat") 'unsat)
            ((string=? output "unknown") 'unknown)
            (else #f))))))

(define (expect-raw-z3-status label expected script)
  (check-equal label (raw-z3-status script) expected))

;;; UPLC constructors.  Constants go through `(plutuss dsl)`; the dynamic
;;; call helper uses the repository's builtin descriptors and existing AST.
(define (uplc-int value)
  (uplc (con integer (unquote value))))

(define (uplc-bool value)
  (uplc (con bool (unquote value))))

(define (uplc-bytes value)
  (uplc (con bytestring (unquote value))))

(define (uplc-string value)
  (uplc (con string (unquote value))))

(define uplc-unit
  (uplc (con unit ())))

(define (uplc-data value)
  (uplc (con data (unquote value))))

(define (uplc-integer-list values)
  (uplc (con (list integer) ((unquote-splicing values)))))

(define (uplc-data-list values)
  (uplc (con (list data) ((unquote-splicing values)))))

(define (uplc-integer-pair first second)
  (uplc (con (pair integer integer)
             ((unquote first) (unquote second)))))

(define (uplc-integer-array values)
  (vector 'con (cons '(array integer) values)))

(define (uplc-force-n count term)
  (if (= count 0)
      term
      (uplc-force-n (- count 1) (vector 'force term))))

(define (uplc-apply-all function arguments)
  (fold-left (lambda (result argument)
               (vector 'app result argument))
             function arguments))

(define (uplc-call name forces arguments)
  (let ((descriptor (builtin-lookup name)))
    (unless descriptor
      (error 'uplc-call "unknown builtin" name))
    (uplc-apply-all
     (uplc-force-n forces (vector 'builtin descriptor)) arguments)))

(define (finish-tests suite)
  (display suite)
  (display ": ")
  (display tests-run)
  (display " checks, ")
  (display (length test-failures))
  (display " failures\n")
  (unless (null? test-failures)
    (error 'ported-smt-test suite (reverse test-failures))))
