;;; Structural prelude, dependency slicing, Lean parity, and Z3 smoke tests.
;;;
;;; Run the self-contained suite:
;;;   chez --script Test/SMT/structural-prelude.ss
;;; Compare against a current Moist checkout as well:
;;;   MOIST_ROOT=/path/to/moist chez --script Test/SMT/structural-prelude.ss
(import (chezscheme))
(library-directories (list "src"))
(import (plutuss smt syntax)
        (plutuss smt compiler prelude-forms)
        (plutuss smt compiler prelude))

(define checks 0)

(define (fail label expected actual)
  (display "FAIL: ")
  (display label)
  (newline)
  (display "  expected: ")
  (write expected)
  (newline)
  (display "  actual:   ")
  (write actual)
  (newline)
  (exit 1))

(define (check-equal label expected actual)
  (set! checks (+ checks 1))
  (unless (equal? expected actual) (fail label expected actual)))

(define (check-true label actual)
  (check-equal label #t (and actual #t)))

(define (forms-length assertions)
  (length (compiler-prelude-forms-for-assertions assertions)))

(define expected-section-lengths
  '((bytes-core . 1)
    (string-core . 1)
    (datatype-core . 4)
    (crypto-defaults . 3)
    (integer-division-support . 2)
    (bytes-validation . 4)
    (string-validation . 3)
    (data-validation . 1)
    (data-bounds . 1)
    (integer-division-body . 4)
    (bytes-ordering . 3)
    (list . 9)
    (utf8 . 10)
    (advanced-bytes . 38)
    (exp-mod . 8)
    (value . 19)
    (native-recursion . 4)))

(check-equal "full prelude length" 115 (length compiler-full-prelude-forms))
(check-equal "core prelude length" 9 (length compiler-core-prelude-forms))
(check-equal
 "named section lengths"
 expected-section-lengths
 (map (lambda (section)
        (cons section (length (compiler-prelude-section-forms section))))
      compiler-prelude-section-order))
(check-equal
 "named sections reconstruct the canonical prelude order"
 compiler-full-prelude-forms
 (fold-left
  (lambda (forms section)
    (append forms (compiler-prelude-section-forms section)))
  '() compiler-prelude-section-order))

;; Fixed commands remain data.  Text only appears after the final renderer.
(define (structural-form? value)
  (cond ((or (symbol? value) (integer? value) (boolean? value)) #t)
        ((null? value) #t)
        ((pair? value)
         (and (list? value) (for-all structural-form? value)))
        (else #f)))

(check-true "all prelude commands are structural S-expressions"
            (for-all structural-form? compiler-full-prelude-forms))
(check-true "all prelude command nodes use the structural command tag"
            (for-all (lambda (command)
                       (eq? (smt-command-tag command) 'form))
                     compiler-full-prelude-commands))

;; Rendering and reading must preserve the full tree, not just Z3 behavior.
(for-each
 (lambda (form)
   (let* ((rendered (smt-render-form form))
          (input (open-input-string rendered))
          (roundtrip (read input))
          (trailing (read input)))
     (close-port input)
     (check-equal "render/read structural roundtrip" form roundtrip)
     (check-true "one command per rendered form" (eof-object? trailing))))
 compiler-full-prelude-forms)

;; Exact port of Test.SMT.PreludeSlicing's selector regressions.
(check-equal "empty assertions" 0 (forms-length '()))
(check-equal "boolean-only" 0 (forms-length (list smt-true)))
(check-equal "sanitized integer symbol" 0
             (forms-length (list (smt-sym "$u$120"))))
(check-equal "bytes validation" 5
             (forms-length
              (list (smt-app "bytes_valid" (list (smt-sym "$u$120"))))))
(check-equal "string validation" 4
             (forms-length
              (list (smt-app "ustring_valid" (list (smt-sym "$u$120"))))))
(check-equal "data validation" 14
             (forms-length
              (list (smt-app "data_valid" (list (smt-sym "$u$120"))))))
(check-equal "value validation" 14
             (forms-length
              (list (smt-app "val_valid" (list (smt-sym "$u$120"))))))
(check-equal "bytes literal" 1
             (forms-length (list (smt-bytes (u8-list->bytevector '(1))))))
(check-equal "string literal" 1
             (forms-length (list (smt-string "x"))))
(check-equal "integer division" 6
             (forms-length
              (list (smt-app "uplc_div" (list (smt-int 7) (smt-int 2))))))
(check-equal "bytes ordering" 4
             (forms-length
              (list (smt-app "bytes_le"
                             (list (smt-bytes #vu8())
                                   (smt-bytes #vu8()))))))
(check-equal "Value lookup helper" 28
             (forms-length
              (list (smt-app "value_outer_lookup"
                             (list (smt-sym "$u$120")
                                   (smt-bytes #vu8())
                                   (smt-bytes #vu8()))))))
(check-equal "single list helper" 7
             (forms-length
              (list (smt-app "vlist_length"
                             (list (smt-app "VNil" '()))))))
(check-equal "UTF-8 helper" 12
             (forms-length
              (list (smt-app "uplc_encodeUtf8"
                             (list (smt-string "x"))))))
(check-equal "advanced bytes helper" 44
             (forms-length
              (list (smt-app "uplc_countSetBits"
                             (list (smt-bytes #vu8(1)))))))
(check-equal "exponentiation modulo helper" 8
             (forms-length
              (list (smt-app "uplc_expModInteger"
                             (list (smt-int 2) (smt-int 3) (smt-int 5))))))
(check-equal "known datatype constructor" 6
             (forms-length
              (list (smt-app "VInt" (list (smt-int 1))))))
(check-equal "known datatype tester" 6
             (forms-length
              (list (smt-is-ctor "VInt"
                                 (smt-sym "$u$120")))))
(check-equal "crypto default selects its declarations" 9
             (forms-length (list (smt-sym "g1_default"))))
(check-equal "unknown helper fails closed to full prelude" 115
             (forms-length
              (list (smt-app "future_unregistered_helper" '()))))
(check-equal "shared nodes do not exhaust dependency analysis" 0
             (forms-length (make-list 100001 smt-true)))

;; Typed datatype partitions generated by chooseData must collapse without
;; relying on Z3's propositional search.
(define partition-data (smt-sym "$u$partition_data"))
(define partition-guard (smt-sym "$u$partition_guard"))
(define (guarded-constructor-exclusion constructor)
  (smt-smart-not
   (smt-smart-and
    partition-guard (smt-is-ctor constructor partition-data))))
(check-equal
 "guarded Data exclusions collapse to the remaining constructor"
 "(or (not $u$partition_guard) ((_ is DB) $u$partition_data))"
 (smt-render-expr
  (fold-left
   smt-smart-and smt-true
   (map guarded-constructor-exclusion
        '("DConstr" "DMap" "DList" "DI")))))
(check-equal
 "exhaustive Data tester disjunction is true"
 "true"
 (smt-render-expr
  (fold-left
   smt-smart-or smt-false
   (map (lambda (constructor)
          (smt-is-ctor constructor partition-data))
        '("DConstr" "DMap" "DList" "DI" "DB")))))

;;; ---- Z3 acceptance -----------------------------------------------------

(define (read-port port)
  (let loop ((parts '()))
    (let ((line (get-line port)))
      (if (eof-object? line)
          (apply string-append (reverse parts))
          (loop (cons (string-append line "\n") parts))))))

(define (run-process command input)
  (let-values (((stdin stdout stderr pid)
                (open-process-ports command 'block (native-transcoder))))
    (put-string stdin input)
    (close-port stdin)
    (let ((out (read-port stdout)) (err (read-port stderr)))
      (close-port stdout)
      (close-port stderr)
      (cons out err))))

(define (first-token text)
  (let ((length (string-length text)))
    (let skip ((index 0))
      (cond ((= index length) "")
            ((char-whitespace? (string-ref text index))
             (skip (+ index 1)))
            (else
             (let finish ((end index))
               (if (or (= end length)
                       (char-whitespace? (string-ref text end)))
                   (substring text index end)
                   (finish (+ end 1)))))))))

(define (string-contains? text needle)
  (let ((text-length (string-length text))
        (needle-length (string-length needle)))
    (let loop ((index 0))
      (cond ((> (+ index needle-length) text-length) #f)
            ((string=? needle
                       (substring text index (+ index needle-length))) #t)
            (else (loop (+ index 1)))))))

(define (solver-script assertion)
  (smt-render-script
   (make-smt-command-script
    (append (compiler-prelude-commands-for-assertions (list assertion))
            (list (smt-assert assertion) smt-check-sat)))))

(define z3-test-command
  (if (file-exists? "/usr/bin/taskset")
      "/usr/bin/taskset -c 0-7 z3 -smt2 -in"
      "z3 -smt2 -in"))

(define (z3-sat? assertion)
  (let* ((result (run-process z3-test-command (solver-script assertion)))
         (stdout (car result))
         (stderr (cdr result)))
    (and (string=? stderr "")
         (not (string-contains? stdout "(error"))
         (string=? (first-token stdout) "sat"))))

(define (z3-result script)
  (run-process z3-test-command script))

(define smoke-formulas
  (list
   (cons "coreless Boolean" smt-true)
   (cons "bytes validation"
         (smt-app "bytes_valid" (list (smt-bytes #vu8(0 255)))))
   (cons "string validation"
         (smt-app "ustring_valid" (list (smt-string "A"))))
   (cons "data validation"
         (smt-app "data_valid"
                  (list (smt-app "DI" (list (smt-int 1))))))
   (cons "integer division"
         (smt-eq (smt-app "uplc_div" (list (smt-int 7) (smt-int 2)))
                 (smt-int 3)))
   (cons "bytes ordering"
         (smt-app "bytes_le"
                  (list (smt-bytes #vu8(1)) (smt-bytes #vu8(1 2)))))
   (cons "list"
         (smt-eq (smt-app "vlist_length"
                          (list (smt-app "VNil" '())))
                 (smt-int 0)))
   (cons "UTF-8"
         (smt-eq (smt-app "uplc_encodeUtf8" (list (smt-string "A")))
                 (smt-bytes #vu8(65))))
   (cons "advanced bytes"
         (smt-eq (smt-app "uplc_countSetBits"
                          (list (smt-bytes #vu8(15))))
                 (smt-int 4)))
   (cons "exponentiation modulo"
         (smt-eq (smt-app "uplc_expModInteger"
                          (list (smt-int 2) (smt-int 10) (smt-int 17)))
                 (smt-int 4)))
   (cons "known core symbol"
         (smt-eq (smt-app "VInt" (list (smt-int 1)))
                 (smt-app "VInt" (list (smt-int 1)))))))

(for-each
 (lambda (test)
   (check-true (string-append "Z3 accepts selected " (car test) " prelude")
               (z3-sat? (cdr test))))
 smoke-formulas)

(let* ((script
        (smt-render-script
         (make-smt-command-script
          (append compiler-full-prelude-commands
                  (list (smt-assert smt-true) smt-check-sat)))))
       (result (z3-result script)))
  (check-equal "Z3 accepts the full structural prelude without stderr"
               "" (cdr result))
  (check-equal "Z3 accepts the full structural prelude"
               "sat" (first-token (car result))))

(let* ((unknown (smt-app "future_unregistered_helper" '()))
       (result (z3-result (solver-script unknown)))
       (combined (string-append (car result) (cdr result))))
  (check-true "Z3 rejects an undeclared helper after fail-closed slicing"
              (and (not (string=? (first-token (car result)) "sat"))
                   (string-contains? combined "error"))))

;;; ---- Optional live parity against Moist -------------------------------

(define (read-all-forms text)
  (let ((input (open-input-string text)))
    (let loop ((forms '()))
      (let ((form (read input)))
        (if (eof-object? form)
            (begin (close-port input) (reverse forms))
            (loop (cons form forms)))))))

(define (shell-quote value)
  ;; Test paths are local checkout paths.  Reject the one character that would
  ;; make the deliberately small quoting boundary ambiguous.
  (when (string-contains? value "'")
    (assertion-violation 'shell-quote "path contains a single quote" value))
  (string-append "'" value "'"))

(let ((moist-root (getenv "MOIST_ROOT")))
  (when moist-root
    (let* ((exporter
            (string-append (current-directory)
                           "/tools/DumpMoistPrelude.lean"))
           (command
            (string-append
             "cd " (shell-quote moist-root)
             " && flock /tmp/moist-lean-build.lock taskset -c 0-7 "
             "env LEAN_NUM_THREADS=8 lake env lean --run "
             (shell-quote exporter)))
           (result (run-process command ""))
           (stdout (car result))
           (stderr (cdr result)))
      (check-equal "Lean prelude exporter stderr" "" stderr)
      (check-equal "structural prelude exactly equals current Lean rendering"
                   (read-all-forms stdout)
                   compiler-full-prelude-forms))))

(display "PASS: ")
(display checks)
(display " structural prelude checks")
(newline)
