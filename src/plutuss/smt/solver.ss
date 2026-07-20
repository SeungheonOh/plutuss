;;; Strict Z3 process boundary for checked compiler scripts.
;;;
;;; Status is obtained from a status-only copy of the structural command AST.
;;; This prevents a later `sat` token from masking an earlier parser/type error,
;;; and avoids the expected "model is not available" error after UNSAT.
(library (plutuss smt solver)
  (export
   z3-command run-z3-raw z3-run-result? z3-run-stdout z3-run-stderr
   z3-run-exit-status
   z3-result? z3-result-status z3-result-model-output
   solve-compiled-query solve-uplc-query-checked)
  (import (chezscheme)
          (plutuss smt compiler checked))

  ;; Z3's hard process timeout bounds both the primary check and model run.
  ;; Callers may deliberately override the complete command parameter.
  (define z3-command (make-parameter "z3 -T:300 -smt2 -in"))

  (define-record-type
    (z3-run-result make-z3-run-result z3-run-result?)
    (fields
     (immutable stdout z3-run-stdout)
     (immutable stderr z3-run-stderr)
     (immutable exit-status z3-run-exit-status)))
  (define-record-type
    (z3-result make-z3-result z3-result?)
    (fields
     (immutable status z3-result-status)
     (immutable model-output z3-result-model-output)))

  (define (read-port-fully port)
    (let loop ((pieces '()))
      (let ((line (get-line port)))
        (if (eof-object? line)
            (apply string-append (reverse pieces))
            (loop (cons (string-append line "\n") pieces))))))

  ;; `open-process-ports` and a direct foreign `waitpid` compete for the same
  ;; child on Chez: after enough short solver runs, Chez's process reaper can
  ;; collect one child first and turn an otherwise valid SAT result into #f.
  ;; Have the trusted shell wrapper report its command status on the otherwise
  ;; unused stderr pipe instead.  Z3's own stderr is merged into stdout, where
  ;; the strict transcript parser rejects every diagnostic.
  (define exit-status-prefix "__PLUTUSS_Z3_EXIT_STATUS__:")

  (define (status-wrapped-command command)
    (string-append
     "(" command ") 2>&1; "
     "plutuss_z3_exit_status=$?; "
     "printf '__PLUTUSS_Z3_EXIT_STATUS__:%s\\n' "
     "\"$plutuss_z3_exit_status\" >&2"))

  (define (decimal-digits? text)
    (and (> (string-length text) 0)
         (for-all char-numeric? (string->list text))))

  (define (reported-exit-status stderr)
    (let* ((report (trim-whitespace stderr))
           (prefix-length (string-length exit-status-prefix)))
      (and (>= (string-length report) prefix-length)
           (string=? exit-status-prefix
                     (substring report 0 prefix-length))
           (let ((digits
                  (substring report prefix-length
                             (string-length report))))
             (and (decimal-digits? digits)
                  (let ((status (string->number digits)))
                    (and (integer? status) (exact? status)
                         (>= status 0) (<= status 255) status)))))))

  (define (run-z3-raw text)
    (guard (condition (else #f))
      (let-values (((stdin stdout stderr pid)
                    (open-process-ports
                     (status-wrapped-command (z3-command))
                     'block (native-transcoder))))
        (put-string stdin text)
        (close-port stdin)
        (let ((output (read-port-fully stdout))
              (status-report (read-port-fully stderr)))
          (close-port stdout)
          (close-port stderr)
          (let ((exit-status (reported-exit-status status-report)))
            (and exit-status
                 (make-z3-run-result output "" exit-status)))))))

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

  (define (string-contains? text needle)
    (let ((text-length (string-length text))
          (needle-length (string-length needle)))
      (let loop ((index 0))
        (cond ((> (+ index needle-length) text-length) #f)
              ((string=? needle
                         (substring text index (+ index needle-length))) #t)
              (else (loop (+ index 1)))))))

  (define (strict-status run)
    (and run
         (= (z3-run-exit-status run) 0)
         (string=? (trim-whitespace (z3-run-stderr run)) "")
         (let ((output (trim-whitespace (z3-run-stdout run))))
           (cond ((string=? output "sat") 'sat)
                 ((string=? output "unsat") 'unsat)
                 ((string=? output "unknown") 'unknown)
                 (else #f)))))

  (define (one-balanced-list-form? text)
    (let ((length (string-length text)))
      (and (> length 1) (char=? (string-ref text 0) #\()
           (let loop ((index 0) (depth 0) (mode 'normal))
             (cond
              ((= index length) #f)
              ((eq? mode 'comment)
               (loop (+ index 1) depth
                     (if (char=? (string-ref text index) #\newline)
                         'normal 'comment)))
              ((eq? mode 'string)
               (let ((character (string-ref text index)))
                 (if (char=? character #\")
                     (if (and (< (+ index 1) length)
                              (char=? (string-ref text (+ index 1)) #\"))
                         (loop (+ index 2) depth 'string)
                         (loop (+ index 1) depth 'normal))
                     (loop (+ index 1) depth 'string))))
              ((eq? mode 'quoted)
               (let ((character (string-ref text index)))
                 (cond
                  ((and (char=? character #\\) (< (+ index 1) length))
                   (loop (+ index 2) depth 'quoted))
                  ((char=? character #\|)
                   (loop (+ index 1) depth 'normal))
                  (else (loop (+ index 1) depth 'quoted)))))
              (else
               (let ((character (string-ref text index)))
                 (cond
                  ((char=? character #\;)
                   (loop (+ index 1) depth 'comment))
                  ((char=? character #\")
                   (loop (+ index 1) depth 'string))
                  ((char=? character #\|)
                   (loop (+ index 1) depth 'quoted))
                  ((char=? character #\()
                   (loop (+ index 1) (+ depth 1) 'normal))
                  ((char=? character #\))
                   (let ((next-depth (- depth 1)))
                     (and (>= next-depth 0)
                          (if (= next-depth 0)
                              (let trailing ((rest (+ index 1)))
                                (or (= rest length)
                                    (and (char-whitespace?
                                          (string-ref text rest))
                                         (trailing (+ rest 1)))))
                              (loop (+ index 1) next-depth 'normal)))))
                  (else (loop (+ index 1) depth 'normal))))))))))

  (define (strict-sat-model-output run)
    (and run
         (= (z3-run-exit-status run) 0)
         (string=? (trim-whitespace (z3-run-stderr run)) "")
         (let* ((output (z3-run-stdout run))
                (trimmed (trim-whitespace output)))
           (and (>= (string-length trimmed) 3)
                (string=? (substring trimmed 0 3) "sat")
                (or (= (string-length trimmed) 3)
                    (char-whitespace? (string-ref trimmed 3)))
                (not (string-contains? output "(error"))
                (let ((model (trim-whitespace
                              (substring trimmed 3
                                         (string-length trimmed)))))
                  (and (one-balanced-list-form? model) model))))))

  (define (solve-compiled-query compiled)
    (and
     (compiled-smt-query? compiled)
     (let ((status
            (strict-status
             (run-z3-raw (compiled-query-status-smtlib compiled)))))
       (case status
         ((unsat unknown) (make-z3-result status #f))
         ((sat)
          (let ((model
                 (strict-sat-model-output
                  (run-z3-raw (compiled-query-smtlib compiled)))))
            (and model (make-z3-result 'sat model))))
         (else #f)))))

  ;; This low-level entry point accepts the checked, already-de-Bruijn query
  ;; representation.  Its distinct name prevents import order from silently
  ;; selecting it instead of the facade's source-normalizing convenience API.
  (define (solve-uplc-query-checked fuel declarations query)
    (let ((compiled (compile-uplc-query-checked fuel declarations query)))
      (and compiled (solve-compiled-query compiled))))
)
