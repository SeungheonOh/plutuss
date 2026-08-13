;;; Compile and execute the pinned production withdrawal script on the
;;; upstream no-mint fixture. This deliberately uses a concrete context shape;
;;; arbitrary Data is outside this focused experiment's validity domain.
(import (chezscheme)
        (cip143 artifact)
        (cip143 context)
        (plutuss)
        (plutuss machine)
        (plutuss smt compiler)
        (plutuss smt compiler value)
        (plutuss smt syntax)
        (prefix (plutuss smt compiler evaluation) evaluation:))

(define script-path
  "cip-143-prop/wsc-poc/generated/scripts/unapplied/prod/programmableLogicGlobal.json")
(define fixture-path
  (let ((arguments (cdr (command-line))))
    (if (null? arguments)
        "cip-143-prop/fixtures/no-mint-context.cbor.hex"
        (car arguments))))
(define compile-fuel
  (let ((arguments (cdr (command-line))))
    (if (and (pair? arguments) (pair? (cdr arguments)))
        (string->number (cadr arguments))
        100000)))
(define protocol-params-currency (make-bytevector 28 #x10))

(define (data-constant datum) (vector 'con (cons 'data datum)))
(define (apply-term function argument) (vector 'app function argument))

(define program (cdr (text-envelope-program script-path)))
(define context (read-cbor-hex-data fixture-path))
(define applied
  (apply-term
   (apply-term program
               (data-constant (list 'B protocol-params-currency)))
   (data-constant context)))
(define normalized (smt-normalize-flat-term applied))
(define automatic
  (evaluation:symbolic-evaluate/automatic-recursion
   0 compile-fuel '() normalized))
(define started (real-time))
(define compiled (smt-compile-flat-succeeds compile-fuel '() applied))
(define compiled-error (smt-compile-flat-error compile-fuel '() applied))
(define elapsed (- (real-time) started))

(unless compiled
  (error 'compiled-script-smoke "actual script compilation failed"))

(let* ((commands (smt-script-commands (compiled-query-script-copy compiled)))
       (native-groups
        (filter
         (lambda (command)
           (and (eq? (smt-command-tag command) 'define-funs-rec)
                (exists
                 (lambda (declaration)
                   (let ((name (smt-recursive-declaration-name declaration)))
                     (and (>= (string-length name) 5)
                          (string=? (substring name 0 5) "$rec$"))))
                 (smt-command-recursive-declarations command))))
         commands)))
  (printf "ground CEK result: ~s\n" (machine-run applied))
  (printf "actual script compiled in ~a ms\n" elapsed)
  (printf "automatic native path: ~a\n"
          (evaluation:automatic-evaluation-native? automatic))
  (printf "native UPLC groups: ~a\n" (length native-groups))
  (printf "SMT-LIB bytes: ~a\n"
          (string-length (compiled-query-smtlib compiled)))
  (let ((result (solve-compiled-query compiled)))
    (printf "SMT succeeds status: ~a\n"
            (and result (z3-result-status result))))
  (let ((result (and compiled-error
                     (solve-compiled-query compiled-error))))
    (printf "SMT error status: ~a\n"
            (and result (z3-result-status result)))))
