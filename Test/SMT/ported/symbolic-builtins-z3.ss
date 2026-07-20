(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt solver)
        (plutuss smt syntax)
        (plutuss smt compiler value)
        (plutuss smt compiler declarations))

;;; Reuse the complete 65-case ground corpus as data, without executing its
;;; checks.  `load` is intentional here: it provides ordinary top-level test
;;; fixtures and does not load or modify compiler source.
(putenv "PLUTUSS_SMT_GROUND_FIXTURE_ONLY" "1")
(load "Test/SMT/ported/ground-builtins-z3.ss")
(putenv "PLUTUSS_SMT_GROUND_FIXTURE_ONLY" "0")
(set! tests-run 0)
(set! test-failures '())

;;; Complete symbolic-success port from BasicBuiltinDifferential.lean.  For
;;; each certified saturated call, replace its first relevant literal with a
;;; declaration-backed Var 1, constrain that declaration to the original
;;; literal, and demand the same result.  This exercises every symbolic
;;; lowering while keeping the expected Moist result ledger identical to the
;;; ground corpus.

(define (replace-first-in-list terms)
  (if (null? terms)
      (values '() #f)
      (let-values (((first found) (replace-first-constant (car terms))))
        (if found
            (values (cons first (cdr terms)) found)
            (let-values (((rest later) (replace-first-in-list (cdr terms))))
              (values (cons (car terms) rest) later))))))

(define (replace-first-constant term)
  (case (vector-ref term 0)
    ((con) (values (vector 'var 1) (vector-ref term 1)))
    ((delay force)
     (let-values (((body found)
                   (replace-first-constant (vector-ref term 1))))
       (values (vector (vector-ref term 0) body) found)))
    ((lam)
     (let-values (((body found)
                   (replace-first-constant (vector-ref term 2))))
       (values (vector 'lam (vector-ref term 1) body) found)))
    ((app)
     (let-values (((function found)
                   (replace-first-constant (vector-ref term 1))))
       (if found
           (values (vector 'app function (vector-ref term 2)) found)
           (let-values (((argument later)
                         (replace-first-constant (vector-ref term 2))))
             (values (vector 'app (vector-ref term 1) argument) later)))))
    ((constr)
     (let-values (((fields found)
                   (replace-first-in-list (vector-ref term 2))))
       (values (vector 'constr (vector-ref term 1) fields) found)))
    ((case)
     (let-values (((scrutinee found)
                   (replace-first-constant (vector-ref term 1))))
       (if found
           (values (vector 'case scrutinee (vector-ref term 2)) found)
           (let-values (((alternatives later)
                         (replace-first-in-list (vector-ref term 2))))
             (values (vector 'case (vector-ref term 1) alternatives)
                     later)))))
    (else (values term #f))))

(define (constant-expression constant)
  (let ((value (symbolic-constant-from-uplc constant)))
    (encode-symbolic-value value)))

(define (fixed-declaration name constant)
  (let* ((type (car constant))
         (external-name (string-append "symbolic_" name))
         (base
          (cond
           ((eq? type 'integer) (symbolic-integer external-name))
           ((eq? type 'bool) (symbolic-boolean external-name))
           ((eq? type 'bytestring) (symbolic-bytes external-name))
           ((eq? type 'string) (symbolic-string external-name))
           ((eq? type 'data) (symbolic-data external-name))
           (else (symbolic-value external-name))))
         (atom (smt-sym (symbolic-declaration-name base)))
         (right
          (cond
           ((eq? type 'integer) (smt-int (cdr constant)))
           ((eq? type 'bool) (smt-bool (cdr constant)))
           ((eq? type 'bytestring) (smt-bytes (cdr constant)))
           ((eq? type 'string) (smt-string (cdr constant)))
           ((eq? type 'data) (smt-data-lit (cdr constant)))
           (else (constant-expression constant)))))
    (symbolic-declaration-with-assumptions
     base (list (smt-eq atom right)))))

(define (expected-query declarations term expected)
  (case (car expected)
    ((integer)
     (smt-compile-int-equal 180 declarations term (cadr expected)))
    ((boolean)
     (smt-compile-bool-equal 180 declarations term (cadr expected)))))

(define (wrong-query declarations term expected)
  (case (car expected)
    ((integer)
     (smt-compile-int-equal 180 declarations term (+ (cadr expected) 1)))
    ((boolean)
     (smt-compile-bool-equal 180 declarations term (not (cadr expected))))))

(define (check-symbolic-case test)
  (let-values (((term constant)
                (replace-first-constant (ground-case-term test))))
    (let* ((name (ground-case-name test))
           (expected (ground-case-expected test))
           (declaration (and constant (fixed-declaration name constant)))
           (declarations (and declaration (list declaration)))
           (right (and declarations
                       (expected-query declarations term expected)))
           (wrong (and declarations
                       (wrong-query declarations term expected)))
           (runtime-error
            (and declarations (smt-compile-error 180 declarations term))))
      (check-true (list name 'literal-selected) constant)
      (check-true (list name 'symbolic-expected-compiled)
                  (compiled-smt-query? right))
      (check-true (list name 'symbolic-wrong-compiled)
                  (compiled-smt-query? wrong))
      (check-true (list name 'symbolic-error-compiled)
                  (compiled-smt-query? runtime-error))
      (when right
        (check-true
         (list name 'declaration-survives-lowering)
         (string-contains?
          (compiled-query-smtlib right)
          (symbolic-declaration-name declaration))))
      (expect-compiled-status (list name 'symbolic-expected-z3) 'sat right)
      (expect-compiled-status (list name 'symbolic-wrong-z3) 'unsat wrong)
      (expect-compiled-status
       (list name 'symbolic-runtime-error-z3) 'unsat runtime-error))))

(check-equal 'symbolic-certified-case-count
             (length ground-success-cases) 65)
(for-each check-symbolic-case ground-success-cases)

(finish-tests "symbolic-builtins-z3")
