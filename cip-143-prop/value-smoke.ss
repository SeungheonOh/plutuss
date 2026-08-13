;;; Minimal CIP-153 Value lowering smoke test used by the CIP-143 experiment.
(import (chezscheme)
        (plutuss builtins)
        (plutuss smt compiler)
        (prefix (plutuss smt compiler query) query:)
        (prefix (plutuss smt compiler declarations) declaration:)
        (prefix (plutuss smt compiler validation) validation:))

(define (app f x) (vector 'app f x))
(define (force-n n term)
  (if (= n 0) term (force-n (- n 1) (vector 'force term))))
(define (builtin-call name arguments)
  (let ((builtin (builtin-lookup name)))
    (fold-left app
               (force-n (bdesc-forces builtin) (vector 'builtin builtin))
               arguments)))

;; For every canonical CIP-153 Value Data value, unValueData/valueData is an
;; identity.  The declaration itself is arbitrary Data, so success also asks
;; the compiler to infer the canonical-Value guard.
(define data (smt-parameter 1))
(define roundtrip
  (builtin-call
   "equalsData"
   (list data
         (builtin-call "valueData"
                       (list (builtin-call "unValueData" (list data)))))))
(define compiled
  (smt-compile-bool-true 200 (list (symbolic-data "value_data")) roundtrip))
(unless compiled
  (let* ((declarations (list (symbolic-data "value_data")))
         (normalized (smt-normalize-term roundtrip))
         (script
          (and normalized
               (query:script-for
                (query:expectation-bool #t) 200 declarations normalized))))
    (display "normalized: ")
    (write (and normalized #t))
    (newline)
    (display "input accepted: ")
    (write (and normalized
                (validation:input-accepted? declarations normalized)))
    (newline)
    (display "output accepted: ")
    (write (and script
                (validation:output-accepted? declarations script)))
    (newline)
    (for-each
     (lambda (check)
       (display (car check))
       (display ": ")
       (write ((cdr check)))
       (newline))
     (list
      (cons "commands"
            (lambda ()
              (validation:generated-commands-safe? declarations script)))
      (cons "recursive definitions"
            (lambda ()
              (validation:generated-recursive-definitions-safe?
               declarations script)))
      (cons "solver control"
            (lambda ()
              (validation:generated-solver-control-safe? script)))
      (cons "assertion renderer"
            (lambda ()
              (validation:generated-assertions-renderer-safe? script)))
      (cons "assertion sorts"
            (lambda ()
              (validation:generated-assertions-sort-safe?
               declarations script))))))
  (newline)
  (error 'value-smoke "compiler rejected Value builtins"))
(let ((result (solve-compiled-query compiled)))
  (display "Value roundtrip status: ")
  (write (and result (z3-result-status result)))
  (newline))

(define currency (make-bytevector 28 #x1b))
(define token (bytevector #x30 #x63))
(define value-data
  (list 'Map
        (list
         (cons (list 'B currency)
               (list 'Map
                     (list (cons (list 'B token) (list 'I 7))))))))
(define lookup
  (builtin-call
   "lookupCoin"
   (list (vector 'con (cons 'bytestring currency))
         ;; Keep the token name symbolic so this exercises the SMT recursive
         ;; lookup, rather than the executable evaluator's ground fast path.
         (smt-parameter 1)
         (builtin-call
          "unValueData"
          (list (vector 'con (cons 'data value-data)))))))
(define lookup-compiled
  (smt-compile-int-equal
   200 (list (symbolic-bytes "token_name")) lookup 7))
(unless lookup-compiled
  (error 'value-smoke "compiler rejected lookupCoin"))
(let ((result (solve-compiled-query lookup-compiled)))
  (display "Value lookup status: ")
  (write (and result (z3-result-status result)))
  (newline))
