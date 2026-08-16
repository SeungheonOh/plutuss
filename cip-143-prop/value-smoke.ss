;;; Minimal CIP-153 Value lowering smoke test used by the CIP-143 experiment.
(import (chezscheme)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt syntax)
        (prefix (plutuss smt compiler checked) checked:)
        (prefix (plutuss smt compiler evaluation) evaluation:)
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
         ;; Keep the token name symbolic so this exercises the bounded SMT
         ;; lookup DAG, rather than the executable evaluator's ground path.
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

;; Keep the Data symbolic in compiler IR while fixing its solver value.  This
;; gives a small semantic check of every bounded Value map operation without
;; accidentally taking the exact-ground builtin bridge.
(define (fixed-data-declaration name datum)
  (let ((declaration (symbolic-data name)))
    (symbolic-declaration-with-assumptions
     declaration
     (list
      (smt-eq
       (smt-sym (symbolic-declaration-name declaration))
       (smt-data-lit datum))))))

(define (singleton-value-data quantity)
  (list 'Map
        (list
         (cons (list 'B currency)
               (list 'Map
                     (list
                      (cons (list 'B token) (list 'I quantity))))))))

(define fixed-left (fixed-data-declaration "fixed_left" (singleton-value-data 7)))
(define fixed-right (fixed-data-declaration "fixed_right" (singleton-value-data -2)))
(define left-value (builtin-call "unValueData" (list (smt-parameter 1))))
(define right-value (builtin-call "unValueData" (list (smt-parameter 2))))
(define union-lookup
  (builtin-call
   "lookupCoin"
   (list
    (vector 'con (cons 'bytestring currency))
    (vector 'con (cons 'bytestring token))
    (builtin-call "unionValue" (list left-value right-value)))))
(define union-compiled
  (parameterize ((evaluation:current-value-builtin-unroll-limit 1))
    (smt-compile-int-equal
     200 (list fixed-left fixed-right) union-lookup 5)))
(let ((result (and union-compiled (solve-compiled-query union-compiled))))
  (display "Value union status: ")
  (write (and result (z3-result-status result)))
  (newline))

(define fixed-contained
  (fixed-data-declaration "fixed_contained" (singleton-value-data 5)))
(define contains-term
  (builtin-call
   "valueContains"
   (list
    (builtin-call "unValueData" (list (smt-parameter 1)))
    (builtin-call "unValueData" (list (smt-parameter 2))))))
(define contains-compiled
  (parameterize ((evaluation:current-value-builtin-unroll-limit 1))
    (smt-compile-bool-true
     200 (list fixed-left fixed-contained) contains-term)))
(let ((result
       (and contains-compiled (solve-compiled-query contains-compiled))))
  (display "Value contains status: ")
  (write (and result (z3-result-status result)))
  (newline))

(define insert-lookup
  (builtin-call
   "lookupCoin"
   (list
    (vector 'con (cons 'bytestring currency))
    (vector 'con (cons 'bytestring token))
    (builtin-call
     "insertCoin"
     (list
      (vector 'con (cons 'bytestring currency))
      (vector 'con (cons 'bytestring token))
      (vector 'con (cons 'integer 9))
      (builtin-call "unValueData" (list (smt-parameter 1))))))))
(define insert-compiled
  (parameterize ((evaluation:current-value-builtin-unroll-limit 1))
    (smt-compile-int-equal 200 (list fixed-left) insert-lookup 9)))
(let ((result (and insert-compiled (solve-compiled-query insert-compiled))))
  (display "Value insert status: ")
  (write (and result (z3-result-status result)))
  (newline))

;; The timeout query is intentionally separate from the ordinary result
;; query.  With a zero Value frontier, an arbitrary non-empty map can reach
;; timeout.  A one-entry lookup at frontier one cannot.
(define timeout-frontier
  (parameterize ((evaluation:current-value-builtin-unroll-limit 0))
    (checked:compile-unresolved-with-assertions-diagnostic
     200
     (list (symbolic-data "value_data_frontier"))
     '()
     (smt-normalize-term roundtrip))))
(let ((result
       (and timeout-frontier (solve-compiled-query timeout-frontier))))
  (display "Value zero-frontier timeout status: ")
  (write (and result (z3-result-status result)))
  (newline))

(define completed-lookup-frontier
  (parameterize ((evaluation:current-value-builtin-unroll-limit 1))
    (checked:compile-unresolved-with-assertions-diagnostic
     200
     (list (symbolic-bytes "lookup_token"))
     '()
     (smt-normalize-term lookup))))
(let ((result
       (and completed-lookup-frontier
            (solve-compiled-query completed-lookup-frontier))))
  (display "Value one-entry lookup timeout status: ")
  (write (and result (z3-result-status result)))
  (newline))
