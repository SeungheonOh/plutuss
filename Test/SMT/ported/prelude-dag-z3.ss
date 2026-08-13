(import (chezscheme)
        (plutuss dsl)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt solver)
        (plutuss smt syntax)
        (plutuss smt dag-render)
        (plutuss smt compiler declarations)
        (plutuss smt compiler prelude))

(include "Test/SMT/ported/test-support.ss")

;;; Ported from PreludeSlicing.lean and DagRender.lean.

(define (prelude-count expressions)
  (length (compiler-prelude-forms-for-assertions expressions)))

(check-equal 'full-prelude-count
             (length compiler-full-prelude-forms) 105)
(check-equal 'core-prelude-count
             (length compiler-core-prelude-forms) 9)
(check-equal 'empty-prelude (prelude-count '()) 0)
(check-equal 'literal-bool-prelude (prelude-count (list smt-true)) 0)
(check-equal 'integer-symbol-prelude
             (prelude-count
              (symbolic-declaration-assumptions (symbolic-integer "x"))) 0)
(check-equal 'bytes-validation-prelude
             (prelude-count
              (symbolic-declaration-assumptions (symbolic-bytes "x"))) 3)
(check-equal 'string-validation-prelude
             (prelude-count
              (symbolic-declaration-assumptions (symbolic-string "x"))) 4)
(check-equal 'data-validation-prelude
             (prelude-count
              (symbolic-declaration-assumptions (symbolic-data "x"))) 15)
(check-equal 'value-validation-prelude
             (prelude-count
              (symbolic-declaration-assumptions (symbolic-value "x"))) 15)
(check-equal 'bytes-literal-prelude
             (prelude-count (list (smt-bytes (bytevector 1)))) 1)
(check-equal 'string-literal-prelude
             (prelude-count (list (smt-string "x"))) 1)
(check-equal 'integer-division-prelude
             (prelude-count
              (list (smt-app "uplc_div"
                             (list (smt-int 7) (smt-int 2))))) 6)
(check-equal 'bytes-ordering-prelude
             (prelude-count
              (list (smt-app "bytes_le"
                             (list (smt-bytes (bytevector))
                                   (smt-bytes (bytevector)))))) 4)
(check-equal 'list-prelude
             (prelude-count
              (list (smt-app "vlist_length"
                             (list (smt-app "VNil" '()))))) 14)
(check-equal 'utf8-prelude
             (prelude-count
              (list (smt-app "uplc_encodeUtf8"
                             (list (smt-string "x"))))) 12)
(check-equal 'advanced-bytes-prelude
             (prelude-count
              (list (smt-app "uplc_countSetBits"
                             (list (smt-bytes (bytevector 1)))))) 47)
(check-equal 'exp-mod-prelude
             (prelude-count
              (list (smt-app "uplc_expModInteger"
                             (list (smt-int 2) (smt-int 3)
                                   (smt-int 5))))) 8)
(check-equal 'known-datatype-prelude
             (prelude-count
              (list (smt-app "VInt" (list (smt-int 1))))) 9)
(check-equal 'known-tester-prelude
             (prelude-count
              (list (smt-is-ctor
                     "VInt" (smt-app "VInt" (list (smt-int 1)))))) 9)
(check-equal 'unknown-helper-conservative-full-prelude
             (prelude-count
              (list (smt-app "future_unregistered_helper" '()))) 105)

(define (status-script declarations formula)
  (make-smt-command-script
   (append
    (compiler-prelude-commands-for-assertions (list formula))
    declarations
    (list (smt-assert formula) smt-check-sat))))

(define prelude-smoke-formulas
  (list
   (cons "coreless-bool" smt-true)
   (cons "bytes-validation"
         (smt-app "bytes_valid"
                  (list (smt-bytes (bytevector 0 255)))))
   (cons "string-validation"
         (smt-app "ustring_valid" (list (smt-string "A"))))
   (cons "data-validation"
         (smt-app "data_valid" (list (smt-data-lit (list 'I 1)))))
   (cons "integer-division"
         (smt-eq (smt-app "uplc_div" (list (smt-int 7) (smt-int 2)))
                 (smt-int 3)))
   (cons "bytes-ordering"
         (smt-app "bytes_le"
                  (list (smt-bytes (bytevector 1))
                        (smt-bytes (bytevector 1 2)))))
   (cons "list"
         (smt-eq (smt-app "vlist_length"
                          (list (smt-app "VNil" '())))
                 (smt-int 0)))
   (cons "utf8"
         (smt-eq (smt-app "uplc_encodeUtf8" (list (smt-string "A")))
                 (smt-bytes (bytevector 65))))
   (cons "advanced-bytes"
         (smt-eq (smt-app "uplc_countSetBits"
                          (list (smt-bytes (bytevector #x0f))))
                 (smt-int 4)))
   (cons "exp-mod"
         (smt-eq (smt-app "uplc_expModInteger"
                          (list (smt-int 2) (smt-int 10) (smt-int 17)))
                 (smt-int 4)))
   (cons "known-core-symbol"
         (smt-eq (smt-app "VInt" (list (smt-int 1)))
                 (smt-app "VInt" (list (smt-int 1)))))))

(for-each
 (lambda (entry)
   (expect-raw-z3-status
    (list 'prelude-smoke (car entry)) 'sat
    (smt-render-script (status-script '() (cdr entry)))))
 prelude-smoke-formulas)

(check-false
 'unknown-helper-z3-rejected
 (raw-z3-status
  (smt-render-script
   (status-script
    '() (smt-app "future_unregistered_helper" '())))))

;;; Pointer-sharing renderer equivalence and generated-name collision.
(define collision-shared
  (smt-add (smt-sym "moist.dag.0") (smt-sym "|moist.dag.1|")))
(define collision-expression
  (smt-eq collision-shared collision-shared))
(define shared-integer
  (let ((shared (smt-add (smt-int 20) (smt-int 22))))
    (smt-mul shared shared)))
(define shared-bytes
  (let ((shared
         (smt-seq-append (smt-bytes (bytevector 0 255))
                         (smt-bytes (bytevector 1 2)))))
    (smt-seq-append shared shared)))
(define shared-string
  (let ((shared (smt-seq-append (smt-string "λ") (smt-string "A"))))
    (smt-seq-append shared shared)))
(define shared-data
  (let* ((fields
          (smt-app "DCons"
                   (list (smt-data-lit (list 'I 1))
                         (smt-app "DNil" '()))))
         (shared
          (smt-app "DConstr" (list (smt-int 7) fields))))
    (smt-app "DList"
             (list (smt-app
                    "DCons"
                    (list shared
                          (smt-app
                           "DCons"
                           (list shared (smt-app "DNil" '())))))))))

(define dag-cases
  (list
   (list "collision"
         (list (smt-declare-const "moist.dag.0" 'int)
               (smt-declare-const "|moist.dag.1|" 'int))
         collision-expression)
   (list "integer" '() shared-integer)
   (list "bytes" '() shared-bytes)
   (list "string" '() shared-string)
   (list "data" '() shared-data)))

(define collision-rendered (smt-render-expr-dag-result collision-expression))
(check-equal 'collision-binding-count
             (smt-dag-render-bindings collision-rendered) 1)
(check-true 'collision-fresh-name
            (string-prefix? "(let ((|moist.dag.2|"
                            (smt-dag-render-text collision-rendered)))

(define (dag-equivalence-script declarations expression)
  (let* ((reference (smt-render-expr expression))
         (dag (smt-render-expr-dag expression))
         (formula-text
          (string-append "(assert (not (= " reference " " dag ")))\n"))
         (prelude-script
          (make-smt-command-script
           (append
            (compiler-prelude-commands-for-assertions (list expression))
            declarations))))
    (string-append (smt-render-script prelude-script)
                   formula-text "(check-sat)\n")))

(for-each
 (lambda (entry)
   (let* ((name (car entry))
          (declarations (cadr entry))
          (expression (caddr entry))
          (rendered (smt-render-expr-dag-result expression)))
     (check-true (list name 'has-sharing)
                 (> (smt-dag-render-bindings rendered) 0))
     (expect-raw-z3-status
      (list name 'reference-dag-equivalent) 'unsat
      (dag-equivalence-script declarations expression))))
 dag-cases)

(finish-tests "prelude-dag-z3")
