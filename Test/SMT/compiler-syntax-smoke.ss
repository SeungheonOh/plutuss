(import (chezscheme) (plutuss smt syntax) (plutuss smt compiler value)
        (plutuss smt compiler compaction)
        (plutuss smt compiler declarations)
        (plutuss smt compiler prelude-forms)
        (plutuss smt compiler evaluation))

(define (check label actual expected)
  (unless (equal? actual expected)
    (error 'compiler-syntax-smoke label actual expected)))

(check 'sanitize-ascii (smt-sanitize "x y") "$u$120_32_121")
(check 'negative-integer (smt-render-expr (smt-int -7)) "(- 7)")
(check 'unicode-string
       (smt-render-expr (smt-string "A"))
       "(seq.++ (as seq.empty UString) (seq.unit 65))")
(check 'neutral-add
       (smt-int-add (smt-int 0) (smt-sym "$u$120"))
       (smt-sym "$u$120"))
(check 'balanced-or
       (smt-render-expr
        (smt-any (list (smt-sym "a") (smt-sym "b")
                       (smt-sym "c") (smt-sym "d"))))
       "(or (or a b) (or c d))")
(check 'constant-list-length
       (known-symbolic-constant-list-length
        (symbolic-constant-from-uplc
         (cons '(list integer) '(1 2 3))))
       3)
(check 'compact-identical-atoms
       (length
        (compact-symbolic-outcomes
         (list (outcome-ok (smt-sym "p")
                           (sym-value-constant
                            (sym-constant-integer (smt-sym "x"))))
               (outcome-ok (smt-not (smt-sym "p"))
                           (sym-value-constant
                            (sym-constant-integer (smt-sym "x")))))))
       1)
(check 'declaration-name
       (symbolic-declaration-name (symbolic-integer "x"))
       "$u$120")
(unless (> (length compiler-prelude-forms) 50)
  (error 'compiler-syntax-smoke "structural Lean prelude was truncated"))
(check 'structural-prelude-head
       (car compiler-prelude-forms)
       '(define-sort Bytes () (Seq Int)))
(let ((outcomes
       (symbolic-evaluate
        10 '()
        (vector 'app
                (vector 'app (vector 'builtin 'addInteger)
                        (vector 'con (cons 'integer 2)))
                (vector 'con (cons 'integer 3))))))
  (check 'ground-add-outcome-count (length outcomes) 1)
  (check 'ground-add-value
         (symbolic-value-literal (outcome-value (car outcomes)))
         (cons 'integer 5)))

(display "compiler SMT syntax smoke checks passed\n")
