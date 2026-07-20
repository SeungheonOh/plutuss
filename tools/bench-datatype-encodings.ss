;;; Benchmark Data-backed datatype encodings.
;;;
;;; Run from the repo root:
;;;   chez --script tools/bench-datatype-encodings.ss
;;; Requires the native libraries loaded by (plutuss builtins), like the other
;;; DSL runtime examples.
;;;
;;; Compares:
;;;   (plutuss dsl datatype)      -> Constr tag [fields...]
;;;   (plutuss dsl datatype-list) -> List [I tag, fields...]

(import (chezscheme))
(library-directories (list "src"))
(import (plutuss dsl)
        (plutuss dsl datatype)
        (plutuss dsl datatype-list)
        (plutuss state))

(define-plutus-type-Data ConstrBench
  (C0)
  (C1 a)
  (C2 a b)
  (C3 a b c))

(define-plutus-type-DataList ListBench
  (L0)
  (L1 a)
  (L2 a b)
  (L3 a b c))

(define (show-result label ast)
  (let ([value (uplc-eval ast)])
    (printf "~a\tcpu=~a\tmem=~a\tvalue=" label (get-cpu-spent) (get-mem-spent))
    (write value)
    (newline)))

(define c3
  (mkC3 (con data (I 10))
        (con data (I 20))
        (con data (I 30))))

(define l3
  (mkL3 (con data (I 10))
        (con data (I 20))
        (con data (I 30))))

(define c-match0
  (matchConstrBench
   ,mkC0
   (C0 () (con integer 0))))

(define l-match0
  (matchListBench
   ,mkL0
   (L0 () (con integer 0))))

(define c-match3-first
  (matchConstrBench
   ,c3
   (C3 ([x a])
       [(builtin unIData) ,x])))

(define l-match3-first
  (matchListBench
   ,l3
   (L3 ([x a])
       [(builtin unIData) ,x])))

(define c-match3-all
  (matchConstrBench
   ,c3
   (C3 ([x a] [y b] [z c])
       [(builtin addInteger)
        [(builtin addInteger) [(builtin unIData) ,x] [(builtin unIData) ,y]]
        [(builtin unIData) ,z]])))

(define l-match3-all
  (matchListBench
   ,l3
   (L3 ([x a] [y b] [z c])
       [(builtin addInteger)
        [(builtin addInteger) [(builtin unIData) ,x] [(builtin unIData) ,y]]
        [(builtin unIData) ,z]])))

(show-result "Constr mk0" mkC0)
(show-result "List   mk0" mkL0)
(show-result "Constr mk3" c3)
(show-result "List   mk3" l3)
(show-result "Constr match0" c-match0)
(show-result "List   match0" l-match0)
(show-result "Constr match3 first-field" c-match3-first)
(show-result "List   match3 first-field" l-match3-first)
(show-result "Constr match3 all-fields" c-match3-all)
(show-result "List   match3 all-fields" l-match3-all)
