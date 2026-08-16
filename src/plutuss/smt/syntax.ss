;;; Portable SMT syntax and transparent SMT-LIB rendering.
;;;
;;; This is a direct data-only port of Moist.SMT.Syntax and Moist.SMT.Render.
;;; It deliberately knows nothing about refinement types, the symbolic UPLC
;;; evaluator, Z3 process management, or any soundness argument.
(library (plutuss smt syntax)
  (export
   ;; expressions
   smt-sym smt-int smt-bytes smt-data-lit smt-data-list-lit
   smt-data-pair-list-lit smt-const-list-lit smt-bool smt-string
   smt-app smt-ite smt-let smt-expr-tag smt-expr?
   call-with-smt-expression-sharing
   smt-known-val-constructors
   ;; exact CEK constants carried by ValList literals
   exact-const-integer exact-const-bytes exact-const-string
   exact-const-unit exact-const-bool exact-const-list
   exact-const-data-list exact-const-pair-data-list exact-const-pair
   exact-const-pair-data exact-const-data exact-const-array
   exact-const-g1 exact-const-g2 exact-const-ml
   exact-const? exact-const-tag exact-const-type
   smt-true smt-false smt-true? smt-false?
   smt-not smt-and smt-or smt-eq smt-ne
   smt-add smt-sub smt-mul smt-lt smt-le smt-gt smt-ge
   smt-all smt-any smt-is-ctor smt-seq-empty smt-seq-unit
   smt-seq-append smt-seq-length smt-seq-nth smt-seq-extract
   smt-same? smt-same-atom? smt-reflexive-eq
   smt-int-add smt-int-sub smt-int-mul
   smt-smart-not smt-smart-and smt-smart-or smt-smart-ite
   smt-simplify-bool
   ;; sorts and names
   smt-sort-render smt-sanitize
   ;; commands and scripts
   smt-form smt-raw smt-comment smt-set-logic smt-declare-const smt-declare-fun
   smt-define-fun smt-recursive-declaration smt-recursive-declaration?
   smt-recursive-declaration-name smt-recursive-declaration-arguments
   smt-recursive-declaration-sort smt-define-funs-rec
   smt-command-recursive-declarations smt-command-recursive-bodies
   smt-assert smt-check-sat smt-check-sat-using
   smt-get-model smt-get-value smt-command-tag smt-command-assertion
   make-smt-command-script smt-command-script? smt-script-commands
   smt-script-assertions
   ;; rendering
   smt-render-form smt-render-expr smt-render-command smt-render-script)
  (import (chezscheme))

  ;;; ---- Expression data -------------------------------------------------

  ;; Symbolic evaluation repeatedly joins the same path/value expressions.
  ;; Keep those compiler-created nodes as a DAG for the duration of one
  ;; evaluation. The cache is dynamically scoped, so public syntax values are
  ;; never retained across compiler calls and caller mutation cannot poison a
  ;; later compilation.
  (define-record-type
    (expression-sharing-cache make-expression-sharing-cache
                              expression-sharing-cache?)
    (fields
     (immutable symbols expression-sharing-cache-symbols)
     (immutable integers expression-sharing-cache-integers)
     (immutable applications expression-sharing-cache-applications)
     (immutable conditionals expression-sharing-cache-conditionals)
     (immutable lets expression-sharing-cache-lets)
     (immutable val-constructors expression-sharing-cache-val-constructors)
     (immutable val-list-heads expression-sharing-cache-val-list-heads)))

  (define current-expression-sharing-cache (make-parameter #f))

  (define (fresh-expression-sharing-cache)
    (make-expression-sharing-cache
     (make-hashtable string-hash string=?)
     (make-eqv-hashtable)
     (make-hashtable string-hash string=?)
     (make-eq-hashtable)
     (make-hashtable string-hash string=?)
     (make-eq-hashtable)
     (make-eq-hashtable)))

  (define (call-with-smt-expression-sharing thunk)
    (unless (procedure? thunk)
      (assertion-violation
       'call-with-smt-expression-sharing "expected a procedure" thunk))
    (if (current-expression-sharing-cache)
        (thunk)
        (parameterize
            ((current-expression-sharing-cache
              (fresh-expression-sharing-cache)))
          (thunk))))

  (define (intern-atom table key make)
    (or (hashtable-ref table key #f)
        (let ((result (make)))
          (hashtable-set! table key result)
          result)))

  ;; A trie keyed by child identity avoids hashing an already-large
  ;; expression structurally. Atom interning below makes equal symbolic names
  ;; and integers share identity before they become application children.
  (define (intern-expression-arguments table arguments make)
    (let loop ((current table) (remaining arguments))
      (let ((argument (car remaining)))
        (if (null? (cdr remaining))
            (or (hashtable-ref current argument #f)
                (let ((result (make)))
                  (hashtable-set! current argument result)
                  result))
            (let ((next
                   (or (hashtable-ref current argument #f)
                       (let ((fresh (make-eq-hashtable)))
                         (hashtable-set! current argument fresh)
                         fresh))))
              (loop next (cdr remaining)))))))

  (define (intern-application name arguments make)
    (let* ((cache (current-expression-sharing-cache))
           (by-name (expression-sharing-cache-applications cache))
           (by-arity
            (or (hashtable-ref by-name name #f)
                (let ((fresh (make-eqv-hashtable)))
                  (hashtable-set! by-name name fresh)
                  fresh)))
           (arity (length arguments)))
      (if (= arity 0)
          (or (hashtable-ref by-arity 0 #f)
              (let ((result (make)))
                (hashtable-set! by-arity 0 result)
                result))
          (let ((root
                 (or (hashtable-ref by-arity arity #f)
                     (let ((fresh (make-eq-hashtable)))
                       (hashtable-set! by-arity arity fresh)
                       fresh))))
            (intern-expression-arguments root arguments make)))))

  (define expression-shape-missing (list 'expression-shape-missing))

  (define (known-shape table expression)
    (let ((value (hashtable-ref table expression expression-shape-missing)))
      (and (not (eq? value expression-shape-missing)) value)))

  (define (known-shape-union left right)
    (and left right
         (fold-left
          (lambda (result constructor)
            (if (member constructor result)
                result
                (cons constructor result)))
          left right)))

  (define (smt-known-val-constructors expression)
    (let ((cache (current-expression-sharing-cache)))
      (and cache
           (known-shape
            (expression-sharing-cache-val-constructors cache)
            expression))))

  (define (known-val-list-heads expression)
    (let ((cache (current-expression-sharing-cache)))
      (and cache
           (known-shape
            (expression-sharing-cache-val-list-heads cache) expression))))

  (define (record-known-shape! table expression shape)
    (when shape (hashtable-set! table expression shape)))

  (define (exact-constant-val-constructor constant)
    (and (exact-const? constant)
         (case (exact-const-tag constant)
           ((integer) "VInt") ((bytestring) "VBytes")
           ((string) "VString") ((bool) "VBool") ((unit) "VUnit")
           ((const-list) "VList") ((data-list) "VDataList")
           ((pair-data-list) "VPairDataList") ((pair) "VPair")
           ((pair-data) "VPairData") ((data) "VData")
           ((array) "VArray") ((g1) "VG1") ((g2) "VG2")
           ((ml) "VMlResult")
           (else #f))))

  (define val-constructor-applications
    '("VInt" "VBytes" "VString" "VBool" "VUnit" "VList"
      "VDataList" "VPairDataList" "VPair" "VPairData" "VData"
      "VArray" "VG1" "VG2" "VMlResult" "VConstr"))

  (define (record-application-shape! name arguments result)
    (let ((cache (current-expression-sharing-cache)))
      (when cache
        (cond
         ((member name val-constructor-applications)
          (record-known-shape!
           (expression-sharing-cache-val-constructors cache)
           result (list name)))
         ((and (string=? name "VCons") (= (length arguments) 2))
          (record-known-shape!
           (expression-sharing-cache-val-list-heads cache)
           result (smt-known-val-constructors (car arguments))))
         ((and (string=? name "VNil") (null? arguments))
          (record-known-shape!
           (expression-sharing-cache-val-list-heads cache) result '()))
         ((and (string=? name "vhead") (= (length arguments) 1))
          (record-known-shape!
           (expression-sharing-cache-val-constructors cache)
           result (known-val-list-heads (car arguments))))))))

  (define (record-conditional-shape! result yes no)
    (let ((cache (current-expression-sharing-cache)))
      (when cache
        (record-known-shape!
         (expression-sharing-cache-val-constructors cache) result
         (known-shape-union
          (smt-known-val-constructors yes)
          (smt-known-val-constructors no)))
        (record-known-shape!
         (expression-sharing-cache-val-list-heads cache) result
         (known-shape-union
          (known-val-list-heads yes) (known-val-list-heads no))))))

  ;; Chez vectors are mutable by default.  These values cross library
  ;; boundaries, and several compiler-owned constants are shared.  Immutable
  ;; outer nodes prevent a caller from changing, for example, `smt-false`
  ;; into true before a checked compilation starts.
  (define (smt-sym name)
    (let ((cache (current-expression-sharing-cache)))
      (if cache
          (intern-atom
           (expression-sharing-cache-symbols cache) name
           (lambda () (immutable-vector 'sym name)))
          (immutable-vector 'sym name))))
  (define (smt-int value)
    (let ((cache (current-expression-sharing-cache)))
      (if cache
          (intern-atom
           (expression-sharing-cache-integers cache) value
           (lambda () (immutable-vector 'int value)))
          (immutable-vector 'int value))))
  (define (smt-bytes value)               (immutable-vector 'bytes value))
  (define (smt-data-lit value)            (immutable-vector 'data-lit value))
  (define (smt-data-list-lit value)       (immutable-vector 'data-list-lit value))
  (define (smt-data-pair-list-lit value)  (immutable-vector 'data-pair-list-lit value))
  (define (smt-const-list-lit value)
    (let ((result (immutable-vector 'const-list-lit value))
          (cache (current-expression-sharing-cache)))
      (when cache
        (record-known-shape!
         (expression-sharing-cache-val-list-heads cache) result
         (if (null? value)
             '()
             (let ((constructor
                    (exact-constant-val-constructor (car value))))
               (and constructor (list constructor))))))
      result))
  (define (smt-bool value)                (immutable-vector 'bool value))
  (define (smt-string value)              (immutable-vector 'string value))
  (define (literal-expression? expression tag)
    (and (vector? expression) (= (vector-length expression) 2)
         (eq? (vector-ref expression 0) tag)))

  (define (literal-data-kind expression kind)
    (and (literal-expression? expression 'data-lit)
         (let ((datum (vector-ref expression 1)))
           (and (pair? datum) (eq? (car datum) kind) datum))))

  (define (constructor-application? expression name arity)
    (and (vector? expression) (= (vector-length expression) 3)
         (eq? (vector-ref expression 0) 'app)
         (string=? (vector-ref expression 1) name)
         (= (length (vector-ref expression 2)) arity)))

  ;; Keep constructor projections over literal Data literal. Final UPLC uses
  ;; long head/tail/unConstr chains; leaving each projection opaque turns
  ;; concrete validator control flow into a symbolic path cross-product.
  (define (smt-app name arguments)
    (let ((first (and (pair? arguments) (car arguments))))
      (cond
       ((and (string=? name "dhead") (= (length arguments) 1)
             (constructor-application? first "DCons" 2))
        (car (vector-ref first 2)))
       ((and (string=? name "dtail") (= (length arguments) 1)
             (constructor-application? first "DCons" 2))
        (cadr (vector-ref first 2)))
       ((and (string=? name "dpKey") (= (length arguments) 1)
             (constructor-application? first "DPCons" 3))
        (car (vector-ref first 2)))
       ((and (string=? name "dpValue") (= (length arguments) 1)
             (constructor-application? first "DPCons" 3))
        (cadr (vector-ref first 2)))
       ((and (string=? name "dpTail") (= (length arguments) 1)
             (constructor-application? first "DPCons" 3))
        (caddr (vector-ref first 2)))
       ((and (string=? name "dataConstrTag") (= (length arguments) 1)
             (constructor-application? first "DConstr" 2))
        (car (vector-ref first 2)))
       ((and (string=? name "dataConstrFields") (= (length arguments) 1)
             (constructor-application? first "DConstr" 2))
        (cadr (vector-ref first 2)))
       ((and (string=? name "dataMapEntries") (= (length arguments) 1)
             (constructor-application? first "DMap" 1))
        (car (vector-ref first 2)))
       ((and (string=? name "dataListItems") (= (length arguments) 1)
             (constructor-application? first "DList" 1))
        (car (vector-ref first 2)))
       ((and (string=? name "dataInt") (= (length arguments) 1)
             (constructor-application? first "DI" 1))
        (car (vector-ref first 2)))
       ((and (string=? name "dataBytes") (= (length arguments) 1)
             (constructor-application? first "DB" 1))
        (car (vector-ref first 2)))
       ((and (string=? name "vhead") (= (length arguments) 1)
             (constructor-application? first "VCons" 2))
        (car (vector-ref first 2)))
       ((and (string=? name "vtail") (= (length arguments) 1)
             (constructor-application? first "VCons" 2))
        (cadr (vector-ref first 2)))
       ((and (= (length arguments) 1)
             (let ((entry
                    (assoc name
                           '(("unVInt" "VInt")
                             ("unVBytes" "VBytes")
                             ("unVString" "VString")
                             ("unVBool" "VBool")
                             ("unVList" "VList")
                             ("unVDataList" "VDataList")
                             ("unVPairDataList" "VPairDataList")
                             ("unVData" "VData")
                             ("unVArray" "VArray")
                             ("unVG1" "VG1")
                             ("unVG2" "VG2")
                             ("unVMlResult" "VMlResult")
                             ("nativeValue" "NativeOk")
                             ("nativeFuelPred" "NativeFuelS")))))
               (and entry
                    (constructor-application? first (cadr entry) 1))))
        (car (vector-ref first 2)))
       ((and (= (length arguments) 1)
             (let ((entry
                    (assoc name
                           '(("vfst" "VPair" 2 0)
                             ("vsnd" "VPair" 2 1)
                             ("pdfst" "VPairData" 2 0)
                             ("pdsnd" "VPairData" 2 1)
                             ("vConstrTag" "VConstr" 2 0)
                             ("vConstrFields" "VConstr" 2 1)))))
               (and entry
                    (constructor-application?
                     first (cadr entry) (caddr entry)))))
        (let ((entry
               (assoc name
                      '(("vfst" "VPair" 2 0)
                        ("vsnd" "VPair" 2 1)
                        ("pdfst" "VPairData" 2 0)
                        ("pdsnd" "VPairData" 2 1)
                        ("vConstrTag" "VConstr" 2 0)
                        ("vConstrFields" "VConstr" 2 1)))))
          (list-ref (vector-ref first 2) (cadddr entry))))
       ((and (string=? name "dhead") (= (length arguments) 1)
             (literal-expression? first 'data-list-lit)
             (pair? (vector-ref first 1)))
        (immutable-vector 'data-lit (car (vector-ref first 1))))
       ((and (string=? name "dtail") (= (length arguments) 1)
             (literal-expression? first 'data-list-lit)
             (pair? (vector-ref first 1)))
        (immutable-vector 'data-list-lit (cdr (vector-ref first 1))))
       ((and (string=? name "dpKey") (= (length arguments) 1)
             (literal-expression? first 'data-pair-list-lit)
             (pair? (vector-ref first 1)))
        (immutable-vector 'data-lit (caar (vector-ref first 1))))
       ((and (string=? name "dpValue") (= (length arguments) 1)
             (literal-expression? first 'data-pair-list-lit)
             (pair? (vector-ref first 1)))
        (immutable-vector 'data-lit (cdar (vector-ref first 1))))
       ((and (string=? name "dpTail") (= (length arguments) 1)
             (literal-expression? first 'data-pair-list-lit)
             (pair? (vector-ref first 1)))
        (immutable-vector 'data-pair-list-lit (cdr (vector-ref first 1))))
       ((and (string=? name "dataConstrTag") (= (length arguments) 1)
             (literal-data-kind first 'Constr))
        (immutable-vector 'int (cadr (literal-data-kind first 'Constr))))
       ((and (string=? name "dataConstrFields") (= (length arguments) 1)
             (literal-data-kind first 'Constr))
        (immutable-vector
         'data-list-lit (caddr (literal-data-kind first 'Constr))))
       ((and (string=? name "dataMapEntries") (= (length arguments) 1)
             (literal-data-kind first 'Map))
        (immutable-vector
         'data-pair-list-lit (cadr (literal-data-kind first 'Map))))
       ((and (string=? name "dataListItems") (= (length arguments) 1)
             (literal-data-kind first 'List))
        (immutable-vector
         'data-list-lit (cadr (literal-data-kind first 'List))))
       ((and (string=? name "dataInt") (= (length arguments) 1)
             (literal-data-kind first 'I))
        (immutable-vector 'int (cadr (literal-data-kind first 'I))))
       ((and (string=? name "dataBytes") (= (length arguments) 1)
             (literal-data-kind first 'B))
        (immutable-vector 'bytes (cadr (literal-data-kind first 'B))))
       (else
        (let* ((cache (current-expression-sharing-cache))
               (result
                (if cache
                    (intern-application
                     name arguments
                     (lambda () (immutable-vector 'app name arguments)))
                    (immutable-vector 'app name arguments))))
          (record-application-shape! name arguments result)
          result)))))
  (define (smt-ite condition yes no)
    (let* ((cache (current-expression-sharing-cache))
           (result
            (if cache
                (intern-expression-arguments
                 (expression-sharing-cache-conditionals cache)
                 (list condition yes no)
                 (lambda () (immutable-vector 'ite condition yes no)))
                (immutable-vector 'ite condition yes no))))
      (record-conditional-shape! result yes no)
      result))
  ;; A single structural SMT let is sufficient for compiler-owned local CSE.
  ;; Keeping it in the IR (rather than rendering an opaque fragment) lets the
  ;; checked output boundary validate its binder, value, body, and sort.
  (define (smt-let name value body)
    (let ((cache (current-expression-sharing-cache)))
      (if cache
          (let ((root
                 (or (hashtable-ref
                      (expression-sharing-cache-lets cache) name #f)
                     (let ((fresh (make-eq-hashtable)))
                       (hashtable-set!
                        (expression-sharing-cache-lets cache) name fresh)
                       fresh))))
            (intern-expression-arguments
             root (list value body)
             (lambda () (immutable-vector 'let name value body))))
          (immutable-vector 'let name value body))))

  ;; A ValList contains complete CEK Const values.  Generic lists and arrays
  ;; retain their recursive BuiltinType even when empty; otherwise mkCons,
  ;; writeBits, array indexing, and nested containers cannot reproduce CEK
  ;; type checks.  Data-specialized constructors remain compact internal
  ;; representations of the corresponding canonical BuiltinTypes.
  (define (exact-const-integer value)       (immutable-vector 'integer value))
  (define (exact-const-bytes value)         (immutable-vector 'bytestring value))
  (define (exact-const-string value)        (immutable-vector 'string value))
  (define exact-const-unit                  (immutable-vector 'unit))
  (define (exact-const-bool value)          (immutable-vector 'bool value))
  (define (exact-const-list element-type values)
    (immutable-vector 'const-list values element-type))
  (define (exact-const-data-list values)    (immutable-vector 'data-list values))
  (define (exact-const-pair-data-list vals) (immutable-vector 'pair-data-list vals))
  (define (exact-const-pair first second)   (immutable-vector 'pair first second))
  (define (exact-const-pair-data first second)
    (immutable-vector 'pair-data first second))
  (define (exact-const-data value)          (immutable-vector 'data value))
  (define (exact-const-array element-type values)
    (immutable-vector 'array values element-type))
  (define exact-const-g1                    (immutable-vector 'g1))
  (define exact-const-g2                    (immutable-vector 'g2))
  (define exact-const-ml                    (immutable-vector 'ml))

  (define exact-const-tags
    '(integer bytestring string unit bool const-list data-list
      pair-data-list pair pair-data data array g1 g2 ml))

  (define (exact-const? value)
    (and (vector? value)
         (> (vector-length value) 0)
         (memq (vector-ref value 0) exact-const-tags)
         #t))

  (define (exact-const-tag value)
    (unless (exact-const? value)
      (assertion-violation 'exact-const-tag
                           "expected an exact CEK constant" value))
    (vector-ref value 0))

  (define (exact-const-type value)
    (case (exact-const-tag value)
      ((integer) 'integer)
      ((bytestring) 'bytestring)
      ((string) 'string)
      ((unit) 'unit)
      ((bool) 'bool)
      ((const-list) (list 'list (vector-ref value 2)))
      ((data-list) '(list data))
      ((pair-data-list) '(list (pair data data)))
      ((pair)
       (list 'pair
             (exact-const-type (vector-ref value 1))
             (exact-const-type (vector-ref value 2))))
      ((pair-data) '(pair data data))
      ((data) 'data)
      ((array) (list 'array (vector-ref value 2)))
      ((g1) 'g1)
      ((g2) 'g2)
      ((ml) 'ml)
      (else
       (assertion-violation 'exact-const-type
                            "constant has no UPLC BuiltinType" value))))

  (define smt-true (smt-bool #t))
  (define smt-false (smt-bool #f))

  (define expression-tags
    '(sym int bytes data-lit data-list-lit data-pair-list-lit
      const-list-lit bool string app ite let))

  (define (smt-expr? expression)
    (and (vector? expression)
         (> (vector-length expression) 0)
         (memq (vector-ref expression 0) expression-tags)
         #t))

  (define (smt-expr-tag expression)
    (unless (smt-expr? expression)
      (assertion-violation 'smt-expr-tag "expected an SMT expression" expression))
    (vector-ref expression 0))

  (define (smt-true? expression)
    (and (smt-expr? expression)
         (eq? (vector-ref expression 0) 'bool)
         (eq? (vector-ref expression 1) #t)))

  (define (smt-false? expression)
    (and (smt-expr? expression)
         (eq? (vector-ref expression 0) 'bool)
         (eq? (vector-ref expression 1) #f)))

  ;; These constructors intentionally have exactly the asymmetric reduction
  ;; rules of Moist.SMT.Expr.  In particular, equality and ite remain opaque.
  (define (smt-not expression)
    (cond ((smt-true? expression) smt-false)
          ((smt-false? expression) smt-true)
          (else (smt-app "not" (list expression)))))

  (define (smt-and left right)
    (cond ((smt-false? left) smt-false)
          ((smt-true? left) right)
          ((smt-false? right) smt-false)
          ((smt-true? right) left)
          (else (smt-app "and" (list left right)))))

  (define (smt-or left right)
    (cond ((smt-true? left) smt-true)
          ((smt-false? left) right)
          ((smt-true? right) smt-true)
          ((smt-false? right) left)
          (else (smt-app "or" (list left right)))))

  (define (smt-eq left right)  (smt-app "=" (list left right)))
  (define (smt-ne left right)  (smt-not (smt-eq left right)))
  (define (smt-add left right) (smt-app "+" (list left right)))
  (define (smt-sub left right) (smt-app "-" (list left right)))
  (define (smt-mul left right) (smt-app "*" (list left right)))
  (define (smt-lt left right)  (smt-app "<" (list left right)))
  (define (smt-le left right)  (smt-app "<=" (list left right)))
  (define (smt-gt left right)  (smt-app ">" (list left right)))
  (define (smt-ge left right)  (smt-app ">=" (list left right)))

  (define (smt-all expressions)
    (cond ((null? expressions) smt-true)
          ((null? (cdr expressions)) (car expressions))
          (else (fold-left smt-and (car expressions) (cdr expressions)))))

  ;; Pair rounds keep disjunction depth logarithmic without duplicating terms.
  (define (or-pair-round expressions)
    (cond ((null? expressions) '())
          ((null? (cdr expressions)) expressions)
          (else
           (cons (smt-or (car expressions) (cadr expressions))
                 (or-pair-round (cddr expressions))))))

  (define (smt-any expressions)
    (cond ((null? expressions) smt-false)
          ((null? (cdr expressions)) (car expressions))
          (else (smt-any (or-pair-round expressions)))))

  (define (literal-constructor expression)
    (case (smt-expr-tag expression)
      ((data-lit)
       (let ((datum (vector-ref expression 1)))
         (and (pair? datum)
              (case (car datum)
                ((Constr) "DConstr") ((Map) "DMap") ((List) "DList")
                ((I) "DI") ((B) "DB") (else #f)))))
      ((data-list-lit)
       (if (null? (vector-ref expression 1)) "DNil" "DCons"))
      ((data-pair-list-lit)
       (if (null? (vector-ref expression 1)) "DPNil" "DPCons"))
      ((const-list-lit)
       (if (null? (vector-ref expression 1)) "VNil" "VCons"))
      ((app)
       (let ((name (vector-ref expression 1)))
         (and
          (member
           name
           '("DConstr" "DMap" "DList" "DI" "DB" "DNil" "DCons"
             "DPNil" "DPCons" "VInt" "VBytes" "VString" "VBool"
             "VUnit" "VList" "VDataList" "VPairDataList" "VPair"
             "VPairData" "VData" "VArray" "VG1" "VG2" "VMlResult"
             "VConstr" "VNil" "VCons" "NativeOk" "NativeError"
             "NativeTimeout" "NativeFuelZ" "NativeFuelS"))
          name)))
      (else #f)))

  (define (constructor-family constructor)
    (cond
     ((member constructor '("DConstr" "DMap" "DList" "DI" "DB"))
      'data)
     ((member constructor '("DNil" "DCons")) 'data-list)
     ((member constructor '("DPNil" "DPCons")) 'data-pair-list)
     ((member constructor '("VNil" "VCons")) 'val-list)
     ((member constructor
              '("VInt" "VBytes" "VString" "VBool" "VUnit" "VList"
                "VDataList" "VPairDataList" "VPair" "VPairData"
                "VData" "VArray" "VG1" "VG2" "VMlResult" "VConstr"))
      'val)
     ((member constructor '("NativeOk" "NativeError" "NativeTimeout"))
      'native-result)
     ((member constructor '("NativeFuelZ" "NativeFuelS")) 'native-fuel)
     (else #f)))

  (define (constructor-family-members family)
    (case family
      ((data) '("DConstr" "DMap" "DList" "DI" "DB"))
      ((data-list) '("DNil" "DCons"))
      ((data-pair-list) '("DPNil" "DPCons"))
      ((val-list) '("VNil" "VCons"))
      ((val)
       '("VInt" "VBytes" "VString" "VBool" "VUnit" "VList"
         "VDataList" "VPairDataList" "VPair" "VPairData" "VData"
         "VArray" "VG1" "VG2" "VMlResult" "VConstr"))
      ((native-result) '("NativeOk" "NativeError" "NativeTimeout"))
      ((native-fuel) '("NativeFuelZ" "NativeFuelS"))
      (else '())))

  (define (smt-is-ctor constructor expression)
    (let ((known (literal-constructor expression)))
      (if (and known
               (eq? (constructor-family known)
                    (constructor-family constructor)))
          (smt-bool (string=? known constructor))
          (smt-app (string-append "(_ is " constructor ")")
                   (list expression)))))

  (define (smt-seq-empty sort)
    (smt-sym (string-append "(as seq.empty " sort ")")))
  (define (smt-seq-unit expression) (smt-app "seq.unit" (list expression)))
  (define (smt-seq-append left right) (smt-app "seq.++" (list left right)))
  (define (smt-seq-length expression) (smt-app "seq.len" (list expression)))
  (define (smt-seq-nth sequence index) (smt-app "seq.nth" (list sequence index)))
  (define (smt-seq-extract sequence start length)
    (smt-app "seq.extract" (list sequence start length)))

  ;;; ---- Exact syntactic checks and typed arithmetic ---------------------

  ;; Fuel is a total work budget for this optimization, not merely a depth
  ;; bound.  A depth-only bound can still visit exponentially many nodes when
  ;; compiler-created DAGs are compared after Value-map operations.
  (define (smt-same? fuel left right)
    (let ((remaining fuel)
          (seen (make-eq-hashtable)))
      (define (seen-pair? left right)
        (let ((rights (hashtable-ref seen left #f)))
          (and rights (hashtable-ref rights right #f))))
      (define (record-pair! left right)
        (let ((rights (or (hashtable-ref seen left #f)
                          (let ((table (make-eq-hashtable)))
                            (hashtable-set! seen left table)
                            table))))
          (hashtable-set! rights right #t)))
      (define (same-list? left right)
        (cond ((null? left) (null? right))
              ((null? right) #f)
              (else
               (and (same? (car left) (car right))
                    (same-list? (cdr left) (cdr right))))))
      (define (same? left right)
        (cond
         ((eq? left right) #t)
         ((or (= remaining 0)
              (not (smt-expr? left)) (not (smt-expr? right))) #f)
         ((seen-pair? left right) #t)
         (else
          (set! remaining (- remaining 1))
          (record-pair! left right)
          (let ((lt (vector-ref left 0)) (rt (vector-ref right 0)))
            (and
             (eq? lt rt)
             (case lt
               ((sym int bytes data-lit data-list-lit data-pair-list-lit
                 const-list-lit bool string)
                (equal? (vector-ref left 1) (vector-ref right 1)))
               ((app)
                (and (string=? (vector-ref left 1) (vector-ref right 1))
                     (same-list? (vector-ref left 2)
                                 (vector-ref right 2))))
               ((ite)
                (and (same? (vector-ref left 1) (vector-ref right 1))
                     (same? (vector-ref left 2) (vector-ref right 2))
                     (same? (vector-ref left 3) (vector-ref right 3))))
               ((let)
                (and (string=? (vector-ref left 1) (vector-ref right 1))
                     (same? (vector-ref left 2) (vector-ref right 2))
                     (same? (vector-ref left 3) (vector-ref right 3))))
               (else #f)))))))
      (same? left right)))

  (define (smt-same-atom? left right)
    (and (smt-expr? left) (smt-expr? right)
         (eq? (vector-ref left 0) (vector-ref right 0))
         (memq (vector-ref left 0)
               '(sym int bytes data-lit data-list-lit data-pair-list-lit
                 const-list-lit bool string))
         (equal? (vector-ref left 1) (vector-ref right 1))))

  (define (smt-reflexive-eq left right)
    (if (smt-same? 128 left right) smt-true (smt-eq left right)))

  (define (integer-literal=? expression value)
    (and (smt-expr? expression)
         (eq? (vector-ref expression 0) 'int)
         (= (vector-ref expression 1) value)))

  (define (smt-int-add left right)
    (cond ((integer-literal=? left 0) right)
          ((integer-literal=? right 0) left)
          (else (smt-add left right))))

  (define (smt-int-sub left right)
    (if (integer-literal=? right 0) left (smt-sub left right)))

  (define (smt-int-mul left right)
    (cond ((or (integer-literal=? left 0) (integer-literal=? right 0))
           (smt-int 0))
          ((integer-literal=? left 1) right)
          ((integer-literal=? right 1) left)
          (else (smt-mul left right))))

  ;;; ---- Optional query-boundary Boolean normalization -------------------

  (define (exact-app? expression head arity)
    (and (smt-expr? expression)
         (eq? (vector-ref expression 0) 'app)
         (string=? (vector-ref expression 1) head)
         (= (length (vector-ref expression 2)) arity)))

  (define (smt-smart-not expression)
    (cond ((smt-true? expression) smt-false)
          ((smt-false? expression) smt-true)
          ((exact-app? expression "not" 1) (car (vector-ref expression 2)))
          (else (smt-app "not" (list expression)))))

  (define (smart-same? left right)
    (or (eq? left right) (smt-same? 256 left right)))

  ;; Datatype testers form exact, exhaustive partitions. Symbolic evaluation
  ;; of polymorphic UPLC case builtins naturally produces Boolean joins such
  ;; as
  ;;
  ;;   is-DConstr(d) || is-DMap(d) || is-DList(d) || is-DI(d) || is-DB(d)
  ;;
  ;; and the same partition under a common path guard. Leaving those joins in
  ;; the final query makes Z3 repeatedly rediscover a fact already stated by
  ;; the datatype declaration. The compact records below recognize only pure
  ;; tester disjunctions (optionally conjoined with one identical guard), so
  ;; this does not perform untyped propositional guessing.
  (define all-constructor-families
    '(data data-list data-pair-list val-list val native-result native-fuel))

  (define (constructor-tester-info expression)
    (and (smt-expr? expression)
         (eq? (smt-expr-tag expression) 'app)
         (= (length (vector-ref expression 2)) 1)
         (let ((head (vector-ref expression 1)))
           (let find-family ((families all-constructor-families))
             (and
              (pair? families)
              (let* ((family (car families))
                     (constructor
                      (find
                       (lambda (candidate)
                         (string=?
                          head
                          (string-append "(_ is " candidate ")")))
                       (constructor-family-members family))))
                (if constructor
                    (vector family
                            (car (vector-ref expression 2))
                            (list constructor))
                    (find-family (cdr families)))))))))

  (define (constructor-name-union left right)
    (fold-left
     (lambda (result constructor)
       (if (member constructor result) result
           (append result (list constructor))))
     left right))

  (define (merge-constructor-cover left right)
    (and left right
         (eq? (vector-ref left 0) (vector-ref right 0))
         (smart-same? (vector-ref left 1) (vector-ref right 1))
         (vector
          (vector-ref left 0)
          (vector-ref left 1)
          (constructor-name-union
           (vector-ref left 2) (vector-ref right 2)))))

  (define (constructor-cover-info expression)
    (or
     (constructor-tester-info expression)
     (and
      (exact-app? expression "or" 2)
      (let ((arguments (vector-ref expression 2)))
        (merge-constructor-cover
         (constructor-cover-info (car arguments))
         (constructor-cover-info (cadr arguments)))))))

  ;; #(guard family subject constructors)
  (define (guarded-constructor-cover-info expression)
    (let ((pure (constructor-cover-info expression)))
      (if pure
          (vector smt-true
                  (vector-ref pure 0)
                  (vector-ref pure 1)
                  (vector-ref pure 2))
          (cond
           ((exact-app? expression "and" 2)
            (let* ((arguments (vector-ref expression 2))
                   (left-cover (constructor-cover-info (car arguments)))
                   (right-cover (constructor-cover-info (cadr arguments))))
              (cond
               ((and left-cover (not right-cover))
                (vector
                 (cadr arguments)
                 (vector-ref left-cover 0)
                 (vector-ref left-cover 1)
                 (vector-ref left-cover 2)))
               ((and right-cover (not left-cover))
                (vector
                 (car arguments)
                 (vector-ref right-cover 0)
                 (vector-ref right-cover 1)
                 (vector-ref right-cover 2)))
               (else #f))))
           ((exact-app? expression "or" 2)
            (let* ((arguments (vector-ref expression 2))
                   (left (guarded-constructor-cover-info (car arguments)))
                   (right (guarded-constructor-cover-info (cadr arguments))))
              (and left right
                   (smart-same? (vector-ref left 0) (vector-ref right 0))
                   (eq? (vector-ref left 1) (vector-ref right 1))
                   (smart-same? (vector-ref left 2) (vector-ref right 2))
                   (vector
                    (vector-ref left 0)
                    (vector-ref left 1)
                    (vector-ref left 2)
                    (constructor-name-union
                     (vector-ref left 3) (vector-ref right 3))))))
           (else #f)))))

  (define (constructor-cover-complete? family constructors)
    (let ((members (constructor-family-members family)))
      (and (pair? members)
           (for-all (lambda (constructor)
                      (member constructor constructors))
                    members))))

  (define (constructor-or-simplification left right)
    (let ((combined
           (guarded-constructor-cover-info (smt-or left right))))
      (and combined
           (constructor-cover-complete?
            (vector-ref combined 1) (vector-ref combined 3))
           (vector-ref combined 0))))

  (define (positive-constructor-fact expression)
    (or
     (constructor-tester-info expression)
     (and
      (exact-app? expression "and" 2)
      (let ((arguments (vector-ref expression 2)))
        (or (positive-constructor-fact (car arguments))
            (positive-constructor-fact (cadr arguments)))))))

  ;; Simplify a Boolean expression under one constructor fact entailed by a
  ;; sibling conjunction. Distinct testers of one datatype are disjoint, so a
  ;; fact such as `is-DList(d)` immediately discharges guards like
  ;; `not (path && is-DConstr(d))`. This is the other large pattern produced by
  ;; chooseData after its exhaustive success paths have been compacted.
  (define (simplify-under-constructor fact expression)
    (let ((cache (make-eq-hashtable))
          (missing (list 'simplify-under-constructor-missing)))
      (define (simplify current)
        (let ((cached (hashtable-ref cache current missing)))
          (if (not (eq? cached missing))
              cached
              (let* ((tester (constructor-tester-info current))
                     (result
                      (cond
                       ((and tester
                             (eq? (vector-ref tester 0)
                                  (vector-ref fact 0))
                             (smart-same? (vector-ref tester 1)
                                          (vector-ref fact 1)))
                        (smt-bool
                         (string=? (car (vector-ref tester 2))
                                   (car (vector-ref fact 2)))))
                       ((exact-app? current "not" 1)
                        (let* ((argument (car (vector-ref current 2)))
                               (next (simplify argument)))
                          (if (eq? next argument) current
                              (smt-smart-not next))))
                       ((exact-app? current "and" 2)
                        (let* ((arguments (vector-ref current 2))
                               (left (car arguments))
                               (right (cadr arguments))
                               (next-left (simplify left))
                               (next-right (simplify right)))
                          (if (and (eq? next-left left)
                                   (eq? next-right right))
                              current
                              (smt-smart-and next-left next-right))))
                       ((exact-app? current "or" 2)
                        (let* ((arguments (vector-ref current 2))
                               (left (car arguments))
                               (right (cadr arguments))
                               (next-left (simplify left))
                               (next-right (simplify right)))
                          (if (and (eq? next-left left)
                                   (eq? next-right right))
                              current
                              (smt-smart-or next-left next-right))))
                       (else current))))
                (hashtable-set! cache current result)
                result))))
      (simplify expression)))

  (define (constructor-and-simplification left right)
    (let ((left-fact (positive-constructor-fact left))
          (right-fact (positive-constructor-fact right)))
      (cond
       (left-fact
        (let ((simplified (simplify-under-constructor left-fact right)))
          (and (not (eq? simplified right))
               (smt-smart-and left simplified))))
       (right-fact
        (let ((simplified (simplify-under-constructor right-fact left)))
          (and (not (eq? simplified left))
               (smt-smart-and simplified right))))
       (else #f))))

  ;; chooseData error propagation commonly produces a conjunction such as
  ;;
  ;;   not (g and is-DConstr(d))
  ;;   and not (g and is-DMap(d))
  ;;   and not (g and is-DList(d))
  ;;   and not (g and is-DI(d))
  ;;
  ;; Since Data constructors are exhaustive, this is exactly
  ;; `not g or is-DB(d)`.  Recognize the same typed partition for every SMT
  ;; datatype family.  The guard and tested subject must be identical; no
  ;; propositional or untyped inference is involved.
  ;; Result shape: #(guard family subject excluded-constructors).
  (define (guarded-negative-constructor-info expression)
    (and
     (exact-app? expression "not" 1)
     (let ((inner (car (vector-ref expression 2))))
       (or
        (let ((tester (constructor-tester-info inner)))
          (and tester
               (vector smt-true
                       (vector-ref tester 0)
                       (vector-ref tester 1)
                       (vector-ref tester 2))))
        (and
         (exact-app? inner "and" 2)
         (let* ((arguments (vector-ref inner 2))
                (left (car arguments))
                (right (cadr arguments))
                (left-tester (constructor-tester-info left))
                (right-tester (constructor-tester-info right)))
           (cond
            ((and left-tester (not right-tester))
             (vector right
                     (vector-ref left-tester 0)
                     (vector-ref left-tester 1)
                     (vector-ref left-tester 2)))
            ((and right-tester (not left-tester))
             (vector left
                     (vector-ref right-tester 0)
                     (vector-ref right-tester 1)
                     (vector-ref right-tester 2)))
            (else #f))))))))

  (define (merge-guarded-negative-covers left right)
    (and left right
         (smart-same? (vector-ref left 0) (vector-ref right 0))
         (eq? (vector-ref left 1) (vector-ref right 1))
         (smart-same? (vector-ref left 2) (vector-ref right 2))
         (vector
          (vector-ref left 0)
          (vector-ref left 1)
          (vector-ref left 2)
          (constructor-name-union
           (vector-ref left 3) (vector-ref right 3)))))

  (define (guarded-negative-constructor-cover-info expression)
    (or
     (guarded-negative-constructor-info expression)
     (and
      (exact-app? expression "and" 2)
      (let ((arguments (vector-ref expression 2)))
        (merge-guarded-negative-covers
         (guarded-negative-constructor-cover-info (car arguments))
         (guarded-negative-constructor-cover-info (cadr arguments)))))))

  (define (guarded-negative-and-simplification left right)
    (let ((combined
           (guarded-negative-constructor-cover-info
            (smt-and left right))))
      (and
       combined
       (let* ((family (vector-ref combined 1))
              (members (constructor-family-members family))
              (excluded (vector-ref combined 3))
              (missing
               (filter (lambda (constructor)
                         (not (member constructor excluded)))
                       members)))
         (cond
          ((null? missing)
           (smt-smart-not (vector-ref combined 0)))
          ((null? (cdr missing))
           (smt-smart-or
            (smt-smart-not (vector-ref combined 0))
            (smt-is-ctor
             (car missing) (vector-ref combined 2))))
          (else #f))))))

  (define (smart-complements? left right)
    (or (and (exact-app? left "not" 1)
             (smart-same? (car (vector-ref left 2)) right))
        (and (exact-app? right "not" 1)
             (smart-same? left (car (vector-ref right 2))))))

  (define (binary-arguments expression head)
    (and (exact-app? expression head 2)
         (vector-ref expression 2)))

  (define (smt-smart-and left right)
    (cond ((or (smt-false? left) (smt-false? right)) smt-false)
          ((smt-true? left) right)
          ((smt-true? right) left)
          ((smart-same? left right) left)
          ((smart-complements? left right) smt-false)
          ((guarded-negative-and-simplification left right)
           => (lambda (result) result))
          ((constructor-and-simplification left right)
           => (lambda (result) result))
          ((let ((parts (binary-arguments right "or")))
             (and parts
                  (cond
                   ((smart-same? left (car parts)) left)
                   ((smart-same? left (cadr parts)) left)
                   ((smart-complements? left (car parts))
                    (smt-smart-and left (cadr parts)))
                   ((smart-complements? left (cadr parts))
                    (smt-smart-and left (car parts)))
                   (else #f)))))
          ((let ((parts (binary-arguments left "or")))
             (and parts (not (binary-arguments right "or"))
                  (smt-smart-and right left))))
          (else (smt-app "and" (list left right)))))

  (define (smt-smart-or left right)
    (cond ((or (smt-true? left) (smt-true? right)) smt-true)
          ((smt-false? left) right)
          ((smt-false? right) left)
          ((smart-same? left right) left)
          ((smart-complements? left right) smt-true)
          ((constructor-or-simplification left right) => (lambda (result) result))
          ((let ((parts (binary-arguments right "and")))
             (and parts
                  (cond
                   ((smart-same? left (car parts)) left)
                   ((smart-same? left (cadr parts)) left)
                   ((smart-complements? left (car parts))
                    (smt-smart-or left (cadr parts)))
                   ((smart-complements? left (cadr parts))
                    (smt-smart-or left (car parts)))
                   (else #f)))))
          ((let ((parts (binary-arguments left "and")))
             (and parts (not (binary-arguments right "and"))
                  (smt-smart-or right left))))
          (else (smt-app "or" (list left right)))))

  (define (smt-smart-ite condition yes no)
    (cond ((smt-true? condition) yes)
          ((smt-false? condition) no)
          ((smart-same? yes no) yes)
          ((and (smt-true? yes) (smt-false? no)) condition)
          ((and (smt-false? yes) (smt-true? no)) (smt-smart-not condition))
          ((smt-true? yes) (smt-smart-or condition no))
          ((smt-false? no) (smt-smart-and condition yes))
          ((smt-false? yes) (smt-smart-and (smt-smart-not condition) no))
          ((smt-true? no) (smt-smart-or (smt-smart-not condition) yes))
          (else (smt-ite condition yes no))))

  (define (smt-simplify-bool expression)
    ;; Compiler expressions are hash-consed DAGs.  A plain recursive walk
    ;; revisits a shared path once per incoming edge and can therefore take
    ;; exponential time on the joins produced by symbolic evaluation.
    (let ((cache (make-eq-hashtable))
          (missing (list 'smt-simplify-bool-missing)))
      (define (simplify current)
        (let ((cached (hashtable-ref cache current missing)))
          (if (not (eq? cached missing))
              cached
              (let ((result
                     (cond
                      ((exact-app? current "not" 1)
                       (smt-smart-not
                        (simplify (car (vector-ref current 2)))))
                      ((exact-app? current "and" 2)
                       (smt-smart-and
                        (simplify (car (vector-ref current 2)))
                        (simplify (cadr (vector-ref current 2)))))
                      ((exact-app? current "or" 2)
                       (smt-smart-or
                        (simplify (car (vector-ref current 2)))
                        (simplify (cadr (vector-ref current 2)))))
                      ((and (smt-expr? current)
                            (eq? (vector-ref current 0) 'ite))
                       (smt-smart-ite
                        (simplify (vector-ref current 1))
                        (simplify (vector-ref current 2))
                        (simplify (vector-ref current 3))))
                      (else current))))
                (hashtable-set! cache current result)
                result))))
      (simplify expression)))

  ;;; ---- Sorts and external names ----------------------------------------

  (define (smt-sort-render sort)
    (case sort
      ((bool) "Bool")
      ((int) "Int")
      ((string) "UString")
      ((bytes) "Bytes")
      ((data) "Data")
      ((data-list) "DataList")
      ((data-pair-list) "DataPairList")
      ((val) "Val")
      ((val-list) "ValList")
      ((native-result) "NativeRecResult")
      ((native-fuel) "NativeFuel")
      ((g1) "G1")
      ((g2) "G2")
      ((ml) "MlResult")
      (else
       (if (string? sort) sort
           (assertion-violation 'smt-sort-render "unknown SMT sort" sort)))))

  (define (smt-sanitize name)
    (unless (string? name)
      (assertion-violation 'smt-sanitize "expected a string" name))
    (string-append
     "$u$"
     (let loop ((characters (string->list name)) (first? #t) (parts '()))
       (if (null? characters)
           (apply string-append (reverse parts))
           (loop (cdr characters) #f
                 (cons (number->string (char->integer (car characters)))
                       (if first? parts (cons "_" parts))))))))

  ;;; ---- Typed command AST ------------------------------------------------

  ;; Fully structural SMT-LIB command.  The fixed compiler prelude uses this
  ;; representation; `raw` exists only for compatibility and is rejected by
  ;; the checked production boundary.
  (define (smt-form form)                        (immutable-vector 'form form))
  (define (smt-raw text)                         (immutable-vector 'raw text))
  (define (smt-comment text)                     (immutable-vector 'comment text))
  (define (smt-set-logic logic)                  (immutable-vector 'set-logic logic))
  (define (smt-declare-const name sort)          (immutable-vector 'declare-const name sort))
  (define (smt-declare-fun name arguments sort)  (immutable-vector 'declare-fun name arguments sort))
  (define (smt-define-fun name arguments sort body)
    (immutable-vector 'define-fun name arguments sort body))
  (define (smt-recursive-declaration name arguments sort)
    (immutable-vector 'recursive-declaration name arguments sort))
  (define (smt-recursive-declaration? declaration)
    (and (vector? declaration) (= (vector-length declaration) 4)
         (eq? (vector-ref declaration 0) 'recursive-declaration)))
  (define (smt-recursive-declaration-name declaration)
    (vector-ref declaration 1))
  (define (smt-recursive-declaration-arguments declaration)
    (vector-ref declaration 2))
  (define (smt-recursive-declaration-sort declaration)
    (vector-ref declaration 3))
  (define (smt-define-funs-rec declarations bodies)
    (immutable-vector 'define-funs-rec declarations bodies))
  (define (smt-command-recursive-declarations command)
    (and (vector? command) (= (vector-length command) 3)
         (eq? (vector-ref command 0) 'define-funs-rec)
         (vector-ref command 1)))
  (define (smt-command-recursive-bodies command)
    (and (vector? command) (= (vector-length command) 3)
         (eq? (vector-ref command 0) 'define-funs-rec)
         (vector-ref command 2)))
  (define (smt-assert expression)                (immutable-vector 'assert expression))
  (define smt-check-sat                          (immutable-vector 'check-sat))
  ;; Tactics are SMT-LIB S-expressions too.  Keep them structural for the
  ;; same reason as the prelude: validation must inspect the actual syntax
  ;; tree rather than trust an opaque string splice.
  (define (smt-check-sat-using tactic-form)
    (immutable-vector 'check-sat-using tactic-form))
  (define smt-get-model                          (immutable-vector 'get-model))
  (define (smt-get-value expressions)            (immutable-vector 'get-value expressions))

  (define (smt-command-tag command) (vector-ref command 0))
  (define (smt-command-assertion command)
    (and (vector? command)
         (> (vector-length command) 1)
         (eq? (vector-ref command 0) 'assert)
         (vector-ref command 1)))

  (define-record-type (smt-command-script make-smt-command-script smt-command-script?)
    (fields (immutable commands smt-script-commands)))

  (define (smt-script-assertions script)
    (let loop ((commands (smt-script-commands script)) (result '()))
      (if (null? commands)
          (reverse result)
          (let ((assertion (smt-command-assertion (car commands))))
            (loop (cdr commands)
                  (if assertion (cons assertion result) result))))))

  ;;; ---- Transparent reference renderer ---------------------------------

  (define (render-integer value)
    (if (< value 0)
        (string-append "(- " (number->string (- value)) ")")
        (number->string value)))

  (define (render-sequence elements render-element sort)
    (let ((rendered (map render-element elements)))
      (cond
       ((null? rendered) (string-append "(as seq.empty " sort ")"))
       ((null? (cdr rendered)) (car rendered))
       (else
        ;; `seq.++` is left-associative in SMT-LIB.  Rendering one n-ary
        ;; application avoids a deeply nested prefix for every byte/string
        ;; literal while denoting the same sequence.
        (string-append
         "(seq.++ "
         (fold-left
          (lambda (result element) (string-append result " " element))
          (car rendered) (cdr rendered))
         ")")))))

  (define (render-byte byte)
    (string-append "(seq.unit " (number->string byte) ")"))

  (define (render-bytes bytes)
    (let loop ((index 0) (elements '()))
      (if (= index (bytevector-length bytes))
          (render-sequence (reverse elements) render-byte "Bytes")
          (loop (+ index 1) (cons (bytevector-u8-ref bytes index) elements)))))

  (define (render-code-point character)
    (string-append "(seq.unit "
                   (number->string (char->integer character)) ")"))

  (define (render-string value)
    (render-sequence (string->list value) render-code-point "UString"))

  ;; Plutuss Data values are (Constr tag fields), (Map pairs), (List items),
  ;; (I integer), and (B bytevector), as produced by (plutuss dsl).
  (define (render-data data)
    (case (car data)
      ((Constr)
       (string-append "(DConstr " (render-integer (cadr data)) " "
                      (render-data-list (caddr data)) ")"))
      ((Map) (string-append "(DMap " (render-data-pair-list (cadr data)) ")"))
      ((List) (string-append "(DList " (render-data-list (cadr data)) ")"))
      ((I) (string-append "(DI " (render-integer (cadr data)) ")"))
      ((B) (string-append "(DB " (render-bytes (cadr data)) ")"))
      (else (assertion-violation 'smt-render-expr "invalid Plutus Data" data))))

  (define (render-data-list values)
    (if (null? values)
        "DNil"
        (string-append "(DCons " (render-data (car values)) " "
                       (render-data-list (cdr values)) ")")))

  (define (render-data-pair-list values)
    (if (null? values)
        "DPNil"
        (let ((pair (car values)))
          (string-append "(DPCons " (render-data (car pair)) " "
                         (render-data (cdr pair)) " "
                         (render-data-pair-list (cdr values)) ")"))))

  (define (render-exact-constant-list values)
    (if (null? values)
        "VNil"
        (string-append
         "(VCons " (render-exact-constant (car values)) " "
         (render-exact-constant-list (cdr values)) ")")))

  (define (render-exact-constant constant)
    (case (exact-const-tag constant)
      ((integer)
       (string-append "(VInt "
                      (render-integer (vector-ref constant 1)) ")"))
      ((bytestring)
       (string-append "(VBytes "
                      (render-bytes (vector-ref constant 1)) ")"))
      ((string)
       (string-append "(VString "
                      (render-string (vector-ref constant 1)) ")"))
      ((unit) "VUnit")
      ((bool)
       (string-append "(VBool "
                      (if (vector-ref constant 1) "true)" "false)")))
      ((const-list)
       (string-append "(VList "
                      (render-exact-constant-list
                       (vector-ref constant 1)) ")"))
      ((data-list)
       (string-append "(VDataList "
                      (render-data-list (vector-ref constant 1)) ")"))
      ((pair-data-list)
       (string-append "(VPairDataList "
                      (render-data-pair-list (vector-ref constant 1)) ")"))
      ((pair)
       (string-append "(VPair "
                      (render-exact-constant (vector-ref constant 1)) " "
                      (render-exact-constant (vector-ref constant 2)) ")"))
      ((pair-data)
       (string-append "(VPairData "
                      (render-data (vector-ref constant 1)) " "
                      (render-data (vector-ref constant 2)) ")"))
      ((data)
       (string-append "(VData "
                      (render-data (vector-ref constant 1)) ")"))
      ((array)
       (string-append "(VArray "
                      (render-exact-constant-list
                       (vector-ref constant 1)) ")"))
      ((g1) "(VG1 g1_default)")
      ((g2) "(VG2 g2_default)")
      ((ml) "(VMlResult ml_default)")))

  (define (join-with-space strings)
    (if (null? strings)
        ""
        (fold-left (lambda (result item) (string-append result " " item))
                   (car strings) (cdr strings))))

  ;; SMT-LIB is an S-expression language.  Fixed/prelude commands stay in
  ;; this structural representation all the way to the renderer so callers
  ;; can inspect, validate, slice, and transform them without parsing text.
  (define (smt-render-form form)
    (cond
     ((symbol? form) (symbol->string form))
     ((integer? form) (render-integer form))
     ((boolean? form) (if form "true" "false"))
     ((null? form) "()")
     ((pair? form)
      (unless (list? form)
        (assertion-violation 'smt-render-form
                             "improper SMT-LIB form" form))
      (string-append "(" (join-with-space (map smt-render-form form)) ")"))
     (else
      (assertion-violation 'smt-render-form
                           "invalid SMT-LIB form atom" form))))

  (define (smt-render-expr expression)
    (case (smt-expr-tag expression)
      ((sym) (vector-ref expression 1))
      ((int) (render-integer (vector-ref expression 1)))
      ((bytes) (render-bytes (vector-ref expression 1)))
      ((data-lit) (render-data (vector-ref expression 1)))
      ((data-list-lit) (render-data-list (vector-ref expression 1)))
      ((data-pair-list-lit) (render-data-pair-list (vector-ref expression 1)))
      ((const-list-lit)
       ;; The literal stores exact recursive CEK constants.  No source type is
       ;; consulted while choosing a Val constructor.
       (let loop ((values (vector-ref expression 1)))
         (if (null? values) "VNil"
             (string-append "(VCons "
                            (render-exact-constant (car values)) " "
                            (loop (cdr values)) ")"))))
      ((bool) (if (vector-ref expression 1) "true" "false"))
      ((string) (render-string (vector-ref expression 1)))
      ((app)
       (let ((name (vector-ref expression 1))
             (arguments (vector-ref expression 2)))
         (if (null? arguments)
             name
             (string-append "(" name " "
                            (join-with-space (map smt-render-expr arguments)) ")"))))
      ((ite)
       (string-append "(ite "
                      (smt-render-expr (vector-ref expression 1)) " "
                      (smt-render-expr (vector-ref expression 2)) " "
                      (smt-render-expr (vector-ref expression 3)) ")"))
      ((let)
       (string-append
        "(let ((" (vector-ref expression 1) " "
        (smt-render-expr (vector-ref expression 2)) ")) "
        (smt-render-expr (vector-ref expression 3)) ")"))))

  (define (render-binder binder)
    (string-append "(" (car binder) " " (smt-sort-render (cdr binder)) ")"))

  (define (smt-render-command command)
    (case (smt-command-tag command)
      ((form) (smt-render-form (vector-ref command 1)))
      ((raw) (vector-ref command 1))
      ((comment) (string-append "; " (vector-ref command 1)))
      ((set-logic) (string-append "(set-logic " (vector-ref command 1) ")"))
      ((declare-const)
       (string-append "(declare-const " (vector-ref command 1) " "
                      (smt-sort-render (vector-ref command 2)) ")"))
      ((declare-fun)
       (string-append "(declare-fun " (vector-ref command 1) " ("
                      (join-with-space (map smt-sort-render (vector-ref command 2)))
                      ") " (smt-sort-render (vector-ref command 3)) ")"))
      ((define-fun)
       (string-append "(define-fun " (vector-ref command 1) " ("
                      (join-with-space (map render-binder (vector-ref command 2)))
                      ") " (smt-sort-render (vector-ref command 3)) " "
                      (smt-render-expr (vector-ref command 4)) ")"))
      ((define-funs-rec)
       (let ((declarations (vector-ref command 1))
             (bodies (vector-ref command 2)))
         (define (render-declaration declaration)
           (string-append
            "(" (smt-recursive-declaration-name declaration) " ("
            (join-with-space
             (map render-binder
                  (smt-recursive-declaration-arguments declaration)))
            ") "
            (smt-sort-render (smt-recursive-declaration-sort declaration))
            ")"))
         (string-append
          "(define-funs-rec ("
          (join-with-space (map render-declaration declarations))
          ") (" (join-with-space (map smt-render-expr bodies)) "))")))
      ((assert) (string-append "(assert "
                               (smt-render-expr (vector-ref command 1)) ")"))
      ((check-sat) "(check-sat)")
      ((check-sat-using)
       (string-append "(check-sat-using "
                      (smt-render-form (vector-ref command 1)) ")"))
      ((get-model) "(get-model)")
      ((get-value)
       (string-append "(get-value ("
                      (join-with-space
                       (map smt-render-expr (vector-ref command 1))) "))"))
      (else
       (assertion-violation 'smt-render-command "invalid SMT command" command))))

  (define (smt-render-script script)
    (string-append
     (if (null? (smt-script-commands script))
         ""
         (fold-left
          (lambda (result command)
            (string-append result "\n" (smt-render-command command)))
          (smt-render-command (car (smt-script-commands script)))
          (cdr (smt-script-commands script))))
     "\n")))
