;;; Fail-closed production validation for the portable SMT compiler.
;;;
;;; This is executable compiler code, not a port of the Lean proofs.  It
;;; mirrors Moist.SMT.Compiler.Validation and adds the shape checks required
;;; because Scheme values do not carry Lean's inductive-type guarantees.
(library (plutuss smt compiler validation)
  (export
   compiler-datum-acyclic?
   supported-builtin-names builtin-allowed? builtin-opaque?
   uplc-constant-valid? uplc-constant-origin-unambiguous?
   uplc-term-valid? term-uses-opaque-builtin?
   symbolic-value-no-opaque?
   declaration-name-renderer-safe? simple-symbol-renderer-safe?
   application-head-renderer-safe? symbol-atom-renderer-safe?
   expression-renderer-safe? expressions-renderer-safe?
   expression-sort expression-has-sort?
   symbolic-value-sort-safe? declarations-sort-safe?
   expression-totality-safe?
   symbolic-value-input-safe? declarations-input-safe?
   declaration-names-distinct? declarations-renderer-safe?
   input-accepted? assertions-accepted? input-with-assertions-accepted?
   assertion-set-input-accepted?
   fixed-prelude-command? generated-command-safe?
   generated-commands-safe? generated-solver-control-safe?
   generated-recursive-definitions-safe?
   generated-assertions-renderer-safe? generated-assertions-sort-safe?
   output-accepted?)
  (import (chezscheme)
          (plutuss builtins)
          (plutuss smt syntax)
          (plutuss smt compiler value)
          (plutuss smt compiler declarations)
          (plutuss smt compiler evaluation)
          (plutuss smt compiler prelude)
          (plutuss smt compiler query))

  ;; Lean's inductive inputs are finite by construction and have no semantic
  ;; depth ceiling.  Scheme needs an explicit cycle check, but must not reject
  ;; a finite source merely because it crosses an arbitrary node budget.
  (define validation-fuel +inf.0)
  (define (exact-integer? value)
    (and (integer? value) (exact? value)))
  (define (attempt thunk)
    (guard (condition (else #f)) (thunk)))
  (define (every? predicate values)
    (and (list? values) (for-all predicate values)))

  (define (datum-acyclic? root)
    (call/cc
     (lambda (reject)
       (let ((states (make-eq-hashtable)))
         (let loop ((work (list (vector 'enter root))))
           (if (null? work)
               #t
               (let* ((item (car work))
                      (kind (vector-ref item 0))
                      (datum (vector-ref item 1))
                      (rest (cdr work)))
                 (if (not (or (pair? datum) (vector? datum)))
                     (loop rest)
                     (case kind
                       ((finish)
                        (hashtable-set! states datum 'done)
                        (loop rest))
                       ((enter)
                        (case (hashtable-ref states datum #f)
                          ((visiting) (reject #f))
                          ((done) (loop rest))
                          (else
                           (hashtable-set! states datum 'visiting)
                           (let ((children
                                  (if (pair? datum)
                                      (list (car datum) (cdr datum))
                                      (vector->list datum))))
                             (loop
                              (append
                               (map (lambda (child)
                                      (vector 'enter child))
                                    children)
                             (cons (vector 'finish datum) rest))))))))))))))))

  ;; Facade normalization needs the same finite-tree precondition before it
  ;; recursively lowers a named/mixed UPLC term.  Export the checked predicate
  ;; rather than duplicating a subtly different cycle detector there.
  (define compiler-datum-acyclic? datum-acyclic?)

  ;;; ---- UPLC source and supported builtin fragment ---------------------

  (define private-supported-builtin-names
    '("addInteger" "subtractInteger" "multiplyInteger"
      "divideInteger" "quotientInteger" "remainderInteger" "modInteger"
      "equalsInteger" "lessThanInteger" "lessThanEqualsInteger"
      "appendByteString" "consByteString" "sliceByteString"
      "lengthOfByteString" "indexByteString" "equalsByteString"
      "lessThanByteString" "lessThanEqualsByteString"
      "appendString" "equalsString" "encodeUtf8" "decodeUtf8"
      "ifThenElse" "chooseUnit" "trace" "fstPair" "sndPair"
      "chooseList" "mkCons" "headList" "tailList" "nullList"
      "chooseData" "constrData" "mapData" "listData" "iData" "bData"
      "unConstrData" "unMapData" "unListData" "unIData" "unBData"
      "equalsData" "mkPairData" "mkNilData" "mkNilPairData"
      "integerToByteString" "byteStringToInteger"
      "andByteString" "orByteString" "xorByteString"
      "complementByteString" "readBit" "writeBits" "replicateByte"
      "shiftByteString" "rotateByteString" "countSetBits"
      "findFirstSetBit" "expModInteger"
      "dropList" "indexArray" "lengthOfArray" "listToArray"
      "insertCoin" "lookupCoin" "unionValue" "valueContains" "valueData"
      "unValueData"))

  (define (fresh-supported-builtin-names)
    (map string-copy private-supported-builtin-names))
  (define-syntax supported-builtin-names
    (identifier-syntax (fresh-supported-builtin-names)))

  (define (builtin-name/false builtin)
    (cond ((bdesc? builtin) (bdesc-name builtin))
          ((string? builtin) builtin)
          ((symbol? builtin) (symbol->string builtin))
          (else #f)))
  (define (builtin-allowed? builtin)
    (let ((name (builtin-name/false builtin)))
      (and name (member name private-supported-builtin-names) #t)))
  (define (builtin-opaque? builtin) (not (builtin-allowed? builtin)))

  (define (data-valid-core? fuel data)
    (and (> fuel 0) (list? data) (pair? data) (symbol? (car data))
         (case (car data)
           ((I) (and (= (length data) 2) (exact-integer? (cadr data))))
           ((B) (and (= (length data) 2) (bytevector? (cadr data))))
           ((List)
            (and (= (length data) 2)
                 (every? (lambda (item)
                           (data-valid-core? (- fuel 1) item))
                         (cadr data))))
           ((Map)
            (and (= (length data) 2) (list? (cadr data))
                 (every?
                  (lambda (entry)
                    (and (pair? entry)
                         (data-valid-core? (- fuel 1) (car entry))
                         (data-valid-core? (- fuel 1) (cdr entry))))
                  (cadr data))))
           ((Constr)
            (and (= (length data) 3) (exact-integer? (cadr data))
                 (every? (lambda (field)
                           (data-valid-core? (- fuel 1) field))
                         (caddr data))))
           (else #f))))

  (define (builtin-type-valid-core? fuel type)
    (and (> fuel 0)
         (cond
          ((memq type '(integer bytestring string unit bool data g1 g2 ml)) #t)
          ((and (list? type) (= (length type) 2)
                (memq (car type) '(list array)))
           (builtin-type-valid-core? (- fuel 1) (cadr type)))
          ((and (list? type) (= (length type) 3) (eq? (car type) 'pair))
           (and (builtin-type-valid-core? (- fuel 1) (cadr type))
                (builtin-type-valid-core? (- fuel 1) (caddr type))))
          (else #f))))

  (define (typed-value-valid-core? fuel type value)
    (and (> fuel 0) (builtin-type-valid-core? fuel type)
         (cond
          ((eq? type 'integer) (exact-integer? value))
          ((eq? type 'bytestring) (bytevector? value))
          ((eq? type 'string) (string? value))
          ((eq? type 'unit) (null? value))
          ((eq? type 'bool) (boolean? value))
          ((eq? type 'data) (data-valid-core? (- fuel 1) value))
          ((memq type '(g1 g2 ml)) #t)
          ((and (list? type) (memq (car type) '(list array)))
           (every? (lambda (item)
                     (typed-value-valid-core?
                      (- fuel 1) (cadr type) item))
                   value))
          ((and (list? type) (eq? (car type) 'pair))
           (and (pair? value)
                (typed-value-valid-core?
                 (- fuel 1) (cadr type) (car value))
                (typed-value-valid-core?
                 (- fuel 1) (caddr type) (cdr value))))
          (else #f))))

  (define (constant-valid-core? fuel constant)
    (and (> fuel 0) (pair? constant)
         (typed-value-valid-core? (- fuel 1) (car constant) (cdr constant))))

  ;; A raw Plutuss constant carries both its BuiltinType and value.  That type
  ;; determines all specialized runtime containers, including `(list data)`
  ;; and `(pair data data)`, independently of whether the source was text or
  ;; Flat.  Keep the recursive predicate as a compatibility boundary check.
  (define (source-type-origin-unambiguous-core? fuel type)
    (and
     (> fuel 0)
     (cond
      ((memq type '(integer bytestring string unit bool data g1 g2 ml)) #t)
      ((and (list? type) (= (length type) 2) (eq? (car type) 'list))
       (source-type-origin-unambiguous-core? (- fuel 1) (cadr type)))
      ((and (list? type) (= (length type) 2) (eq? (car type) 'array))
       (source-type-origin-unambiguous-core? (- fuel 1) (cadr type)))
      ((and (list? type) (= (length type) 3) (eq? (car type) 'pair))
       (and (source-type-origin-unambiguous-core? (- fuel 1) (cadr type))
            (source-type-origin-unambiguous-core? (- fuel 1) (caddr type))))
      (else #f))))

  (define (constant-origin-unambiguous-core? fuel constant)
    (and (constant-valid-core? fuel constant)
         (source-type-origin-unambiguous-core?
          (- fuel 1) (car constant))))

  ;; Exact constants are compiler IR used inside ValList literals.  Validate
  ;; both their recursive representation and retained BuiltinType.  The
  ;; specialized Data containers are canonical encodings of their generic
  ;; UPLC types, while generic lists and arrays still need explicit metadata.
  (define (exact-constant-valid-core? fuel constant)
    (and (> fuel 0) (exact-const? constant)
         (case (exact-const-tag constant)
           ((integer)
            (and (= (vector-length constant) 2)
                 (exact-integer? (vector-ref constant 1))))
           ((bytestring)
            (and (= (vector-length constant) 2)
                 (bytevector? (vector-ref constant 1))))
           ((string)
            (and (= (vector-length constant) 2)
                 (string? (vector-ref constant 1))))
           ((unit g1 g2 ml) (= (vector-length constant) 1))
           ((bool)
            (and (= (vector-length constant) 2)
                 (boolean? (vector-ref constant 1))))
           ((const-list array)
            (and (= (vector-length constant) 3)
                 (source-type-origin-unambiguous-core?
                  (- fuel 1) (vector-ref constant 2))
                 (every?
                  (lambda (item)
                    (and
                     (exact-constant-valid-core? (- fuel 1) item)
                     (equal? (exact-const-type item)
                             (vector-ref constant 2))))
                  (vector-ref constant 1))))
           ((data-list)
            (and (= (vector-length constant) 2)
                 (every?
                  (lambda (item) (data-valid-core? (- fuel 1) item))
                  (vector-ref constant 1))))
           ((pair-data-list)
            (and (= (vector-length constant) 2)
                 (every?
                  (lambda (entry)
                    (and (pair? entry)
                         (data-valid-core? (- fuel 1) (car entry))
                         (data-valid-core? (- fuel 1) (cdr entry))))
                  (vector-ref constant 1))))
           ((pair)
            (and (= (vector-length constant) 3)
                 (exact-constant-valid-core?
                  (- fuel 1) (vector-ref constant 1))
                 (exact-constant-valid-core?
                  (- fuel 1) (vector-ref constant 2))))
           ((pair-data)
            (and (= (vector-length constant) 3)
                 (data-valid-core? (- fuel 1) (vector-ref constant 1))
                 (data-valid-core? (- fuel 1) (vector-ref constant 2))))
           ((data)
            (and (= (vector-length constant) 2)
                 (data-valid-core? (- fuel 1) (vector-ref constant 1))))
           (else #f))))

  (define (uplc-constant-valid? constant)
    (and (datum-acyclic? constant)
         (attempt (lambda ()
                    (constant-valid-core? validation-fuel constant))) #t))

  (define (uplc-constant-origin-unambiguous? constant)
    (and (datum-acyclic? constant)
         (attempt
          (lambda ()
            (constant-origin-unambiguous-core?
             validation-fuel constant)))
         #t))

  ;; Checked compiler terms use exact Const IR.  For compatibility, raw
  ;; `(BuiltinType . value)` leaves and recursively valid compounds are also
  ;; accepted.  Text/DSL and Flat normalization preserve identical constant
  ;; semantics.
  (define (compiler-constant-valid-core? fuel constant)
    (or (exact-constant-valid-core? fuel constant)
        (constant-origin-unambiguous-core? fuel constant)))

  (define (term-supported-core? fuel term)
    (and (> fuel 0) (vector? term) (> (vector-length term) 0)
         (case (vector-ref term 0)
           ((var)
            (and (= (vector-length term) 2)
                 (exact-integer? (vector-ref term 1))
                 (>= (vector-ref term 1) 0)))
           ((delay force)
            (and (= (vector-length term) 2)
                 (term-supported-core? (- fuel 1) (vector-ref term 1))))
           ((lam)
            (and (= (vector-length term) 3)
                 (term-supported-core? (- fuel 1) (vector-ref term 2))))
           ((app)
            (and (= (vector-length term) 3)
                 (term-supported-core? (- fuel 1) (vector-ref term 1))
                 (term-supported-core? (- fuel 1) (vector-ref term 2))))
           ((con)
            (and (= (vector-length term) 2)
                 (compiler-constant-valid-core?
                  (- fuel 1) (vector-ref term 1))))
           ((uerror) (= (vector-length term) 1))
           ((builtin)
            (and (= (vector-length term) 2)
                 (builtin-allowed? (vector-ref term 1))))
           ((constr)
            (and (= (vector-length term) 3)
                 (exact-integer? (vector-ref term 1))
                 (>= (vector-ref term 1) 0)
                 (every? (lambda (field)
                           (term-supported-core? (- fuel 1) field))
                         (vector-ref term 2))))
           ((case)
            (and (= (vector-length term) 3)
                 (term-supported-core? (- fuel 1) (vector-ref term 1))
                 (every? (lambda (alternative)
                           (term-supported-core? (- fuel 1) alternative))
                         (vector-ref term 2))))
           (else #f))))

  (define (uplc-term-valid? term)
    (and (datum-acyclic? term)
         (attempt (lambda ()
                    (term-supported-core? validation-fuel term))) #t))
  (define (term-uses-opaque-builtin? term)
    ;; Malformed source is opaque to the accepted compiler fragment.
    (not (uplc-term-valid? term)))

  ;;; ---- SMT expression shape and renderer safety -----------------------

  (define (sanitized-tail-character? character)
    (or (and (char>=? character #\0) (char<=? character #\9))
        (char=? character #\_)))
  (define (string-prefix? prefix value)
    (and (string? value)
         (<= (string-length prefix) (string-length value))
         (string=? prefix
                   (substring value 0 (string-length prefix)))))
  (define (declaration-name-renderer-safe? name)
    (and (string-prefix? "$u$" name)
         (for-all sanitized-tail-character?
                  (list-tail (string->list name) 3))))
  (define (simple-symbol-character-safe? character)
    (and (< (char->integer character) 128)
         (not (memv character '(#\( #\) #\" #\; #\| #\\)))
         (not (char-whitespace? character))))
  (define (simple-symbol-renderer-safe? name)
    (and (string? name) (> (string-length name) 0)
         (for-all simple-symbol-character-safe? (string->list name))))

  (define indexed-tester-heads
    '("(_ is DConstr)" "(_ is DMap)" "(_ is DList)" "(_ is DI)"
      "(_ is DB)" "(_ is DNil)" "(_ is DCons)" "(_ is DPNil)"
      "(_ is DPCons)" "(_ is VInt)" "(_ is VBytes)"
      "(_ is VString)" "(_ is VBool)" "(_ is VUnit)"
      "(_ is VList)" "(_ is VDataList)" "(_ is VPairDataList)"
      "(_ is VPair)" "(_ is VPairData)" "(_ is VData)"
      "(_ is VArray)" "(_ is VG1)" "(_ is VG2)"
      "(_ is VMlResult)" "(_ is VConstr)" "(_ is VNil)"
      "(_ is VCons)" "(_ is NativeOk)" "(_ is NativeError)"
      "(_ is NativeTimeout)" "(_ is NativeFuelZ)"
      "(_ is NativeFuelS)"))
  (define nullary-application-heads
    '("VUnit" "VNil" "DNil" "DPNil" "NativeError" "NativeTimeout"
      "NativeFuelZ"))
  (define (application-head-renderer-safe? name)
    (or (simple-symbol-renderer-safe? name)
        (and (member name indexed-tester-heads) #t)))
  (define (symbol-atom-renderer-safe? name)
    (or (declaration-name-renderer-safe? name)
        (member name '("(as seq.empty Bytes)" "(as seq.empty UString)"
                       "g1_default" "g2_default" "ml_default"))))

  (define (expression-shape-valid-core/raw? fuel expression)
    (and (> fuel 0) (vector? expression) (> (vector-length expression) 0)
         (case (vector-ref expression 0)
           ((sym)
            (and (= (vector-length expression) 2)
                 (string? (vector-ref expression 1))))
           ((int)
            (and (= (vector-length expression) 2)
                 (exact-integer? (vector-ref expression 1))))
           ((bytes)
            (and (= (vector-length expression) 2)
                 (bytevector? (vector-ref expression 1))))
           ((data-lit)
            (and (= (vector-length expression) 2)
                 (data-valid-core? (- fuel 1) (vector-ref expression 1))))
           ((data-list-lit)
            (and (= (vector-length expression) 2)
                 (every? (lambda (data)
                           (data-valid-core? (- fuel 1) data))
                         (vector-ref expression 1))))
           ((data-pair-list-lit)
            (and (= (vector-length expression) 2)
                 (every?
                  (lambda (entry)
                    (and (pair? entry)
                         (data-valid-core? (- fuel 1) (car entry))
                         (data-valid-core? (- fuel 1) (cdr entry))))
                  (vector-ref expression 1))))
           ((const-list-lit)
            (and (= (vector-length expression) 2)
                 (every? (lambda (constant)
                           (exact-constant-valid-core?
                            (- fuel 1) constant))
                         (vector-ref expression 1))))
           ((bool)
            (and (= (vector-length expression) 2)
                 (boolean? (vector-ref expression 1))))
           ((string)
            (and (= (vector-length expression) 2)
                 (string? (vector-ref expression 1))))
           ((app)
            (and (= (vector-length expression) 3)
                 (string? (vector-ref expression 1))
                 (every? (lambda (argument)
                           (expression-shape-valid-core?
                            (- fuel 1) argument))
                         (vector-ref expression 2))))
           ((ite)
            (and (= (vector-length expression) 4)
                 (expression-shape-valid-core?
                  (- fuel 1) (vector-ref expression 1))
                 (expression-shape-valid-core?
                  (- fuel 1) (vector-ref expression 2))
                 (expression-shape-valid-core?
                  (- fuel 1) (vector-ref expression 3))))
           ((let)
            (and (= (vector-length expression) 4)
                 (string? (vector-ref expression 1))
                 (expression-shape-valid-core?
                  (- fuel 1) (vector-ref expression 2))
                 (expression-shape-valid-core?
                  (- fuel 1) (vector-ref expression 3))))
           (else #f))))

  (define current-expression-shape-cache (make-parameter #f))
  (define expression-shape-cache-missing
    (list 'expression-shape-cache-missing))
  (define (expression-shape-valid-core? fuel expression)
    ;; Accepted generated expressions are immutable DAGs.  Shape validation
    ;; must not treat sharing as duplication. Cache by both node identity and
    ;; remaining validation fuel because the same node can occur at different
    ;; depths and the depth limit is part of the checked boundary.
    (let ((cache (current-expression-shape-cache)))
      (if cache
          (let* ((by-fuel
                  (or (hashtable-ref cache expression #f)
                      (let ((fresh (make-eqv-hashtable)))
                        (hashtable-set! cache expression fresh)
                        fresh)))
                 (cached
                  (hashtable-ref
                   by-fuel fuel expression-shape-cache-missing)))
            (if (not (eq? cached expression-shape-cache-missing))
                cached
                (let ((result
                       (expression-shape-valid-core/raw? fuel expression)))
                  (hashtable-set! by-fuel fuel result)
                  result)))
          (parameterize
              ((current-expression-shape-cache (make-eq-hashtable)))
            (expression-shape-valid-core? fuel expression)))))

  (define (expression-renderer-safe-core/raw? expression)
    (case (smt-expr-tag expression)
      ((sym) (and (symbol-atom-renderer-safe? (vector-ref expression 1)) #t))
      ((int bytes data-lit data-list-lit data-pair-list-lit const-list-lit
        bool string) #t)
      ((app)
       (let ((name (vector-ref expression 1))
             (arguments (vector-ref expression 2)))
         (if (null? arguments)
             (and (member name nullary-application-heads) #t)
             (and (application-head-renderer-safe? name)
                  (for-all expression-renderer-safe-core? arguments)))))
      ((ite)
       (and (expression-renderer-safe-core? (vector-ref expression 1))
            (expression-renderer-safe-core? (vector-ref expression 2))
            (expression-renderer-safe-core? (vector-ref expression 3))))
      ((let)
       (and (declaration-name-renderer-safe? (vector-ref expression 1))
            (expression-renderer-safe-core? (vector-ref expression 2))
            (expression-renderer-safe-core? (vector-ref expression 3))))
      (else #f)))

  (define current-expression-renderer-cache (make-parameter #f))
  (define expression-renderer-cache-missing
    (list 'expression-renderer-cache-missing))
  (define (expression-renderer-safe-core? expression)
    (let ((cache (current-expression-renderer-cache)))
      (if cache
          (let ((cached
                 (hashtable-ref
                  cache expression expression-renderer-cache-missing)))
            (if (not (eq? cached expression-renderer-cache-missing))
                cached
                (let ((result
                       (expression-renderer-safe-core/raw? expression)))
                  (hashtable-set! cache expression result)
                  result)))
          (parameterize
              ((current-expression-renderer-cache (make-eq-hashtable)))
            (expression-renderer-safe-core? expression)))))

  (define (expression-renderer-safe? expression)
    (and (datum-acyclic? expression)
         (attempt
          (lambda ()
            (and (expression-shape-valid-core? validation-fuel expression)
                 (expression-renderer-safe-core? expression)))) #t))
  (define (expressions-renderer-safe? expressions)
    (and (list? expressions)
         (for-all expression-renderer-safe? expressions)))

  ;;; ---- First-order sort validation ------------------------------------

  ;; Entries are (name argument-sorts result-sort).  Keep overloads as
  ;; separate entries, exactly like Moist's ApplicationSignature table.
  (define application-signatures
    '(("not" (bool) bool) ("and" (bool bool) bool) ("or" (bool bool) bool)
      ("+" (int int) int) ("-" (int int) int) ("*" (int int) int)
      ("<" (int int) bool) ("<=" (int int) bool)
      (">" (int int) bool) (">=" (int int) bool)
      ("seq.unit" (int) bytes)
      ("seq.++" (bytes bytes) bytes) ("seq.++" (string string) string)
      ("seq.len" (bytes) int) ("seq.nth" (bytes int) int)
      ("seq.extract" (bytes int int) bytes)
      ("uplc_encodeUtf8" (string) bytes) ("valid_utf8" (bytes) bool)
      ("uplc_decodeUtf8" (bytes) string)
      ("uplc_integerToByteString_defined" (bool int int) bool)
      ("uplc_integerToByteString" (bool int int) bytes)
      ("uplc_byteStringToInteger" (bool bytes) int)
      ("uplc_andByteString" (bool bytes bytes) bytes)
      ("uplc_orByteString" (bool bytes bytes) bytes)
      ("uplc_xorByteString" (bool bytes bytes) bytes)
      ("uplc_complementByteString" (bytes) bytes)
      ("uplc_readBit_defined" (bytes int) bool)
      ("uplc_readBit" (bytes int) bool)
      ("uplc_writeBits_defined" (bytes val-list bool) bool)
      ("uplc_writeBits" (bytes val-list bool) bytes)
      ("uplc_replicateByte_defined" (int int) bool)
      ("uplc_replicateByte" (int int) bytes)
      ("uplc_shiftByteString" (bytes int) bytes)
      ("uplc_rotateByteString" (bytes int) bytes)
      ("uplc_countSetBits" (bytes) int)
      ("uplc_findFirstSetBit" (bytes) int)
      ("uplc_expModInteger_defined" (int int int) bool)
      ("uplc_expModInteger" (int int int) int)
      ("same_sign" (int int) bool) ("abs_int" (int) int)
      ("uplc_tdiv" (int int) int) ("uplc_tmod" (int int) int)
      ("uplc_div" (int int) int) ("uplc_mod" (int int) int)
      ("bytes_lt" (bytes bytes) bool) ("bytes_le" (bytes bytes) bool)
      ("bytes_valid" (bytes) bool)
      ("bytes_valid_bounded" (bytes int) bool)
      ("ustring_valid" (string) bool)
      ("value_qty_valid" (int) bool)
      ("value_token_map_valid" (data-pair-list bytes bool) bool)
      ("value_outer_map_valid" (data-pair-list bytes bool) bool)
      ("value_data_valid" (data) bool)
      ("value_token_union_defined"
       (data-pair-list data-pair-list) bool)
      ("value_outer_union_defined"
       (data-pair-list data-pair-list) bool)
      ("value_token_union"
       (data-pair-list data-pair-list) data-pair-list)
      ("value_outer_union"
       (data-pair-list data-pair-list) data-pair-list)
      ("value_union_data" (data data) data)
      ("value_token_nonnegative" (data-pair-list) bool)
      ("value_outer_nonnegative" (data-pair-list) bool)
      ("value_token_lookup" (data-pair-list bytes) int)
      ("value_outer_lookup" (data-pair-list bytes bytes) int)
      ("value_token_contains"
       (data-pair-list data-pair-list bytes) bool)
      ("value_outer_contains"
       (data-pair-list data-pair-list) bool)
      ("value_contains_data" (data data) bool)
      ("value_token_put"
       (bytes int data-pair-list) data-pair-list)
      ("value_outer_put"
       (bytes bytes int data-pair-list) data-pair-list)
      ("value_insert_data" (bytes bytes int data) data)
      ("data_valid" (data) bool) ("dlist_valid" (data-list) bool)
      ("dplist_valid" (data-pair-list) bool) ("val_valid" (val) bool)
      ("vlist_valid" (val-list) bool) ("const_val_valid" (val) bool)
      ("const_vlist_valid" (val-list) bool)
      ("data_bounded" (data int int) bool)
      ("dlist_bounded" (data-list int int int) bool)
      ("dplist_bounded" (data-pair-list int int int) bool)
      ("VInt" (int) val) ("VBytes" (bytes) val)
      ("VString" (string) val) ("VBool" (bool) val)
      ("VUnit" () val) ("VList" (val-list) val)
      ("VDataList" (data-list) val)
      ("VPairDataList" (data-pair-list) val)
      ("VPair" (val val) val) ("VPairData" (data data) val)
      ("VData" (data) val) ("VArray" (val-list) val)
      ("VG1" (g1) val) ("VG2" (g2) val) ("VMlResult" (ml) val)
      ("VConstr" (int val-list) val)
      ("NativeOk" (val) native-result)
      ("NativeError" () native-result)
      ("NativeTimeout" () native-result)
      ("nativeValue" (native-result) val)
      ("NativeFuelZ" () native-fuel)
      ("NativeFuelS" (native-fuel) native-fuel)
      ("nativeFuelPred" (native-fuel) native-fuel)
      ("native_fuel_vlist" (val-list) native-fuel)
      ("native_fuel_dlist" (data-list) native-fuel)
      ("native_fuel_dplist" (data-pair-list) native-fuel)
      ("dplist_length" (data-pair-list) int)
      ("dplist_drop" (int data-pair-list) data-pair-list)
      ("vlist_pair_data" (val-list) bool)
      ("vlist_to_dplist" (val-list) data-pair-list)
      ("VNil" () val-list) ("VCons" (val val-list) val-list)
      ("unVInt" (val) int) ("unVBytes" (val) bytes)
      ("unVString" (val) string) ("unVBool" (val) bool)
      ("unVList" (val) val-list) ("unVDataList" (val) data-list)
      ("unVPairDataList" (val) data-pair-list)
      ("vfst" (val) val) ("vsnd" (val) val)
      ("pdfst" (val) data) ("pdsnd" (val) data)
      ("unVData" (val) data) ("unVArray" (val) val-list)
      ("vConstrTag" (val) int) ("vConstrFields" (val) val-list)
      ("vhead" (val-list) val) ("vtail" (val-list) val-list)
      ("vlist_length" (val-list) int)
      ("vlist_drop" (int val-list) val-list)
      ("vlist_index" (int val-list) val)
      ("DConstr" (int data-list) data) ("DMap" (data-pair-list) data)
      ("DList" (data-list) data) ("DI" (int) data)
      ("DB" (bytes) data) ("dataConstrTag" (data) int)
      ("dataConstrFields" (data) data-list)
      ("dataMapEntries" (data) data-pair-list)
      ("dataListItems" (data) data-list) ("dataInt" (data) int)
      ("dataBytes" (data) bytes) ("DNil" () data-list)
      ("DCons" (data data-list) data-list) ("dhead" (data-list) data)
      ("dtail" (data-list) data-list) ("dlist_length" (data-list) int)
      ("dlist_drop" (int data-list) data-list)
      ("DPNil" () data-pair-list)
      ("DPCons" (data data data-pair-list) data-pair-list)
      ("dpKey" (data-pair-list) data)
      ("dpValue" (data-pair-list) data)
      ("dpTail" (data-pair-list) data-pair-list)))

  (define (tester-signature name)
    (cond
     ((member name '("(_ is DConstr)" "(_ is DMap)" "(_ is DList)"
                     "(_ is DI)" "(_ is DB)"))
      (list name '(data) 'bool))
     ((member name '("(_ is DNil)" "(_ is DCons)"))
      (list name '(data-list) 'bool))
     ((member name '("(_ is DPNil)" "(_ is DPCons)"))
      (list name '(data-pair-list) 'bool))
     ((member name '("(_ is VNil)" "(_ is VCons)"))
      (list name '(val-list) 'bool))
     ((member name '("(_ is VInt)" "(_ is VBytes)" "(_ is VString)"
                     "(_ is VBool)" "(_ is VUnit)" "(_ is VList)"
                     "(_ is VDataList)" "(_ is VPairDataList)"
                     "(_ is VPair)" "(_ is VPairData)" "(_ is VData)"
                     "(_ is VArray)" "(_ is VG1)" "(_ is VG2)"
                     "(_ is VMlResult)" "(_ is VConstr)"))
      (list name '(val) 'bool))
     ((member name '("(_ is NativeOk)" "(_ is NativeError)"
                     "(_ is NativeTimeout)"))
      (list name '(native-result) 'bool))
     ((member name '("(_ is NativeFuelZ)" "(_ is NativeFuelS)"))
      (list name '(native-fuel) 'bool))
     (else #f)))

  (define (application-result-sort name argument-sorts)
    (let* ((tester (tester-signature name))
           (candidates (if tester (cons tester application-signatures)
                           application-signatures))
           (found
            (find (lambda (signature)
                    (and (string=? (car signature) name)
                         (equal? (cadr signature) argument-sorts)))
                  candidates)))
      (and found (caddr found))))

  (define (declaration-sort declarations name)
    (let ((found
           (find (lambda (declaration)
                   (string=? (symbolic-declaration-name declaration) name))
                 declarations)))
      (and found
           (declaration-semantic-sort
            (symbolic-declaration-sort found)))))

  (define (local-symbol-sort local-symbols name)
    (let ((found
           (find (lambda (entry) (string=? (car entry) name))
                 local-symbols)))
      (and found (cdr found))))

  ;; A generated function signature is (name argument-sorts result-sort).
  (define (generated-application-result-sort signatures name argument-sorts)
    (let ((found
           (find (lambda (signature)
                   (and (string=? (car signature) name)
                        (equal? (cadr signature) argument-sorts)))
                 signatures)))
      (and found (caddr found))))

  (define (expression-sort-core/uncached declarations local-symbols signatures
                                         expression)
    (case (smt-expr-tag expression)
      ((sym)
       (let ((name (vector-ref expression 1)))
         (cond ((string=? name "(as seq.empty Bytes)") 'bytes)
               ((string=? name "(as seq.empty UString)") 'string)
               ((string=? name "(as seq.empty (Seq Int))") 'bytes)
               ((string=? name "g1_default") 'g1)
               ((string=? name "g2_default") 'g2)
               ((string=? name "ml_default") 'ml)
               (else
                (or (local-symbol-sort local-symbols name)
                    (declaration-sort declarations name))))))
      ((int) 'int) ((bytes) 'bytes) ((data-lit) 'data)
      ((data-list-lit) 'data-list)
      ((data-pair-list-lit) 'data-pair-list)
      ((const-list-lit) 'val-list) ((bool) 'bool) ((string) 'string)
      ((ite)
       (let ((condition-sort
              (expression-sort-core declarations local-symbols signatures
                                    (vector-ref expression 1)))
             (yes-sort
              (expression-sort-core declarations local-symbols signatures
                                    (vector-ref expression 2)))
             (no-sort
              (expression-sort-core declarations local-symbols signatures
                                    (vector-ref expression 3))))
         (and (eq? condition-sort 'bool) yes-sort
              (eq? yes-sort no-sort) yes-sort)))
      ((let)
       (let ((value-sort
              (expression-sort-core declarations local-symbols signatures
                                    (vector-ref expression 2))))
         (and value-sort
              (expression-sort-core
               declarations
               (cons (cons (vector-ref expression 1) value-sort)
                     local-symbols)
               signatures
               (vector-ref expression 3)))))
      ((app)
       (let ((name (vector-ref expression 1))
             (arguments (vector-ref expression 2)))
         ;; Polymorphic equality must be recognized at every recursive
         ;; position, not just when it happens to be the root assertion.
         (if (and (string=? name "=") (= (length arguments) 2))
             (let ((left-sort
                    (expression-sort-core declarations local-symbols signatures
                                          (car arguments)))
                   (right-sort
                    (expression-sort-core declarations local-symbols signatures
                                          (cadr arguments))))
               (and left-sort (eq? left-sort right-sort) 'bool))
             (let loop ((remaining arguments) (sorts '()))
               (if (null? remaining)
                   (or (generated-application-result-sort
                        signatures name (reverse sorts))
                       (application-result-sort name (reverse sorts)))
                   (let ((sort
                          (expression-sort-core
                           declarations local-symbols signatures
                           (car remaining))))
                     (and sort
                          (loop (cdr remaining) (cons sort sorts)))))))))
      (else #f)))

  ;; The dynamic cache is scoped to one declarations/signatures environment.
  ;; A nested table per local-symbol list preserves lexical `let` scopes.
  (define current-expression-sort-cache (make-parameter #f))
  (define expression-sort-cache-missing
    (list 'expression-sort-cache-missing))
  (define (expression-sort-core declarations local-symbols signatures
                                expression)
    (let ((state (current-expression-sort-cache)))
      (if (and state
               (eq? declarations (vector-ref state 0))
               (eq? signatures (vector-ref state 1)))
          (let* ((table (vector-ref state 2))
                 (by-scope
                  (or (hashtable-ref table expression #f)
                      (let ((fresh (make-eq-hashtable)))
                        (hashtable-set! table expression fresh)
                        fresh)))
                 (cached
                  (hashtable-ref
                   by-scope local-symbols expression-sort-cache-missing)))
            (if (not (eq? cached expression-sort-cache-missing))
                cached
                (let ((result
                       (expression-sort-core/uncached
                        declarations local-symbols signatures expression)))
                  (hashtable-set! by-scope local-symbols result)
                  result)))
          (parameterize
              ((current-expression-sort-cache
                (vector declarations signatures (make-eq-hashtable))))
            (expression-sort-core
             declarations local-symbols signatures expression)))))

  (define (expression-sort declarations expression)
    (and (list? declarations)
         (datum-acyclic? expression)
         (attempt
          (lambda ()
            (and (expression-shape-valid-core? validation-fuel expression)
                 (expression-sort-core declarations '() '() expression))))))
  (define (expression-has-sort? declarations expression sort)
    (eq? (expression-sort declarations expression) sort))

  ;;; ---- Symbolic declaration sort/input/renderer checks ----------------

  (define (sym-constant-sort-safe-core? declarations constant)
    (case (sym-constant-tag constant)
      ((integer) (expression-has-sort? declarations (vector-ref constant 1) 'int))
      ((bytes) (expression-has-sort? declarations (vector-ref constant 1) 'bytes))
      ((string) (expression-has-sort? declarations (vector-ref constant 1) 'string))
      ((bool) (expression-has-sort? declarations (vector-ref constant 1) 'bool))
      ((unit) #t)
      ((data) (expression-has-sort? declarations (vector-ref constant 1) 'data))
      ((constant-list array)
       (expression-has-sort? declarations (vector-ref constant 1) 'val-list))
      ((data-list)
       (expression-has-sort? declarations (vector-ref constant 1) 'data-list))
      ((pair-data-list)
       (expression-has-sort? declarations (vector-ref constant 1)
                             'data-pair-list))
      ((pair-data)
       (and (expression-has-sort? declarations (vector-ref constant 1) 'data)
            (expression-has-sort? declarations (vector-ref constant 2) 'data)))
      ((g1) (expression-has-sort? declarations (vector-ref constant 1) 'g1))
      ((g2) (expression-has-sort? declarations (vector-ref constant 1) 'g2))
      ((ml) (expression-has-sort? declarations (vector-ref constant 1) 'ml))
      (else #f)))

  (define (symbolic-value-sort-safe-core? declarations value)
    (case (sym-value-tag value)
      ((constant)
       (sym-constant-sort-safe-core? declarations (vector-ref value 1)))
      ((dynamic runtime)
       (expression-has-sort? declarations (vector-ref value 1) 'val))
      ((pair)
       (and (symbolic-value-sort-safe-core? declarations (vector-ref value 1))
            (symbolic-value-sort-safe-core? declarations (vector-ref value 2))))
      ((constructor)
       (and (expression-has-sort? declarations (vector-ref value 1) 'int)
            (for-all (lambda (field)
                       (symbolic-value-sort-safe-core? declarations field))
                     (vector-ref value 2))))
      ((lambda delay)
       (for-all (lambda (item)
                  (symbolic-value-sort-safe-core? declarations item))
                (vector-ref value 2)))
      ((builtin)
       (for-all (lambda (argument)
                  (symbolic-value-sort-safe-core? declarations argument))
                (vector-ref value 2)))
      (else #f)))
  (define (symbolic-value-sort-safe? declarations value)
    (and (datum-acyclic? value)
         (attempt (lambda ()
                    (symbolic-value-sort-safe-core? declarations value))) #t))
  (define (declarations-sort-safe? declarations)
    (and (list? declarations)
         (attempt
          (lambda ()
            (for-all
             (lambda (declaration)
               (and (symbolic-declaration? declaration)
                    (symbolic-value-sort-safe-core?
                     declarations (symbolic-declaration-value declaration))
                    (for-all
                     (lambda (assumption)
                       (expression-has-sort? declarations assumption 'bool))
                     (symbolic-declaration-assumptions declaration))))
             declarations))) #t))

  (define total-application-heads
    '("not" "and" "or" "=" "+" "-" "*" "<" "<=" ">" ">="
      "seq.++" "seq.len" "uplc_encodeUtf8" "valid_utf8"
      "same_sign" "abs_int" "bytes_lt" "bytes_le"
      "bytes_valid" "bytes_valid_bounded" "ustring_valid"
      "data_valid" "dlist_valid"
      "dplist_valid" "val_valid" "vlist_valid" "const_val_valid"
      "const_vlist_valid" "data_bounded" "dlist_bounded"
      "dplist_bounded"
      "value_qty_valid" "value_token_map_valid" "value_outer_map_valid"
      "value_data_valid" "value_token_union_defined"
      "value_outer_union_defined" "value_token_union"
      "value_outer_union" "value_union_data" "value_token_nonnegative"
      "value_outer_nonnegative" "value_token_lookup"
      "value_outer_lookup" "value_token_contains"
      "value_outer_contains" "value_contains_data" "value_token_put"
      "value_outer_put" "value_insert_data"
      "VInt" "VBytes" "VString" "VBool" "VUnit" "VList"
      "VDataList" "VPairDataList" "VPair" "VPairData" "VData"
      "VArray" "VG1" "VG2" "VMlResult" "VConstr" "VNil" "VCons"
      "vlist_length" "vlist_drop"
      "DConstr" "DMap" "DList" "DI" "DB" "DNil" "DCons"
      "dlist_length" "dlist_drop" "DPNil" "DPCons"
      "dplist_length"))

  (define (expression-totality-safe-core/raw? expression)
    (case (smt-expr-tag expression)
      ((sym int bytes data-lit data-list-lit data-pair-list-lit
        const-list-lit bool string) #t)
      ((ite)
       (and (expression-totality-safe-core? (vector-ref expression 1))
            (expression-totality-safe-core? (vector-ref expression 2))
            (expression-totality-safe-core? (vector-ref expression 3))))
      ((let)
       (and (expression-totality-safe-core? (vector-ref expression 2))
            (expression-totality-safe-core? (vector-ref expression 3))))
      ((app)
       (and (or (member (vector-ref expression 1) total-application-heads)
                (member (vector-ref expression 1) indexed-tester-heads))
            (for-all expression-totality-safe-core?
                     (vector-ref expression 2))))
      (else #f)))
  (define current-expression-totality-cache (make-parameter #f))
  (define expression-totality-cache-missing
    (list 'expression-totality-cache-missing))
  (define (expression-totality-safe-core? expression)
    (let ((cache (current-expression-totality-cache)))
      (if cache
          (let ((cached
                 (hashtable-ref
                  cache expression expression-totality-cache-missing)))
            (if (not (eq? cached expression-totality-cache-missing))
                cached
                (let ((result
                       (expression-totality-safe-core/raw? expression)))
                  (hashtable-set! cache expression result)
                  result)))
          (parameterize
              ((current-expression-totality-cache (make-eq-hashtable)))
            (expression-totality-safe-core? expression)))))
  (define (expression-totality-safe? expression)
    (and (expression-renderer-safe? expression)
         (expression-totality-safe-core? expression)))

  (define (direct-val-symbol? declarations expression)
    (and (eq? (smt-expr-tag expression) 'sym)
         (eq? (declaration-sort declarations (vector-ref expression 1)) 'val)))
  (define (nonnegative-literal? expression)
    (and (eq? (smt-expr-tag expression) 'int)
         (>= (vector-ref expression 1) 0)))

  (define (input-sym-constant-safe-core? declarations constant)
    (case (sym-constant-tag constant)
      ((integer bytes string bool data data-list pair-data-list)
       (expression-totality-safe? (vector-ref constant 1)))
      ((unit) #t)
      ((constant-list array)
       (let* ((expression (vector-ref constant 1))
              (element-type
               (vector-ref constant
                           (if (eq? (sym-constant-tag constant)
                                    'constant-list)
                               3 2))))
         (and
          (eq? (smt-expr-tag expression) 'const-list-lit)
          (source-type-origin-unambiguous-core?
           validation-fuel element-type)
          (every?
           (lambda (item)
             (and
              (exact-constant-valid-core? validation-fuel item)
              (equal? (exact-const-type item) element-type)))
           (vector-ref expression 1)))))
      ((pair-data)
       (and (expression-totality-safe? (vector-ref constant 1))
            (expression-totality-safe? (vector-ref constant 2))))
      ((g1)
       (equal? (vector-ref constant 1) (smt-sym "g1_default")))
      ((g2)
       (equal? (vector-ref constant 1) (smt-sym "g2_default")))
      ((ml)
       (equal? (vector-ref constant 1) (smt-sym "ml_default")))
      (else #f)))
  (define (input-constant-value-safe-core? declarations value)
    (case (sym-value-tag value)
      ((constant)
       (input-sym-constant-safe-core? declarations (vector-ref value 1)))
      ((pair)
       (and (input-constant-value-safe-core? declarations (vector-ref value 1))
            (input-constant-value-safe-core? declarations (vector-ref value 2))))
      (else #f)))
  (define (symbolic-value-input-safe-core? declarations value)
    (case (sym-value-tag value)
      ((constant)
       (input-sym-constant-safe-core? declarations (vector-ref value 1)))
      ;; Dynamic type metadata is compiler-derived evidence, not a public
      ;; assertion channel.  A caller-provided Val must enter untyped and any
      ;; type-sensitive consumer will either derive its type internally or
      ;; produce a conservative timeout.
      ((dynamic)
       (and (= (vector-length value) 3)
            (not (vector-ref value 2))
            (direct-val-symbol? declarations (vector-ref value 1))))
      ((pair)
       (and (input-constant-value-safe-core? declarations (vector-ref value 1))
            (input-constant-value-safe-core? declarations (vector-ref value 2))))
      ((constructor)
       (and (nonnegative-literal? (vector-ref value 1))
            (for-all (lambda (field)
                       (symbolic-value-input-safe-core? declarations field))
                     (vector-ref value 2))))
      ((lambda delay)
       (for-all (lambda (item)
                  (symbolic-value-input-safe-core? declarations item))
                (vector-ref value 2)))
      ((builtin)
       (and (builtin-allowed? (vector-ref value 1))
            (for-all (lambda (argument)
                       (symbolic-value-input-safe-core? declarations argument))
                     (vector-ref value 2))))
      (else #f)))
  (define (symbolic-value-input-safe? declarations value)
    (and (datum-acyclic? value)
         (attempt (lambda ()
                    (symbolic-value-input-safe-core? declarations value))) #t))

  (define (required-assumptions-present? declaration)
    (let ((required
           (required-declaration-assumptions
            (symbolic-declaration-name declaration)
            (symbolic-declaration-sort declaration)
            (symbolic-declaration-value declaration))))
      (and required
           (for-all
            (lambda (expected)
              (exists (lambda (actual) (equal? actual expected))
                      (symbolic-declaration-assumptions declaration)))
            required))))

  (define (metadata-sort? sort tag length)
    (and (vector? sort)
         (= (vector-length sort) length)
         (eq? (vector-ref sort 0) tag)))

  (define (declaration-raw-sort declarations name)
    (let ((found
           (find (lambda (declaration)
                   (string=? (symbolic-declaration-name declaration) name))
                 declarations)))
      (and found (symbolic-declaration-sort found))))

  ;; Composed Data may refer only to declarations whose checked kind supplies
  ;; the corresponding validity guard.  In particular, composed-data cannot
  ;; refer to another composed-data declaration, which rules out equality
  ;; cycles with no validating leaf.
  (define (composed-reference-safe? declarations self-name expression expected)
    (and
     (eq? (smt-expr-tag expression) 'sym)
     (let* ((name (vector-ref expression 1))
            (sort (and (not (string=? name self-name))
                       (declaration-raw-sort declarations name))))
       (case expected
         ((int) (eq? sort 'int))
         ((bytes)
          (or (eq? sort 'bytes)
              (metadata-sort? sort 'bounded-bytes 2)))
         ((data)
          (or (eq? sort 'data)
              (metadata-sort? sort 'bounded-data 3)))
         ((data-list)
          (or (eq? sort 'data-list)
              (metadata-sort? sort 'bounded-data-list 4)))
         ((data-pair-list) (eq? sort 'data-pair-list))
         (else #f)))))

  (define (exact-constructor-application? expression name arity)
    (and (eq? (smt-expr-tag expression) 'app)
         (string=? (vector-ref expression 1) name)
         (= (length (vector-ref expression 2)) arity)))

  ;; Prove validity of the restricted constructor language emitted by the
  ;; fixture-free context builder.  This is a compiler-side compositional
  ;; check, not an SMT assumption and not a UPLC pre-checker.
  (define (composed-data-expression-safe? declarations self-name expression
                                          expected)
    (case (smt-expr-tag expression)
      ((sym)
       (or
        (composed-reference-safe?
         declarations self-name expression expected)
        (and (eq? expected 'bytes)
             (string=? (vector-ref expression 1)
                       "(as seq.empty Bytes)"))))
      ((int) (eq? expected 'int))
      ((bytes) (eq? expected 'bytes))
      ((data-lit) (eq? expected 'data))
      ((data-list-lit) (eq? expected 'data-list))
      ((data-pair-list-lit) (eq? expected 'data-pair-list))
      ((ite)
       (and
        (expression-totality-safe? (vector-ref expression 1))
        (expression-has-sort? declarations (vector-ref expression 1) 'bool)
        (composed-data-expression-safe?
         declarations self-name (vector-ref expression 2) expected)
        (composed-data-expression-safe?
         declarations self-name (vector-ref expression 3) expected)))
      ((app)
       (let ((arguments (vector-ref expression 2)))
         (case expected
           ((data)
            (cond
             ((exact-constructor-application? expression "DConstr" 2)
              (and
               (composed-data-expression-safe?
                declarations self-name (car arguments) 'int)
               (composed-data-expression-safe?
                declarations self-name (cadr arguments) 'data-list)))
             ((exact-constructor-application? expression "DMap" 1)
              (composed-data-expression-safe?
               declarations self-name (car arguments) 'data-pair-list))
             ((exact-constructor-application? expression "DList" 1)
              (composed-data-expression-safe?
               declarations self-name (car arguments) 'data-list))
             ((exact-constructor-application? expression "DI" 1)
              (composed-data-expression-safe?
               declarations self-name (car arguments) 'int))
             ((exact-constructor-application? expression "DB" 1)
              (composed-data-expression-safe?
               declarations self-name (car arguments) 'bytes))
             (else #f)))
           ((data-list)
            (cond
             ((exact-constructor-application? expression "DNil" 0) #t)
             ((exact-constructor-application? expression "DCons" 2)
              (and
               (composed-data-expression-safe?
                declarations self-name (car arguments) 'data)
               (composed-data-expression-safe?
                declarations self-name (cadr arguments) 'data-list)))
             (else #f)))
           ((data-pair-list)
            (cond
             ((exact-constructor-application? expression "DPNil" 0) #t)
             ((exact-constructor-application? expression "DPCons" 3)
              (and
               (composed-data-expression-safe?
                declarations self-name (car arguments) 'data)
               (composed-data-expression-safe?
                declarations self-name (cadr arguments) 'data)
               (composed-data-expression-safe?
                declarations self-name (caddr arguments) 'data-pair-list)))
             (else #f)))
           (else #f))))
      (else #f)))

  (define (declaration-input-safe-core? declarations declaration)
    (let ((name (symbolic-declaration-name declaration))
          (sort (symbolic-declaration-sort declaration))
          (value (symbolic-declaration-value declaration)))
      (and
       (cond
        ((metadata-sort? sort 'bounded-bytes 2)
         (and (eq? (sym-value-tag value) 'constant)
              (eq? (sym-constant-tag (vector-ref value 1)) 'bytes)
              (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name))))
        ((metadata-sort? sort 'bounded-data 3)
         (and (eq? (sym-value-tag value) 'constant)
              (eq? (sym-constant-tag (vector-ref value 1)) 'data)
              (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name))))
        ((metadata-sort? sort 'bounded-data-list 4)
         (and (eq? (sym-value-tag value) 'constant)
              (eq? (sym-constant-tag (vector-ref value 1)) 'data-list)
              (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name))))
        ((eq? sort 'composed-data)
         (and
          (eq? (sym-value-tag value) 'constant)
          (eq? (sym-constant-tag (vector-ref value 1)) 'data)
          (composed-data-expression-safe?
           declarations name (vector-ref (vector-ref value 1) 1) 'data)))
        ((eq? sort 'arbitrary-data)
         (and (eq? (sym-value-tag value) 'constant)
              (eq? (sym-constant-tag (vector-ref value 1)) 'data)
              (equal? (vector-ref (vector-ref value 1) 1)
                      (smt-sym name))))
        (else
         (case sort
         ((int)
          (or
           (and (eq? (sym-value-tag value) 'constant)
                (eq? (sym-constant-tag (vector-ref value 1)) 'integer)
                (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name)))
           (and (eq? (sym-value-tag value) 'constructor)
                (equal? (vector-ref value 1) (smt-sym name))
                (for-all
                 (lambda (field)
                   (symbolic-value-input-safe-core? declarations field))
                 (vector-ref value 2)))))
         ((bool bytes string data-list)
          (and (eq? (sym-value-tag value) 'constant)
               (eq? (sym-constant-tag (vector-ref value 1)) sort)
               (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name))))
         ((data)
          (and (eq? (sym-value-tag value) 'constant)
               (eq? (sym-constant-tag (vector-ref value 1)) 'data)
               (expression-totality-safe?
                (vector-ref (vector-ref value 1) 1))))
         ((data-pair-list)
          (and (eq? (sym-value-tag value) 'constant)
               (eq? (sym-constant-tag (vector-ref value 1))
                    'pair-data-list)
               (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name))))
         ((val)
          (and (eq? (sym-value-tag value) 'dynamic)
               (= (vector-length value) 3)
               (not (vector-ref value 2))
               (equal? (vector-ref value 1) (smt-sym name))))
          (else #f))))
       (required-assumptions-present? declaration)
       (for-all expression-totality-safe?
                (symbolic-declaration-assumptions declaration)))))

  (define (declarations-input-safe? declarations)
    (and (list? declarations)
         (attempt
          (lambda ()
            (for-all
             (lambda (declaration)
               (and (symbolic-declaration? declaration)
                    (declaration-input-safe-core? declarations declaration)))
             declarations))) #t))

  (define (sym-constant-renderer-safe-core? constant)
    (case (sym-constant-tag constant)
      ((integer bytes string bool data constant-list data-list pair-data-list
        array g1 g2 ml)
       (expression-renderer-safe? (vector-ref constant 1)))
      ((unit) #t)
      ((pair-data)
       (and (expression-renderer-safe? (vector-ref constant 1))
            (expression-renderer-safe? (vector-ref constant 2))))
      (else #f)))
  (define (symbolic-value-renderer-safe-core? value)
    (case (sym-value-tag value)
      ((constant)
       (sym-constant-renderer-safe-core? (vector-ref value 1)))
      ((dynamic runtime)
       (expression-renderer-safe? (vector-ref value 1)))
      ((pair)
       (and (symbolic-value-renderer-safe-core? (vector-ref value 1))
            (symbolic-value-renderer-safe-core? (vector-ref value 2))))
      ((constructor)
       (and (expression-renderer-safe? (vector-ref value 1))
            (for-all symbolic-value-renderer-safe-core?
                     (vector-ref value 2))))
      ((lambda delay)
       (for-all symbolic-value-renderer-safe-core? (vector-ref value 2)))
      ((builtin)
       (for-all symbolic-value-renderer-safe-core? (vector-ref value 2)))
      (else #f)))

  (define (declarations-renderer-safe? declarations)
    (and (list? declarations)
         (attempt
          (lambda ()
            (for-all
             (lambda (declaration)
               (and (symbolic-declaration? declaration)
                    (declaration-name-renderer-safe?
                     (symbolic-declaration-name declaration))
                    (symbolic-value-renderer-safe-core?
                     (symbolic-declaration-value declaration))
                    (expressions-renderer-safe?
                     (symbolic-declaration-assumptions declaration))))
             declarations))) #t))
  (define (declaration-names-distinct? declarations)
    (and (list? declarations)
         (attempt
          (lambda ()
            (let loop ((remaining declarations) (names '()))
              (if (null? remaining) #t
                  (let ((name
                         (symbolic-declaration-name (car remaining))))
                    (and (not (member name names))
                         (loop (cdr remaining) (cons name names)))))))) #t))

  (define (symbolic-value-no-opaque-core? value)
    (case (sym-value-tag value)
      ((constant dynamic runtime) #t)
      ((pair)
       (and (symbolic-value-no-opaque-core? (vector-ref value 1))
            (symbolic-value-no-opaque-core? (vector-ref value 2))))
      ((constructor)
       (for-all symbolic-value-no-opaque-core? (vector-ref value 2)))
      ((lambda delay)
       (and (term-supported-core? validation-fuel (vector-ref value 1))
            (for-all symbolic-value-no-opaque-core? (vector-ref value 2))))
      ((builtin)
       (and (builtin-allowed? (vector-ref value 1))
            (for-all symbolic-value-no-opaque-core? (vector-ref value 2))))
      (else #f)))
  (define (symbolic-value-no-opaque? value)
    (and (datum-acyclic? value)
         (attempt (lambda () (symbolic-value-no-opaque-core? value))) #t))

  ;;; ---- Complete checked input gates -----------------------------------

  (define (declaration-environment-no-opaque? declarations)
    (and (list? declarations)
         (for-all
          (lambda (declaration)
            (and (symbolic-declaration? declaration)
                 (symbolic-value-no-opaque?
                  (symbolic-declaration-value declaration))))
          declarations)))
  (define (input-accepted? declarations term)
    (and (declaration-environment-no-opaque? declarations)
         (declarations-renderer-safe? declarations)
         (declarations-sort-safe? declarations)
         (declarations-input-safe? declarations)
         (declaration-names-distinct? declarations)
         (uplc-term-valid? term)))
  (define (assertions-accepted? assertions)
    (and (list? assertions)
         (for-all
          (lambda (assertion)
            (and (uplc-assertion? assertion)
                 (exact-integer? (uplc-assertion-fuel assertion))
                 (>= (uplc-assertion-fuel assertion) 0)
                 (uplc-expectation? (uplc-assertion-expectation assertion))
                 (uplc-term-valid? (uplc-assertion-term assertion))))
          assertions)))
  (define (input-with-assertions-accepted? declarations assertions term)
    (and (input-accepted? declarations term)
         (assertions-accepted? assertions)))
  (define (assertion-set-input-accepted? declarations assertions)
    (and (declaration-environment-no-opaque? declarations)
         (declarations-renderer-safe? declarations)
         (declarations-sort-safe? declarations)
         (declarations-input-safe? declarations)
         (declaration-names-distinct? declarations)
         (assertions-accepted? assertions)))

  ;;; ---- Generated command stream/output checks ------------------------

  ;; Capture one private canonical copy at library initialization.  The
  ;; prelude module returns a fresh tree, so this witness aliases neither its
  ;; private template nor any public view, and validation does not repeatedly
  ;; deep-copy the full prelude for every generated command.
  (define private-fixed-prelude-forms compiler-full-prelude-forms)

  (define (fixed-prelude-command? command)
    (and (vector? command)
         (= (vector-length command) 2)
         (eq? (smt-command-tag command) 'form)
         ;; This private canonical witness is never shared with callers or
         ;; generated AST.
         (exists (lambda (expected-form)
                   (equal? (vector-ref command 1) expected-form))
                 private-fixed-prelude-forms)))
  (define (checked-declaration-command? declarations name sort)
    (exists
     (lambda (declaration)
       (and (string=? (symbolic-declaration-name declaration) name)
            (eq? (declaration-semantic-sort
                  (symbolic-declaration-sort declaration))
                 sort)))
     declarations))

  (define (ascii-digit? character)
    (and (char>=? character #\0) (char<=? character #\9)))

  (define (digit-run-end name start)
    (let loop ((index start))
      (if (and (< index (string-length name))
               (ascii-digit? (string-ref name index)))
          (loop (+ index 1))
          (and (> index start) index))))

  ;; Return (query-namespace binding-id projection), or #f.  Native function
  ;; names are deliberately outside the caller-controlled `$u$` namespace.
  (define (native-recursive-name-parts name)
    (and
     (string-prefix? "$rec$" name)
     (let* ((first-start 5)
            (first-end (digit-run-end name first-start)))
       (and first-end (< first-end (string-length name))
            (char=? (string-ref name first-end) #\$)
            (let* ((second-start (+ first-end 1))
                   (second-end (digit-run-end name second-start)))
              (and second-end (< second-end (string-length name))
                   (char=? (string-ref name second-end) #\$)
                   (let ((projection
                          (substring name (+ second-end 1)
                                     (string-length name))))
                     (and (member projection
                                  '("run" "vlist" "dlist" "dplist"
                                    "dispatch" "scc"))
                          (list (substring name first-start first-end)
                                (substring name second-start second-end)
                                projection)))))))))

  (define (native-binder-name? name)
    (and (string-prefix? "$u$9_" name)
         (> (string-length name) 5)
         (declaration-name-renderer-safe? name)))

  (define (distinct-strings? names)
    (let loop ((remaining names) (seen '()))
      (if (null? remaining) #t
          (and (not (member (car remaining) seen))
               (loop (cdr remaining) (cons (car remaining) seen))))))

  (define (all-but-last values)
    (if (or (null? values) (null? (cdr values)))
        '()
        (cons (car values) (all-but-last (cdr values)))))

  (define (native-recursive-arguments-safe?
           arguments fuel-sort variant)
    (and
     (list? arguments) (>= (length arguments) 2)
     (for-all
      (lambda (argument)
        (and (pair? argument)
             (string? (car argument))
             (native-binder-name? (car argument))
             (memq (cdr argument)
                   '(int native-fuel val val-list data-list
                     data-pair-list))))
     arguments)
     (eq? (cdar arguments) fuel-sort)
     (let ((value-arguments (cdr arguments)))
       (cond
        ((string=? variant "vlist")
         (and
          (for-all (lambda (argument) (eq? (cdr argument) 'val))
                   (all-but-last value-arguments))
          (eq? (cdr (car (reverse value-arguments))) 'val-list)))
        ((string=? variant "dlist")
         (and
          (for-all (lambda (argument) (eq? (cdr argument) 'val))
                   (all-but-last value-arguments))
          (eq? (cdr (car (reverse value-arguments))) 'data-list)))
        ((string=? variant "dplist")
         (and
          (for-all (lambda (argument) (eq? (cdr argument) 'val))
                   (all-but-last value-arguments))
          (eq? (cdr (car (reverse value-arguments))) 'data-pair-list)))
        ((string=? variant "scc")
         (and
          (pair? value-arguments)
          (eq? (cdar value-arguments) 'int)
          (let ((payload (cdr value-arguments)))
            (or
             (for-all
              (lambda (argument) (eq? (cdr argument) 'val)) payload)
             (and
              (pair? payload)
              (for-all
               (lambda (argument) (eq? (cdr argument) 'val))
               (all-but-last payload))
              (eq? (cdr (car (reverse payload))) 'val-list))))))
        ;; Generic run functions and list dispatchers encode captures and
        ;; ordinary arguments as Val.
        (else
         (for-all (lambda (argument) (eq? (cdr argument) 'val))
                  value-arguments))))
     (distinct-strings? (map car arguments))))

  (define (native-recursive-declaration-safe? declaration)
    (and
     (smt-recursive-declaration? declaration)
     (let ((parts
            (native-recursive-name-parts
             (smt-recursive-declaration-name declaration))))
       (and
        parts
        (let* ((variant (caddr parts))
               (arguments
                (smt-recursive-declaration-arguments declaration))
               ;; Syntactic-recursion list dispatchers use NativeFuel.  The
               ;; whole-program closure backend's finite call-target
               ;; dispatchers use the same integer CEK fuel as their lambda
               ;; bodies.  Both remain structurally checked below.
               (fuel-sort
                (cond
                 ((member variant '("run" "scc")) 'int)
                 ((member variant '("dispatch" "vlist"))
                  (and (pair? arguments) (cdar arguments)))
                 (else 'native-fuel))))
          (and
           (or (not (member variant '("dispatch" "vlist")))
               (memq fuel-sort '(int native-fuel)))
           (native-recursive-arguments-safe?
            arguments fuel-sort variant)))))
     (eq? (smt-recursive-declaration-sort declaration) 'native-result)))

  (define (native-recursive-declarations-safe? declarations)
    (and
     (list? declarations) (pair? declarations)
     (for-all native-recursive-declaration-safe? declarations)
     (distinct-strings?
      (map smt-recursive-declaration-name declarations))))

  (define (recursive-command-shape-safe? command)
    (and
     (= (vector-length command) 3)
     (let ((declarations (smt-command-recursive-declarations command))
           (bodies (smt-command-recursive-bodies command)))
       (and (native-recursive-declarations-safe? declarations)
            (list? bodies)
            (= (length declarations) (length bodies))
            (expressions-renderer-safe? bodies)))))

  (define (define-function-declaration command)
    (and
     (vector? command) (= (vector-length command) 5)
     (eq? (smt-command-tag command) 'define-fun)
     (smt-recursive-declaration
      (vector-ref command 1)
      (vector-ref command 2)
      (vector-ref command 3))))

  (define (generated-define-function-shape-safe? command)
    (let ((declaration (define-function-declaration command)))
      (and declaration
           (native-recursive-declaration-safe? declaration)
           (expression-renderer-safe? (vector-ref command 4)))))

  (define (generated-command-safe? declarations command)
    (and (vector? command) (> (vector-length command) 0)
         (case (smt-command-tag command)
           ((form) (fixed-prelude-command? command))
           ;; Raw text is never admitted at the production boundary.
           ((raw comment set-logic declare-fun check-sat get-value)
            #f)
           ((define-fun) (generated-define-function-shape-safe? command))
           ((define-funs-rec) (recursive-command-shape-safe? command))
           ((declare-const)
            (and (= (vector-length command) 3)
                 (checked-declaration-command?
                  declarations (vector-ref command 1)
                  (vector-ref command 2))))
           ((assert) (= (vector-length command) 2))
           ((check-sat-using)
            (and (= (vector-length command) 2)
                 (equal? (vector-ref command 1) z3-query-tactic-form)))
           ((get-model) (= (vector-length command) 1))
           (else #f))))
  (define (generated-commands-safe? declarations script)
    (and (smt-command-script? script)
         (list? (smt-script-commands script))
         (for-all (lambda (command)
                    (generated-command-safe? declarations command))
                  (smt-script-commands script))))

  (define (script-generated-function-commands script)
    (filter
     (lambda (command)
       (and (vector? command) (> (vector-length command) 0)
            (memq (smt-command-tag command)
                  '(define-fun define-funs-rec))))
     (smt-script-commands script)))

  (define (generated-function-command-declarations command)
    (case (smt-command-tag command)
      ((define-fun) (list (define-function-declaration command)))
      ((define-funs-rec)
       (smt-command-recursive-declarations command))
      (else '())))

  (define (recursive-signature declaration)
    (list
     (smt-recursive-declaration-name declaration)
     (map cdr (smt-recursive-declaration-arguments declaration))
     (smt-recursive-declaration-sort declaration)))

  (define (parallel-recursive-bodies-safe? declarations signatures
                                           recursive-declarations bodies)
    (cond
     ((null? recursive-declarations) (null? bodies))
     ((null? bodies) #f)
     (else
      (let* ((declaration (car recursive-declarations))
             (body (car bodies))
             (local-symbols
              (smt-recursive-declaration-arguments declaration)))
        (and
         (eq? (expression-sort-core
               declarations local-symbols signatures body)
              (smt-recursive-declaration-sort declaration))
         (parallel-recursive-bodies-safe?
          declarations signatures
          (cdr recursive-declarations) (cdr bodies)))))))

  (define (generated-recursive-definitions-safe? declarations script)
    (and
     (smt-command-script? script)
     (let* ((commands (script-generated-function-commands script))
            (recursive-declarations
             (apply append
                    (map generated-function-command-declarations commands)))
            (signatures (map recursive-signature recursive-declarations))
            (names (map car signatures)))
       (and
        (distinct-strings? names)
        (let loop ((remaining commands) (earlier-signatures '()))
          (if (null? remaining)
              #t
              (let* ((command (car remaining))
                     (command-declarations
                      (generated-function-command-declarations command))
                     (local-signatures
                      (map recursive-signature command-declarations)))
                ;; Definitions in this group are mutually visible.  SMT-LIB
                ;; also permits calls to earlier groups, while later SCCs are
                ;; deliberately not in scope yet.
                (and
                 (parallel-recursive-bodies-safe?
                  declarations
                  (append
                   (if (eq? (smt-command-tag command) 'define-funs-rec)
                       local-signatures
                       '())
                   earlier-signatures)
                  command-declarations
                  (if (eq? (smt-command-tag command) 'define-fun)
                      (list (vector-ref command 4))
                      (smt-command-recursive-bodies command)))
                 (loop
                  (cdr remaining)
                  (append earlier-signatures local-signatures))))))))))
  (define (solver-control-command? command)
    (and (vector? command) (> (vector-length command) 0)
         (memq (smt-command-tag command)
               '(check-sat check-sat-using get-model get-value)) #t))
  (define (generated-solver-control-safe? script)
    (and
     (smt-command-script? script)
     (let ((reversed (reverse (smt-script-commands script))))
       (and (>= (length reversed) 2)
            (equal? (car reversed) smt-get-model)
            (let ((query (cadr reversed)))
              (and (vector? query) (= (vector-length query) 2)
                   (eq? (smt-command-tag query) 'check-sat-using)
                   (equal? (vector-ref query 1) z3-query-tactic-form)))
            (for-all (lambda (command)
                       (not (solver-control-command? command)))
                     (cddr reversed))))))
  (define (generated-assertions-renderer-safe? script)
    (and (smt-command-script? script)
         (expressions-renderer-safe? (smt-script-assertions script))))
  (define (generated-assertions-sort-safe? declarations script)
    (and
     (smt-command-script? script)
     (let* ((recursive-declarations
             (apply append
                    (map generated-function-command-declarations
                         (script-generated-function-commands script))))
            (signatures (map recursive-signature recursive-declarations)))
       (for-all
        (lambda (expression)
          (eq? (expression-sort-core declarations '() signatures expression)
               'bool))
        (smt-script-assertions script)))))
  (define (output-accepted? declarations script)
    ;; Standalone callers do not get to assume the input-stage declaration
    ;; checks.  Re-run every proof-free declaration invariant here so this
    ;; predicate cannot turn an injected declaration into a trusted output.
    (and (declarations-renderer-safe? declarations)
         (declarations-sort-safe? declarations)
         (declarations-input-safe? declarations)
         (declaration-names-distinct? declarations)
         (generated-commands-safe? declarations script)
         (generated-recursive-definitions-safe? declarations script)
         (generated-solver-control-safe? script)
         (generated-assertions-renderer-safe? script)
         (generated-assertions-sort-safe? declarations script)))
)
