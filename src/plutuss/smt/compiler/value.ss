;;; Symbolic UPLC values, guarded outcomes, literal embedding, and projections.
;;;
;;; This module is compiler IR only.  It imports neither refinement types nor
;;; the CEK runtime; the evaluator owns the small ground-builtin adapter.
(library (plutuss smt compiler value)
  (export
   ;; constant-list length certificates
   length-unknown length-exact length-hint-tag length-hint-value
   infer-constant-list-length known-constant-list-length
   ;; symbolic constants and values
   sym-constant-integer sym-constant-bytes sym-constant-string
   sym-constant-bool sym-constant-unit sym-constant-data
   sym-constant-value
   sym-constant-list sym-constant-data-list sym-constant-pair-data-list
   sym-constant-pair-data sym-constant-array
   sym-constant-g1 sym-constant-g2 sym-constant-ml
   sym-constant-tag
   sym-value-constant sym-value-dynamic sym-value-runtime
   sym-value-pair sym-value-constructor
   sym-value-lambda sym-value-delay sym-value-builtin
   sym-value-recursive sym-value-fix-seed sym-value-tag
   symbolic-value-builtin-type
   ;; outcomes
   outcome-ok outcome-error outcome-timeout outcome-tag outcome-path
   outcome-value successful-outcomes error-outcomes timeout-outcomes
   guard-outcome carry-error carry-timeout bind-success bind-outcomes
   map-outcome-path
   ;; literal encodings
   exact-constant-from-uplc exact-constant-from-text-uplc
   exact-constant-from-flat-uplc symbolic-value-from-exact-constant
   symbolic-value-exact-literal
   symbolic-constant-from-uplc smt-data-list-expression
   smt-data-pair-list-expression smt-value-list-expression
   encode-symbolic-value symbolic-value-literal
   ;; projections
   projection projection-guard projection-value projection-pure projection-fail
   projection-map projection-map2 projection-map3
   project-integer project-bytes project-string project-bool project-data
   project-value
   project-data-list project-pair-data-list project-constant-list
   project-array project-pair-data project-pair project-constant-value
   unit-value-guard checked-projection checked-bool checked-constant
   checked-continuation
   known-symbolic-constant-list-length constant-list-cons-value
   constant-list-tail-value constant-list-branches)
  (import (chezscheme) (plutuss smt syntax))

  ;;; ---- Constant-list length hints --------------------------------------

  (define length-unknown (immutable-vector 'unknown))
  (define (length-exact length) (immutable-vector 'exact length))
  (define (length-hint-tag hint) (vector-ref hint 0))
  (define (length-hint-value hint)
    (and (eq? (length-hint-tag hint) 'exact) (vector-ref hint 1)))

  (define (app-with-arity? expression name arity)
    (and (smt-expr? expression)
         (eq? (smt-expr-tag expression) 'app)
         (string=? (vector-ref expression 1) name)
         (= (length (vector-ref expression 2)) arity)))

  ;; #f means unknown.  Exact zero is the integer 0 and remains truthy in
  ;; Scheme, so it is safe to use as an option value.
  (define (infer-constant-list-length expression)
    (case (smt-expr-tag expression)
      ((const-list-lit) (length (vector-ref expression 1)))
      ((app)
       (cond
        ((app-with-arity? expression "VCons" 2)
         (let ((tail-length
                (infer-constant-list-length
                 (cadr (vector-ref expression 2)))))
           (and tail-length (+ tail-length 1))))
        ((app-with-arity? expression "vtail" 1)
         (let ((source-length
                (infer-constant-list-length
                 (car (vector-ref expression 2)))))
           (and source-length (> source-length 0) (- source-length 1))))
        (else #f)))
      ((ite)
       (let ((yes (infer-constant-list-length (vector-ref expression 2)))
             (no (infer-constant-list-length (vector-ref expression 3))))
         (and yes no (= yes no) yes)))
      (else #f)))

  (define (known-constant-list-length hint expression)
    (and (eq? (length-hint-tag hint) 'exact)
         (let ((inferred (infer-constant-list-length expression))
               (cached (vector-ref hint 1)))
           (and inferred (= inferred cached) cached))))

  (define (hint-cons hint)
    (if (eq? (length-hint-tag hint) 'exact)
        (length-exact (+ (vector-ref hint 1) 1))
        length-unknown))

  (define (hint-tail hint)
    (if (and (eq? (length-hint-tag hint) 'exact)
             (> (vector-ref hint 1) 0))
        (length-exact (- (vector-ref hint 1) 1))
        length-unknown))

  (define (hint-ite yes no)
    (if (and (eq? (length-hint-tag yes) 'exact)
             (eq? (length-hint-tag no) 'exact)
             (= (vector-ref yes 1) (vector-ref no 1)))
        (length-exact (vector-ref yes 1))
        length-unknown))

  ;;; ---- Symbolic constants and values -----------------------------------

  (define (sym-constant-integer expression) (immutable-vector 'integer expression))
  (define (sym-constant-bytes expression) (immutable-vector 'bytes expression))
  (define (sym-constant-string expression) (immutable-vector 'string expression))
  (define (sym-constant-bool expression) (immutable-vector 'bool expression))
  (define sym-constant-unit (immutable-vector 'unit))
  (define (sym-constant-data expression) (immutable-vector 'data expression))
  ;; CIP-153 Value is represented by its canonical Data map.  The fixed Val
  ;; datatype predates CIP-153, so its compiler-private encoding uses the
  ;; impossible UPLC constructor tag -2 with one VData field. Ordinary UPLC
  ;; constructors require nonnegative tags, keeping Value distinct from Data
  ;; without changing the reviewed public datatype declaration.
  (define (sym-constant-value expression) (immutable-vector 'value expression))
  (define (sym-constant-list expression hint element-type)
    (immutable-vector 'constant-list expression hint element-type))
  (define (sym-constant-data-list expression) (immutable-vector 'data-list expression))
  (define (sym-constant-pair-data-list expression)
    (immutable-vector 'pair-data-list expression))
  (define (sym-constant-pair-data first second)
    (immutable-vector 'pair-data first second))
  (define (sym-constant-array expression element-type)
    (immutable-vector 'array expression element-type))
  (define (sym-constant-g1 expression) (immutable-vector 'g1 expression))
  (define (sym-constant-g2 expression) (immutable-vector 'g2 expression))
  (define (sym-constant-ml expression) (immutable-vector 'ml expression))
  (define (sym-constant-tag constant) (vector-ref constant 0))

  (define (sym-value-constant constant) (immutable-vector 'constant constant))
  (define sym-value-dynamic
    (case-lambda
      ((expression) (immutable-vector 'dynamic expression #f))
      ((expression builtin-type)
       (immutable-vector 'dynamic expression builtin-type))))
  ;; A compiler-produced runtime Val may be either first-order or a private
  ;; closure encoding.  Unlike `dynamic`, it carries no ambient `val_valid`
  ;; assumption; public first-order observations must check that predicate.
  (define (sym-value-runtime expression) (immutable-vector 'runtime expression))
  (define (sym-value-pair first second) (immutable-vector 'pair first second))
  (define (sym-value-constructor tag fields) (immutable-vector 'constructor tag fields))
  (define (sym-value-lambda body environment) (immutable-vector 'lambda body environment))
  (define (sym-value-delay body environment) (immutable-vector 'delay body environment))
  (define (sym-value-builtin builtin arguments expected)
    (immutable-vector 'builtin builtin arguments expected))
  (define (sym-value-recursive id arguments arity depth-cost)
    (immutable-vector 'recursive id arguments arity depth-cost))
  (define (sym-value-fix-seed id arguments arity depth-cost)
    (immutable-vector 'fix-seed id arguments arity depth-cost))
  (define (sym-value-tag value) (vector-ref value 0))

  ;; Return the concrete UPLC BuiltinType when it is preserved by the
  ;; compiler IR.  #f means that the SMT Val came from an untyped dynamic
  ;; boundary; type-sensitive consumers must keep that path unresolved.
  (define (symbolic-value-builtin-type value)
    (case (sym-value-tag value)
      ((dynamic runtime)
       (and (> (vector-length value) 2) (vector-ref value 2)))
      ((pair)
       (let ((first (symbolic-value-builtin-type (vector-ref value 1)))
             (second (symbolic-value-builtin-type (vector-ref value 2))))
         (and first second (list 'pair first second))))
      ((constant)
       (let ((constant (vector-ref value 1)))
         (case (sym-constant-tag constant)
           ((integer) 'integer)
           ((bytes) 'bytestring)
           ((string) 'string)
           ((bool) 'bool)
           ((unit) 'unit)
           ((data) 'data)
           ((value) 'value)
           ((constant-list) (list 'list (vector-ref constant 3)))
           ((data-list) '(list data))
           ((pair-data-list) '(list (pair data data)))
           ((pair-data) '(pair data data))
           ((array) (list 'array (vector-ref constant 2)))
           ((g1) 'g1)
           ((g2) 'g2)
           ((ml) 'ml)
           (else #f))))
      (else #f)))

  ;;; ---- Guarded outcomes -------------------------------------------------

  (define (outcome-ok path value) (immutable-vector 'ok path value))
  (define (outcome-error path) (immutable-vector 'error path))
  (define (outcome-timeout path) (immutable-vector 'timeout path))
  (define (outcome-tag outcome) (vector-ref outcome 0))
  (define (outcome-path outcome) (vector-ref outcome 1))
  (define (outcome-value outcome)
    (and (eq? (outcome-tag outcome) 'ok) (vector-ref outcome 2)))

  (define (successful-outcomes value) (list (outcome-ok smt-true value)))

  ;; Keep the convenient value-like API while returning a fresh spine at each
  ;; reference.  Otherwise an importer can mutate the exported list and poison
  ;; every later evaluation in the process.
  (define (fresh-error-outcomes) (list (outcome-error smt-true)))
  (define (fresh-timeout-outcomes) (list (outcome-timeout smt-true)))
  (define-syntax error-outcomes
    (identifier-syntax (fresh-error-outcomes)))
  (define-syntax timeout-outcomes
    (identifier-syntax (fresh-timeout-outcomes)))

  (define (guard-outcome guard outcome)
    (case (outcome-tag outcome)
      ((ok) (outcome-ok (smt-and guard (outcome-path outcome))
                        (outcome-value outcome)))
      ((error) (outcome-error (smt-and guard (outcome-path outcome))))
      ((timeout) (outcome-timeout (smt-and guard (outcome-path outcome))))
      (else
       (assertion-violation 'guard-outcome "invalid symbolic outcome" outcome))))

  (define (carry-error path)
    (if (smt-false? path) '() (list (outcome-error path))))

  (define (carry-timeout path)
    (if (smt-false? path) '() (list (outcome-timeout path))))

  (define (bind-success path value continuation)
    (if (smt-false? path)
        '()
        (map (lambda (outcome) (guard-outcome path outcome))
             (continuation value))))

  (define (append-map procedure values)
    (if (null? values) '()
        (append (procedure (car values))
                (append-map procedure (cdr values)))))

  (define (bind-outcomes outcomes continuation)
    (append-map
     (lambda (outcome)
       (case (outcome-tag outcome)
         ((ok) (bind-success (outcome-path outcome)
                             (outcome-value outcome) continuation))
         ((error) (carry-error (outcome-path outcome)))
         ((timeout) (carry-timeout (outcome-path outcome)))
         (else
          (assertion-violation 'bind-outcomes
                               "invalid symbolic outcome" outcome))))
     outcomes))

  (define (map-outcome-path guard outcomes)
    (map (lambda (outcome) (guard-outcome guard outcome)) outcomes))

  ;;; ---- Literal embedding and first-order Val encoding ------------------

  (define (smt-value-list-expression values)
    (if (null? values)
        (smt-app "VNil" '())
        (smt-app "VCons"
                 (list (car values)
                       (smt-value-list-expression (cdr values))))))

  (define (smt-data-list-expression values)
    (if (null? values)
        (smt-app "DNil" '())
        (smt-app "DCons"
                 (list (car values)
                       (smt-data-list-expression (cdr values))))))

  (define (smt-data-pair-list-expression values)
    (if (null? values)
        (smt-app "DPNil" '())
        (let ((pair (car values)))
          (smt-app "DPCons"
                   (list (car pair) (cdr pair)
                         (smt-data-pair-list-expression (cdr values)))))))

  (define (pair-data-type? type)
    (equal? type '(pair data data)))

  (define (uplc-data-list? type)
    (and (list? type) (= (length type) 2) (eq? (car type) 'list)
         (eq? (cadr type) 'data)))

  ;; Convert source constants to exact compiler constructors.  Preserve the
  ;; runtime-specialized Data list and Data pair representations encoded by
  ;; their UPLC BuiltinType.  In particular, a source
  ;; `(list (pair data data))` is ConstList [PairData ...], never
  ;; ConstPairDataList; that latter constructor is produced by builtins.
  (define (exact-constant-from-text-uplc constant)
    (let ((type (car constant)) (value (cdr constant)))
      (cond
       ((eq? type 'integer) (exact-const-integer value))
       ((eq? type 'bytestring) (exact-const-bytes value))
       ((eq? type 'string) (exact-const-string value))
       ((eq? type 'unit) exact-const-unit)
       ((eq? type 'bool) (exact-const-bool value))
       ((uplc-data-list? type)
        (exact-const-data-list value))
       ((and (list? type) (= (length type) 2)
             (eq? (car type) 'list))
        (exact-const-list
         (cadr type)
         (map (lambda (item)
                (exact-constant-from-text-uplc (cons (cadr type) item)))
              value)))
       ((and (list? type) (= (length type) 2)
             (eq? (car type) 'array))
        (exact-const-array
         (cadr type)
         (map (lambda (item)
                (exact-constant-from-text-uplc (cons (cadr type) item)))
              value)))
       ((pair-data-type? type)
        (exact-const-pair-data (car value) (cdr value)))
       ((and (list? type) (= (length type) 3)
             (eq? (car type) 'pair))
        (exact-const-pair
         (exact-constant-from-text-uplc (cons (cadr type) (car value)))
         (exact-constant-from-text-uplc (cons (caddr type) (cdr value)))))
       ((eq? type 'data) (exact-const-data value))
       ((eq? type 'g1) exact-const-g1)
       ((eq? type 'g2) exact-const-g2)
       ((eq? type 'ml) exact-const-ml)
       (else
        (assertion-violation 'exact-constant-from-text-uplc
                             "unsupported UPLC constant" constant)))))

  ;; Flat decoding returns the same `(BuiltinType . value)` information as the
  ;; text frontend.  Use that type information here as well: serializing and
  ;; decoding a UPLC term must not change whether ListData, ConstrData, or
  ;; MapData accepts one of its constants.  The older port mirrored a decoder
  ;; implementation detail that turned `(list data)` into generic ConstList;
  ;; this made valid Flat programs fail while the concrete CEK accepted them.
  (define (exact-constant-from-flat-uplc constant)
    (exact-constant-from-text-uplc constant))

  ;; Backwards-compatible internal name.  The unqualified source adapter has
  ;; always denoted Moist's text parser/DSL semantics.
  (define exact-constant-from-uplc exact-constant-from-text-uplc)

  (define (symbolic-value-from-exact-constant constant)
    (case (exact-const-tag constant)
      ((integer)
       (sym-value-constant
        (sym-constant-integer (smt-int (vector-ref constant 1)))))
      ((bytestring)
       (sym-value-constant
        (sym-constant-bytes (smt-bytes (vector-ref constant 1)))))
      ((string)
       (sym-value-constant
        (sym-constant-string (smt-string (vector-ref constant 1)))))
      ((unit) (sym-value-constant sym-constant-unit))
      ((bool)
       (sym-value-constant
        (sym-constant-bool (smt-bool (vector-ref constant 1)))))
      ((const-list)
       (let ((values (vector-ref constant 1)))
         (sym-value-constant
          (sym-constant-list (smt-const-list-lit values)
                             (length-exact (length values))
                             (vector-ref constant 2)))))
      ((data-list)
       (sym-value-constant
        (sym-constant-data-list
         (smt-data-list-lit (vector-ref constant 1)))))
      ((pair-data-list)
       (sym-value-constant
        (sym-constant-pair-data-list
         (smt-data-pair-list-lit (vector-ref constant 1)))))
      ((pair)
       (sym-value-pair
        (symbolic-value-from-exact-constant (vector-ref constant 1))
        (symbolic-value-from-exact-constant (vector-ref constant 2))))
      ((pair-data)
       (sym-value-constant
        (sym-constant-pair-data
         (smt-data-lit (vector-ref constant 1))
         (smt-data-lit (vector-ref constant 2)))))
      ((data)
       (sym-value-constant
        (sym-constant-data (smt-data-lit (vector-ref constant 1)))))
      ((array)
       (sym-value-constant
        (sym-constant-array
         (smt-const-list-lit (vector-ref constant 1))
         (vector-ref constant 2))))
      ((g1)
       (sym-value-constant (sym-constant-g1 (smt-sym "g1_default"))))
      ((g2)
       (sym-value-constant (sym-constant-g2 (smt-sym "g2_default"))))
      ((ml)
       (sym-value-constant (sym-constant-ml (smt-sym "ml_default"))))))

  (define (symbolic-constant-from-uplc constant)
    (symbolic-value-from-exact-constant
     (exact-constant-from-uplc constant)))

  (define (encode-symbolic-constant constant)
    (case (sym-constant-tag constant)
      ((integer) (smt-app "VInt" (list (vector-ref constant 1))))
      ((bytes) (smt-app "VBytes" (list (vector-ref constant 1))))
      ((string) (smt-app "VString" (list (vector-ref constant 1))))
      ((bool) (smt-app "VBool" (list (vector-ref constant 1))))
      ((unit) (smt-app "VUnit" '()))
      ((data) (smt-app "VData" (list (vector-ref constant 1))))
      ((value)
       (smt-app
        "VConstr"
        (list
         (smt-int -2)
         (smt-app
          "VCons"
          (list (smt-app "VData" (list (vector-ref constant 1)))
                (smt-app "VNil" '()))))))
      ((constant-list) (smt-app "VList" (list (vector-ref constant 1))))
      ((data-list) (smt-app "VDataList" (list (vector-ref constant 1))))
      ((pair-data-list)
       (smt-app "VPairDataList" (list (vector-ref constant 1))))
      ((pair-data)
       (smt-app "VPairData"
                (list (vector-ref constant 1) (vector-ref constant 2))))
      ((array) (smt-app "VArray" (list (vector-ref constant 1))))
      ((g1) (smt-app "VG1" (list (vector-ref constant 1))))
      ((g2) (smt-app "VG2" (list (vector-ref constant 1))))
      ((ml) (smt-app "VMlResult" (list (vector-ref constant 1))))
      (else #f)))

  (define (encode-list values)
    (if (null? values)
        '()
        (let ((head (encode-symbolic-value (car values))))
          (and head
               (let ((tail (encode-list (cdr values))))
                 (and tail (cons head tail)))))))

  (define (encode-symbolic-value value)
    (case (sym-value-tag value)
      ((constant) (encode-symbolic-constant (vector-ref value 1)))
      ((dynamic runtime) (vector-ref value 1))
      ((pair)
       (let ((first (encode-symbolic-value (vector-ref value 1)))
             (second (encode-symbolic-value (vector-ref value 2))))
         (and first second (smt-app "VPair" (list first second)))))
      ((constructor)
       (let ((fields (encode-list (vector-ref value 2))))
         (and fields
              (smt-app "VConstr"
                       (list (vector-ref value 1)
                             (smt-value-list-expression fields))))))
      (else #f)))

  ;; Reify literal symbolic syntax without losing any Const constructor.
  ;; Generic compound constants retain their constructor recursively.
  (define (symbolic-value-exact-literal value)
    (case (sym-value-tag value)
      ((constant)
       (let ((constant (vector-ref value 1)))
         (case (sym-constant-tag constant)
           ((integer)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'int)
                 (exact-const-integer
                  (vector-ref (vector-ref constant 1) 1))))
           ((bytes)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'bytes)
                 (exact-const-bytes
                  (vector-ref (vector-ref constant 1) 1))))
           ((string)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'string)
                 (exact-const-string
                  (vector-ref (vector-ref constant 1) 1))))
           ((bool)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'bool)
                 (exact-const-bool
                  (vector-ref (vector-ref constant 1) 1))))
           ((unit) exact-const-unit)
           ((data)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'data-lit)
                 (exact-const-data
                  (vector-ref (vector-ref constant 1) 1))))
           ((constant-list)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'const-list-lit)
                 (exact-const-list
                  (vector-ref constant 3)
                  (vector-ref (vector-ref constant 1) 1))))
           ((data-list)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'data-list-lit)
                 (exact-const-data-list
                  (vector-ref (vector-ref constant 1) 1))))
           ((pair-data-list)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'data-pair-list-lit)
                 (exact-const-pair-data-list
                  (vector-ref (vector-ref constant 1) 1))))
           ((pair-data)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'data-lit)
                 (eq? (smt-expr-tag (vector-ref constant 2)) 'data-lit)
                 (exact-const-pair-data
                  (vector-ref (vector-ref constant 1) 1)
                  (vector-ref (vector-ref constant 2) 1))))
           ((array)
            (and (eq? (smt-expr-tag (vector-ref constant 1)) 'const-list-lit)
                 (exact-const-array
                  (vector-ref constant 2)
                  (vector-ref (vector-ref constant 1) 1))))
           ;; Moist's symValLiteral? deliberately does not reify standalone
           ;; BLS constants.  They can still occur as recursively tagged
           ;; children of a literal ConstList/ConstArray and render exactly.
           (else #f))))
      ((pair)
       (let ((first (symbolic-value-exact-literal (vector-ref value 1)))
             (second (symbolic-value-exact-literal (vector-ref value 2))))
         (and first second
              (exact-const-pair first second))))
      (else #f)))

  ;; The legacy Plutuss builtin bridge understands homogeneous `(type .
  ;; value)` constants.  It is lossless only for leaves and Data.  Refuse all
  ;; compound constructors here; evaluation.ss handles those through the
  ;; exact bridge above, so no recursive constructor can be collapsed.
  (define (symbolic-value-literal value)
    (let ((constant (symbolic-value-exact-literal value)))
      (and constant
           (case (exact-const-tag constant)
             ((integer) (cons 'integer (vector-ref constant 1)))
             ((bytestring) (cons 'bytestring (vector-ref constant 1)))
             ((string) (cons 'string (vector-ref constant 1)))
             ((unit) (cons 'unit '()))
             ((bool) (cons 'bool (vector-ref constant 1)))
             ((data) (cons 'data (vector-ref constant 1)))
             (else #f)))))

  ;;; ---- Guarded typed projections ---------------------------------------

  (define (projection guard value) (immutable-vector 'projection guard value))
  (define (projection-guard projected) (vector-ref projected 1))
  (define (projection-value projected) (vector-ref projected 2))
  (define (projection-pure value) (projection smt-true value))
  (define (projection-fail dummy) (projection smt-false dummy))
  (define (projection-map procedure projected)
    (projection (projection-guard projected)
                (procedure (projection-value projected))))
  (define (projection-map2 procedure first second)
    (projection (smt-and (projection-guard first) (projection-guard second))
                (procedure (projection-value first) (projection-value second))))
  (define (projection-map3 procedure first second third)
    (projection
     (smt-all (list (projection-guard first) (projection-guard second)
                    (projection-guard third)))
     (procedure (projection-value first) (projection-value second)
                (projection-value third))))

  (define (value-projection constructor selector dummy value)
    (if (memq (sym-value-tag value) '(dynamic runtime))
        (let ((expression (vector-ref value 1)))
          (projection (smt-is-ctor constructor expression)
                      (smt-app selector (list expression))))
        (projection-fail dummy)))

  (define (project-constant-tag value tag direct dummy constructor selector)
    (if (and (eq? (sym-value-tag value) 'constant)
             (eq? (sym-constant-tag (vector-ref value 1)) tag))
        (projection-pure (direct (vector-ref value 1)))
        (value-projection constructor selector dummy value)))

  (define (project-integer value)
    (project-constant-tag value 'integer (lambda (c) (vector-ref c 1))
                          (smt-int 0) "VInt" "unVInt"))
  (define (project-bytes value)
    (project-constant-tag value 'bytes (lambda (c) (vector-ref c 1))
                          (smt-seq-empty "Bytes") "VBytes" "unVBytes"))
  (define (project-string value)
    (project-constant-tag value 'string (lambda (c) (vector-ref c 1))
                          (smt-string "") "VString" "unVString"))
  (define (project-bool value)
    (project-constant-tag value 'bool (lambda (c) (vector-ref c 1))
                          smt-false "VBool" "unVBool"))
  (define (project-data value)
    (project-constant-tag value 'data (lambda (c) (vector-ref c 1))
                          (smt-app "DI" (list (smt-int 0)))
                          "VData" "unVData"))

  (define (project-value value)
    (cond
     ((and (eq? (sym-value-tag value) 'constant)
           (eq? (sym-constant-tag (vector-ref value 1)) 'value))
      (projection-pure (vector-ref (vector-ref value 1) 1)))
     ((memq (sym-value-tag value) '(dynamic runtime))
      (let* ((expression (vector-ref value 1))
             (fields (smt-app "vConstrFields" (list expression)))
             (head (smt-app "vhead" (list fields))))
        (projection
         (smt-all
          (list
           (smt-is-ctor "VConstr" expression)
           (smt-eq (smt-app "vConstrTag" (list expression)) (smt-int -2))
           (smt-is-ctor "VCons" fields)
           (smt-is-ctor "VData" head)
           (smt-is-ctor "VNil" (smt-app "vtail" (list fields)))))
         (smt-app "unVData" (list head)))))
     (else
      (projection-fail
       (smt-app "DMap" (list (smt-app "DPNil" '())))))))

  (define (project-data-list value)
    (cond
     ((and (eq? (sym-value-tag value) 'constant)
           (eq? (sym-constant-tag (vector-ref value 1)) 'data-list))
      (projection-pure (vector-ref (vector-ref value 1) 1)))
     ((and (eq? (sym-value-tag value) 'constant)
           (eq? (sym-constant-tag (vector-ref value 1)) 'constant-list))
      (projection-fail (smt-app "DNil" '())))
     (else (value-projection "VDataList" "unVDataList"
                             (smt-app "DNil" '()) value))))

  (define (project-pair-data-list value)
    (project-constant-tag value 'pair-data-list
                          (lambda (c) (vector-ref c 1))
                          (smt-app "DPNil" '())
                          "VPairDataList" "unVPairDataList"))

  (define (project-constant-list value)
    (project-constant-tag value 'constant-list
                          (lambda (c) (vector-ref c 1))
                          (smt-app "VNil" '()) "VList" "unVList"))

  (define (project-array value)
    (project-constant-tag value 'array (lambda (c) (vector-ref c 1))
                          (smt-app "VNil" '()) "VArray" "unVArray"))

  (define (project-pair-data value)
    (cond
     ((and (eq? (sym-value-tag value) 'constant)
           (eq? (sym-constant-tag (vector-ref value 1)) 'pair-data))
      (projection-pure
       (cons (vector-ref (vector-ref value 1) 1)
             (vector-ref (vector-ref value 1) 2))))
     ((memq (sym-value-tag value) '(dynamic runtime))
      (let ((expression (vector-ref value 1)))
        (projection
         (smt-is-ctor "VPairData" expression)
         (cons (smt-app "pdfst" (list expression))
               (smt-app "pdsnd" (list expression))))))
     (else
      (projection-fail
       (cons (smt-app "DI" (list (smt-int 0)))
             (smt-app "DI" (list (smt-int 0))))))))

  (define (project-pair value)
    (cond
     ((eq? (sym-value-tag value) 'pair)
      (projection-pure (cons (vector-ref value 1) (vector-ref value 2))))
     ((memq (sym-value-tag value) '(dynamic runtime))
      (let* ((expression (vector-ref value 1))
             (type (symbolic-value-builtin-type value))
             (first-type
              (and (pair? type) (eq? (car type) 'pair) (cadr type)))
             (second-type
              (and (pair? type) (eq? (car type) 'pair) (caddr type))))
        (projection
         (smt-is-ctor "VPair" expression)
         (cons
          (sym-value-dynamic
           (smt-app "vfst" (list expression)) first-type)
          (sym-value-dynamic
           (smt-app "vsnd" (list expression)) second-type)))))
     (else
      (projection-fail
       (cons (sym-value-dynamic (smt-app "VUnit" '()))
             (sym-value-dynamic (smt-app "VUnit" '())))))))

  (define (project-constant-value value)
    (case (sym-value-tag value)
      ((constant)
       (let ((encoded (encode-symbolic-value value)))
         (if encoded (projection-pure encoded)
             (projection-fail (smt-app "VUnit" '())))))
      ((dynamic runtime)
       (let ((expression (vector-ref value 1)))
         (projection (smt-app "const_val_valid" (list expression)) expression)))
      ((pair)
       (let ((first (project-constant-value (vector-ref value 1)))
             (second (project-constant-value (vector-ref value 2))))
         (projection
          (smt-and (projection-guard first) (projection-guard second))
          (smt-app "VPair"
                   (list (projection-value first) (projection-value second))))))
      (else (projection-fail (smt-app "VUnit" '())))))

  (define (unit-value-guard value)
    (cond
     ((and (eq? (sym-value-tag value) 'constant)
           (eq? (sym-constant-tag (vector-ref value 1)) 'unit)) smt-true)
     ((memq (sym-value-tag value) '(dynamic runtime))
      (smt-is-ctor "VUnit" (vector-ref value 1)))
     (else smt-false)))

  (define (checked-projection projected make-value)
    (list (outcome-ok (projection-guard projected)
                      (make-value (projection-value projected)))
          (outcome-error (smt-not (projection-guard projected)))))

  (define (checked-bool projected)
    (checked-projection
     projected
     (lambda (expression)
       (sym-value-constant (sym-constant-bool expression)))))

  (define (checked-constant projected make-constant)
    (checked-projection
     projected
     (lambda (expression)
       (sym-value-constant (make-constant expression)))))

  (define (checked-continuation projected continuation)
    (append
     (map (lambda (outcome)
            (guard-outcome (projection-guard projected) outcome))
          (continuation (projection-value projected)))
     (list (outcome-error (smt-not (projection-guard projected))))))

  ;;; ---- Constant-list value operations ---------------------------------

  (define (known-symbolic-constant-list-length value)
    (and (eq? (sym-value-tag value) 'constant)
         (let ((constant (vector-ref value 1)))
           (and (eq? (sym-constant-tag constant) 'constant-list)
                (known-constant-list-length
                 (vector-ref constant 2) (vector-ref constant 1))))))

  (define (constant-list-cons-value head value)
    (if (and (eq? (sym-value-tag value) 'constant)
             (eq? (sym-constant-tag (vector-ref value 1)) 'constant-list))
        (let ((constant (vector-ref value 1)))
          (sym-value-constant
           (sym-constant-list
            (smt-app "VCons" (list head (vector-ref constant 1)))
            (hint-cons (vector-ref constant 2))
            (vector-ref constant 3))))
        (let ((tail (project-constant-list value)))
          (sym-value-constant
           (sym-constant-list
            (smt-app "VCons" (list head (projection-value tail)))
            length-unknown
            (let ((type (symbolic-value-builtin-type value)))
              (and (pair? type) (eq? (car type) 'list) (cadr type))))))))

  (define (constant-list-tail-value value)
    (if (and (eq? (sym-value-tag value) 'constant)
             (eq? (sym-constant-tag (vector-ref value 1)) 'constant-list))
        (let ((constant (vector-ref value 1)))
          (sym-value-constant
           (sym-constant-list
            (smt-app "vtail" (list (vector-ref constant 1)))
            (hint-tail (vector-ref constant 2))
            (vector-ref constant 3))))
        (let ((list-projection (project-constant-list value)))
          (sym-value-constant
           (sym-constant-list
            (smt-app "vtail" (list (projection-value list-projection)))
            length-unknown
            (let ((type (symbolic-value-builtin-type value)))
              (and (pair? type) (eq? (car type) 'list) (cadr type))))))))

  (define (constant-list-branches length-hint nil-outcome cons-outcome)
    (cond ((and length-hint (= length-hint 0)) (list nil-outcome))
          (length-hint (list cons-outcome))
          (else (list nil-outcome cons-outcome)))))
