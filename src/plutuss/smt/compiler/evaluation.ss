;;; Fueled symbolic UPLC evaluation and builtin lowering.
;;;
;;; The recursive structure and guarded outcomes follow
;;; Moist.SMT.UPLC.Evaluation.  Saturated literal builtins are delegated to
;;; the exact recursive Const bridge before any symbolic formula is considered.
;;; The older Plutuss runtime is used privately only for constructor-unambiguous
;;; leaf operations (plus a canonicalized WriteBits implementation detail).
(library (plutuss smt compiler evaluation)
  (export
   compiler-builtin-name compiler-expected-arguments
   symbolic-evaluate symbolic-evaluate-list symbolic-apply symbolic-force
   symbolic-apply-list symbolic-apply-value-list symbolic-case
   symbolic-evaluate-builtin symbolic-evaluate-saturated-builtin
   current-value-builtin-unroll-limit
   current-value-token-unroll-limit)
  (import (chezscheme)
          (plutuss builtins)
          (plutuss value)
          (plutuss state)
          (plutuss smt syntax)
          (plutuss smt compiler value)
          (plutuss smt compiler compaction))

  ;;; ---- Builtin metadata and exact ground adapter -----------------------

  (define (compiler-builtin-name builtin)
    (cond ((bdesc? builtin) (bdesc-name builtin))
          ((symbol? builtin) (symbol->string builtin))
          ((string? builtin) builtin)
          (else
           (assertion-violation 'compiler-builtin-name
                                "invalid builtin descriptor" builtin))))

  (define (resolve-builtin builtin)
    (if (bdesc? builtin)
        builtin
        (or (builtin-lookup (compiler-builtin-name builtin))
            (assertion-violation 'resolve-builtin
                                 "unknown UPLC builtin" builtin))))

  (define (replicate count value)
    (if (= count 0) '() (cons value (replicate (- count 1) value))))

  (define (compiler-expected-arguments builtin)
    (let ((descriptor (resolve-builtin builtin)))
      (append (replicate (bdesc-forces descriptor) 'type)
              (replicate (bdesc-arity descriptor) 'value))))

  (define (legacy-ground-result-tag result) (vector-ref result 0))
  (define (legacy-ground-result-value result)
    (and (eq? (legacy-ground-result-tag result) 'value)
         (vector-ref result 1)))

  ;; Plutuss's executable builtin layer predates the current Moist CEK in a
  ;; handful of representational/large-integer corners.  The compiler's
  ;; reference contract is the current Moist compiler, so normalize those
  ;; ground cases before delegating everything else to Plutuss's runtime.
  ;; ARGUMENTS are in CEK stack order (newest first), exactly as expected by
  ;; Moist.CEK.evalBuiltinConst.
  (define (zero-bytevector length) (make-bytevector length 0))

  (define (lean-shift-bytes bytes amount)
    (let* ((length (bytevector-length bytes))
           (total-bits (* length 8))
           (result (zero-bytevector length)))
      (cond
       ((= length 0) result)
       ((>= (abs amount) total-bits) result)
       ((= amount 0)
        (bytevector-copy! bytes 0 result 0 length)
        result)
       ((> amount 0)
        (let ((byte-shift (quotient amount 8))
              (bit-shift (modulo amount 8)))
          (do ((index 0 (+ index 1))) ((= index length) result)
            (let ((source (+ index byte-shift)))
              (when (< source length)
                (let* ((current (bytevector-u8-ref bytes source))
                       (shifted (bitwise-and #xff
                                             (bitwise-arithmetic-shift-left
                                              current bit-shift)))
                       (carry
                        (if (or (= bit-shift 0) (>= (+ source 1) length))
                            0
                            (bitwise-arithmetic-shift-right
                             (bytevector-u8-ref bytes (+ source 1))
                             (- 8 bit-shift)))))
                  (bytevector-u8-set!
                   result index (bitwise-ior shifted carry))))))))
       (else
        (let* ((absolute (- amount))
               (byte-shift (quotient absolute 8))
               (bit-shift (modulo absolute 8)))
          (do ((index 0 (+ index 1))) ((= index length) result)
            (when (>= index byte-shift)
              (let* ((source (- index byte-shift))
                     (current (bytevector-u8-ref bytes source))
                     (shifted
                      (bitwise-arithmetic-shift-right current bit-shift))
                     (carry
                      (if (or (= bit-shift 0) (= source 0))
                          0
                          (bitwise-and
                           #xff
                           (bitwise-arithmetic-shift-left
                            (bytevector-u8-ref bytes (- source 1))
                            (- 8 bit-shift))))))
                (bytevector-u8-set!
                 result index (bitwise-ior shifted carry))))))))))

  (define (lean-rotate-bytes bytes amount)
    (let* ((length (bytevector-length bytes))
           (total-bits (* length 8)))
      (if (= length 0)
          (make-bytevector 0)
          (let ((normalized (modulo amount total-bits)))
            (if (= normalized 0)
                (let ((copy (make-bytevector length)))
                  (bytevector-copy! bytes 0 copy 0 length)
                  copy)
                (let ((left (lean-shift-bytes bytes normalized))
                      (right
                       (lean-shift-bytes bytes (- normalized total-bits)))
                      (result (make-bytevector length)))
                  (do ((index 0 (+ index 1))) ((= index length) result)
                    (bytevector-u8-set!
                     result index
                     (bitwise-ior (bytevector-u8-ref left index)
                                  (bytevector-u8-ref right index))))))))))

  (define (lean-ground-override name arguments)
    (cond
     ;; Moist's shifts and rotations are total over arbitrary mathematical
     ;; integers.  Do not inherit the obsolete Int64 rejection.
     ((and (member name '("shiftByteString" "rotateByteString"))
           (= (length arguments) 2))
      (let ((amount (car arguments)) (bytes (cadr arguments)))
        (and (eq? (car amount) 'integer)
             (eq? (car bytes) 'bytestring)
             (vector
              'value
              (cons 'bytestring
                    ((if (string=? name "shiftByteString")
                         lean-shift-bytes lean-rotate-bytes)
                     (cdr bytes) (cdr amount)))))))
     (else #f)))

  ;; Raw compatibility call.  It is deliberately private because homogeneous
  ;; `(type . value)` compounds cannot distinguish ConstList from
  ;; ConstDataList/ConstPairDataList (or Pair from PairData).
  (define (call-legacy-runtime-builtin builtin arguments)
    (or (lean-ground-override (compiler-builtin-name builtin) arguments)
        (guard (condition (else (vector 'error)))
          (parameterize ((current-run-state (new-run-state)))
            (let ((result
                   (call-builtin
                    (resolve-builtin builtin)
                    (map (lambda (constant) (vector 'vcon constant))
                         arguments))))
              (if (and (vector? result) (> (vector-length result) 1)
                       (eq? (vector-ref result 0) 'vcon))
                  (vector 'value (vector-ref result 1))
                  (vector 'deferred)))))))

  (define (legacy-leaf-constant? constant)
    (and (pair? constant)
         (memq (car constant)
               '(integer bytestring string unit bool data g1 g2 ml))
         #t))

  ;; This helper is the only general legacy fast path.  Fail closed before
  ;; calling the old runtime if any argument has an ambiguous compound shape.
  (define (evaluate-legacy-leaf-builtin builtin arguments)
    (if (for-all legacy-leaf-constant? arguments)
        (call-legacy-runtime-builtin builtin arguments)
        (vector 'error)))

  (define (all-symbolic-literals values)
    (let loop ((remaining values) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((literal (symbolic-value-literal (car remaining))))
            (and literal (loop (cdr remaining) (cons literal result)))))))

  (define (all-symbolic-exact-literals values)
    (let loop ((remaining values) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((literal (symbolic-value-exact-literal (car remaining))))
            (and literal (loop (cdr remaining) (cons literal result)))))))

  (define (exact-success constant)
    (successful-outcomes (symbolic-value-from-exact-constant constant)))

  (define (exact-tag? constant tag)
    (eq? (exact-const-tag constant) tag))

  (define (drop-exact values count)
    (if (< count 0)
        values
        (let loop ((remaining values) (left count))
          (if (or (= left 0) (null? remaining))
              remaining
              (loop (cdr remaining) (- left 1))))))

  (define (index-exact values index)
    (and (>= index 0)
         (let loop ((remaining values) (left index))
           (cond ((null? remaining) #f)
                 ((= left 0) (car remaining))
                 (else (loop (cdr remaining) (- left 1)))))))

  (define (all-exact-integers? constants)
    (for-all (lambda (constant) (exact-tag? constant 'integer)) constants))

  (define (evaluate-exact-write-bits builtin constants)
    (if (and (= (length constants) 3)
             (exact-tag? (car constants) 'bool)
             (exact-tag? (cadr constants) 'const-list)
             (exact-tag? (caddr constants) 'bytestring)
             (eq? (vector-ref (cadr constants) 2) 'integer)
             (all-exact-integers? (vector-ref (cadr constants) 1)))
        ;; The old runtime representation is safe after deriving the one
        ;; admissible element type from the retained BuiltinType.  This check
        ;; remains meaningful for an empty list, matching the production CEK.
        (let* ((indices (vector-ref (cadr constants) 1))
               (legacy
                (list
                 (cons 'bool (vector-ref (car constants) 1))
                 (cons '(list integer)
                       (map (lambda (item) (vector-ref item 1)) indices))
                 (cons 'bytestring (vector-ref (caddr constants) 1))))
               (result (call-legacy-runtime-builtin builtin legacy)))
          (case (legacy-ground-result-tag result)
            ((value)
             (successful-outcomes
              (symbolic-constant-from-uplc
               (legacy-ground-result-value result))))
            ((error) error-outcomes)
            (else #f)))
        error-outcomes))

  ;; Exact, literal evaluation for every supported builtin whose behavior or
  ;; result can observe a compound Const constructor.  ARGUMENTS are in CEK
  ;; stack order.  A recognized builtin returns error on any other exact
  ;; shape, so it can never fall through to the lossy legacy representation.
  (define (evaluate-exact-compound-builtin builtin constants)
    (let ((name (compiler-builtin-name builtin)))
      (cond
       ((string=? name "ifThenElse")
        (if (and (= (length constants) 3)
                 (exact-tag? (caddr constants) 'bool))
            (exact-success
             (if (vector-ref (caddr constants) 1)
                 (cadr constants) (car constants)))
            error-outcomes))
       ((string=? name "chooseUnit")
        (if (and (= (length constants) 2)
                 (exact-tag? (cadr constants) 'unit))
            (exact-success (car constants)) error-outcomes))
       ((string=? name "trace")
        (if (and (= (length constants) 2)
                 (exact-tag? (cadr constants) 'string))
            (exact-success (car constants)) error-outcomes))
       ((member name '("fstPair" "sndPair"))
        (if (= (length constants) 1)
            (let ((pair (car constants))
                  (first? (string=? name "fstPair")))
              (case (exact-const-tag pair)
                ((pair)
                 (exact-success
                  (vector-ref pair (if first? 1 2))))
                ((pair-data)
                 (exact-success
                  (exact-const-data
                   (vector-ref pair (if first? 1 2)))))
                (else error-outcomes)))
            error-outcomes))
       ((string=? name "chooseList")
        (if (= (length constants) 3)
            (let ((values (caddr constants)))
              (if (memq (exact-const-tag values)
                        '(const-list data-list pair-data-list))
                  (exact-success
                   (if (null? (vector-ref values 1))
                       (cadr constants) (car constants)))
                  error-outcomes))
            error-outcomes))
       ((string=? name "mkCons")
        (if (= (length constants) 2)
            (let ((tail (car constants)) (head (cadr constants)))
              (case (exact-const-tag tail)
                ((const-list)
                 (if (equal? (exact-const-type head) (vector-ref tail 2))
                     (exact-success
                      (exact-const-list
                       (vector-ref tail 2)
                       (cons head (vector-ref tail 1))))
                     error-outcomes))
                ((data-list)
                 (if (exact-tag? head 'data)
                     (exact-success
                      (exact-const-data-list
                       (cons (vector-ref head 1)
                             (vector-ref tail 1))))
                     error-outcomes))
                ((pair-data-list)
                 (if (exact-tag? head 'pair-data)
                     (exact-success
                      (exact-const-pair-data-list
                       (cons
                        (cons (vector-ref head 1) (vector-ref head 2))
                        (vector-ref tail 1))))
                     error-outcomes))
                (else error-outcomes)))
            error-outcomes))
       ((member name '("headList" "tailList" "nullList"))
        (if (= (length constants) 1)
            (let ((values (car constants)))
              (case (exact-const-tag values)
                ((const-list)
                 (let ((items (vector-ref values 1)))
                   (cond
                    ((string=? name "nullList")
                     (exact-success (exact-const-bool (null? items))))
                    ((null? items) error-outcomes)
                    ((string=? name "headList")
                     (exact-success (car items)))
                    (else
                     (exact-success
                      (exact-const-list
                       (vector-ref values 2) (cdr items)))))))
                ((data-list)
                 (let ((items (vector-ref values 1)))
                   (cond
                    ((string=? name "nullList")
                     (exact-success (exact-const-bool (null? items))))
                    ((null? items) error-outcomes)
                    ((string=? name "headList")
                     (exact-success (exact-const-data (car items))))
                    (else
                     (exact-success
                      (exact-const-data-list (cdr items)))))))
                ((pair-data-list)
                 (let ((items (vector-ref values 1)))
                   (cond
                    ((string=? name "nullList")
                     (exact-success (exact-const-bool (null? items))))
                    ((null? items) error-outcomes)
                    ((string=? name "headList")
                     (exact-success
                      (exact-const-pair-data
                       (caar items) (cdar items))))
                    (else
                     (exact-success
                      (exact-const-pair-data-list (cdr items)))))))
                (else error-outcomes)))
            error-outcomes))
       ((string=? name "chooseData")
        (if (and (= (length constants) 6)
                 (exact-tag? (list-ref constants 5) 'data))
            (let ((data (vector-ref (list-ref constants 5) 1)))
              (case (car data)
                ((Constr) (exact-success (list-ref constants 4)))
                ((Map) (exact-success (list-ref constants 3)))
                ((List) (exact-success (list-ref constants 2)))
                ((I) (exact-success (list-ref constants 1)))
                ((B) (exact-success (list-ref constants 0)))
                (else error-outcomes)))
            error-outcomes))
       ((string=? name "constrData")
        (if (and (= (length constants) 2)
                 (exact-tag? (car constants) 'data-list)
                 (exact-tag? (cadr constants) 'integer))
            (exact-success
             (exact-const-data
              (list 'Constr (vector-ref (cadr constants) 1)
                    (vector-ref (car constants) 1))))
            error-outcomes))
       ((string=? name "mapData")
        (if (= (length constants) 1)
            (let ((entries (car constants)))
              (case (exact-const-tag entries)
                ((pair-data-list)
                 (exact-success
                  (exact-const-data
                   (list 'Map (vector-ref entries 1)))))
                ((const-list)
                 (let ((items (vector-ref entries 1)))
                   (if (and
                        (equal? (vector-ref entries 2)
                                '(pair data data))
                        (for-all
                         (lambda (item)
                           (exact-tag? item 'pair-data))
                         items))
                       (exact-success
                        (exact-const-data
                         (list
                          'Map
                          (map
                           (lambda (item)
                             (cons (vector-ref item 1)
                                   (vector-ref item 2)))
                           items))))
                       error-outcomes)))
                (else error-outcomes)))
            error-outcomes))
       ((string=? name "listData")
        (if (and (= (length constants) 1)
                 (exact-tag? (car constants) 'data-list))
            (exact-success
             (exact-const-data
              (list 'List (vector-ref (car constants) 1))))
            error-outcomes))
       ((string=? name "unConstrData")
        (if (and (= (length constants) 1)
                 (exact-tag? (car constants) 'data)
                 (eq? (car (vector-ref (car constants) 1)) 'Constr))
            (let ((data (vector-ref (car constants) 1)))
              (exact-success
               (exact-const-pair
                (exact-const-integer (cadr data))
                (exact-const-data-list (caddr data)))))
            error-outcomes))
       ((string=? name "unMapData")
        (if (and (= (length constants) 1)
                 (exact-tag? (car constants) 'data)
                 (eq? (car (vector-ref (car constants) 1)) 'Map))
            (exact-success
             (exact-const-pair-data-list
              (cadr (vector-ref (car constants) 1))))
            error-outcomes))
       ((string=? name "unListData")
        (if (and (= (length constants) 1)
                 (exact-tag? (car constants) 'data)
                 (eq? (car (vector-ref (car constants) 1)) 'List))
            (exact-success
             (exact-const-data-list
              (cadr (vector-ref (car constants) 1))))
            error-outcomes))
       ((string=? name "mkPairData")
        (if (and (= (length constants) 2)
                 (exact-tag? (car constants) 'data)
                 (exact-tag? (cadr constants) 'data))
            (exact-success
             (exact-const-pair-data
              (vector-ref (cadr constants) 1)
              (vector-ref (car constants) 1)))
            error-outcomes))
       ((string=? name "mkNilData")
        (if (and (= (length constants) 1)
                 (exact-tag? (car constants) 'unit))
            (exact-success (exact-const-data-list '())) error-outcomes))
       ((string=? name "mkNilPairData")
        (if (and (= (length constants) 1)
                 (exact-tag? (car constants) 'unit))
            (exact-success (exact-const-pair-data-list '()))
            error-outcomes))
       ((string=? name "writeBits")
        (evaluate-exact-write-bits builtin constants))
       ((string=? name "dropList")
        (if (and (= (length constants) 2)
                 (exact-tag? (cadr constants) 'integer))
            (let ((values (car constants))
                  (count (vector-ref (cadr constants) 1)))
              (case (exact-const-tag values)
                ((const-list)
                 (exact-success
                  (exact-const-list
                   (vector-ref values 2)
                   (drop-exact (vector-ref values 1) count))))
                ((data-list)
                 (exact-success
                  (exact-const-data-list
                   (drop-exact (vector-ref values 1) count))))
                ((pair-data-list)
                 (exact-success
                  (exact-const-pair-data-list
                   (drop-exact (vector-ref values 1) count))))
                (else error-outcomes)))
            error-outcomes))
       ((string=? name "indexArray")
        (if (and (= (length constants) 2)
                 (exact-tag? (car constants) 'integer)
                 (exact-tag? (cadr constants) 'array))
            (let ((item
                   (index-exact (vector-ref (cadr constants) 1)
                                (vector-ref (car constants) 1))))
              (if item (exact-success item) error-outcomes))
            error-outcomes))
       ((string=? name "lengthOfArray")
        (if (and (= (length constants) 1)
                 (exact-tag? (car constants) 'array))
            (exact-success
             (exact-const-integer
              (length (vector-ref (car constants) 1))))
            error-outcomes))
       ((string=? name "listToArray")
        (if (and (= (length constants) 1)
                 (exact-tag? (car constants) 'const-list))
            (exact-success
             (exact-const-array
              (vector-ref (car constants) 2)
              (vector-ref (car constants) 1)))
            error-outcomes))
       (else #f))))

  (define (exact-leaf-value value expected-tag)
    (let ((constant (symbolic-value-exact-literal value)))
      (and constant (eq? (exact-const-tag constant) expected-tag)
           (vector-ref constant 1))))

  (define (exact-runtime-value value)
    (and (eq? (sym-value-tag value) 'constant)
         (let ((constant (vector-ref value 1)))
           (and (eq? (sym-constant-tag constant) 'value)
                (let ((expression (vector-ref constant 1)))
                  (and (eq? (smt-expr-tag expression) 'data-lit)
                       (guard (condition (else #f))
                         (data->value (vector-ref expression 1)))))))))

  (define (symbolic-runtime-value value)
    (sym-value-constant
     (sym-constant-value (smt-data-lit (value->data value)))))

  ;; Exact CIP-153 calls use the same executable implementation as CEK.  This
  ;; is both faster for concrete ScriptContexts and a differential oracle for
  ;; the recursive SMT prelude used once any quantity/key becomes symbolic.
  (define (evaluate-exact-value-builtin builtin arguments)
    (let ((name (compiler-builtin-name builtin)))
      (cond
       ((and (string=? name "unValueData") (= (length arguments) 1))
        (let ((data (exact-leaf-value (car arguments) 'data)))
          (and data
               (guard (condition (else error-outcomes))
                 (successful-outcomes
                  (symbolic-runtime-value (data->value data)))))))
       ((and (string=? name "valueData") (= (length arguments) 1))
        (let ((value (exact-runtime-value (car arguments))))
          (and value
               (successful-outcomes
                (sym-value-constant
                 (sym-constant-data
                  (smt-data-lit (value->data value))))))))
       ((and (string=? name "lookupCoin") (= (length arguments) 3))
        (let ((value (exact-runtime-value (car arguments)))
              (token (exact-leaf-value (cadr arguments) 'bytestring))
              (currency (exact-leaf-value (caddr arguments) 'bytestring)))
          (and value token currency
               (successful-outcomes
                (sym-value-constant
                 (sym-constant-integer
                  (smt-int
                   (value-lookup-coin value currency token))))))))
       ((and (string=? name "unionValue") (= (length arguments) 2))
        (let ((right (exact-runtime-value (car arguments)))
              (left (exact-runtime-value (cadr arguments))))
          (and left right
               (guard (condition (else error-outcomes))
                 (successful-outcomes
                  (symbolic-runtime-value (value-union left right)))))))
       ((and (string=? name "valueContains") (= (length arguments) 2))
        (let ((right (exact-runtime-value (car arguments)))
              (left (exact-runtime-value (cadr arguments))))
          (and left right
               (guard (condition (else error-outcomes))
                 (successful-outcomes
                  (sym-value-constant
                   (sym-constant-bool
                    (smt-bool (value-contains? left right)))))))))
       ((and (string=? name "insertCoin") (= (length arguments) 4))
        (let ((value (exact-runtime-value (car arguments)))
              (quantity (exact-leaf-value (cadr arguments) 'integer))
              (token (exact-leaf-value (caddr arguments) 'bytestring))
              (currency (exact-leaf-value (cadddr arguments) 'bytestring)))
          (and value quantity token currency
               (guard (condition (else error-outcomes))
                 (value-check-qty-range quantity)
                 (if (or (> (bytevector-length currency) 32)
                         (> (bytevector-length token) 32))
                     (if (= quantity 0)
                         (successful-outcomes (symbolic-runtime-value value))
                         error-outcomes)
                     (successful-outcomes
                      (symbolic-runtime-value
                       (value-insert-coin
                        currency token quantity value))))))))
       (else #f))))

  (define (evaluate-static-builtin builtin arguments)
    ;; CIP-153 Value has a distinct runtime constant representation which the
    ;; legacy leaf bridge cannot round-trip.  Its symbolic lowering below is
    ;; exact for literal arguments too, so keep these calls out of the bridge.
    (let ((exact-value (evaluate-exact-value-builtin builtin arguments)))
      (or
     exact-value
     (and
      (not (member (compiler-builtin-name builtin)
                   '("insertCoin" "lookupCoin" "unionValue"
                     "valueContains" "valueData" "unValueData")))
      (or
       (let ((constants (all-symbolic-exact-literals arguments)))
         (and constants
              (evaluate-exact-compound-builtin builtin constants)))
       (let ((literals (all-symbolic-literals arguments)))
         (and literals
              (let ((result (evaluate-legacy-leaf-builtin builtin literals)))
                (case (legacy-ground-result-tag result)
                  ((value)
                   (successful-outcomes
                    (symbolic-constant-from-uplc
                     (legacy-ground-result-value result))))
                  ((error) error-outcomes)
                  ((deferred) #f)
                  (else #f))))))))))

  ;;; ---- Small evaluator utilities ---------------------------------------

  (define (environment-ref environment index)
    (cond ((or (= index 0) (null? environment)) #f)
          ((= index 1) (car environment))
          (else (environment-ref (cdr environment) (- index 1)))))

  (define (list-ref/option values index)
    (cond ((null? values) #f)
          ((= index 0) (car values))
          (else (list-ref/option (cdr values) (- index 1)))))

  (define (enumerate-values values)
    (let loop ((index 0) (remaining values))
      (if (null? remaining) '()
          (cons (cons index (car remaining))
                (loop (+ index 1) (cdr remaining))))))

  (define (append-map procedure values)
    (if (null? values) '()
        (append (procedure (car values))
                (append-map procedure (cdr values)))))

  (define (filter-map procedure values)
    (let loop ((remaining values) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((mapped (procedure (car remaining))))
            (loop (cdr remaining)
                  (if mapped (cons mapped result) result))))))

  (define (branch-outcomes branches extra-errors)
    (append
     (append-map
      (lambda (branch)
        (map-outcome-path (car branch) (cdr branch)))
      branches)
     (map outcome-error extra-errors)))

  (define (nonnegative-guard expression) (smt-ge expression (smt-int 0)))
  (define (division-guard expression) (smt-ne expression (smt-int 0)))

  (define (field-from-value-list values element-type)
    (sym-value-dynamic (smt-app "vhead" (list values)) element-type))
  (define (tail-from-value-list values element-type)
    (sym-value-constant
     (sym-constant-list
      (smt-app "vtail" (list values)) length-unknown element-type)))
  (define (field-from-data-list values)
    (sym-value-constant
     (sym-constant-data (smt-app "dhead" (list values)))))
  (define (tail-from-data-list values)
    (sym-value-constant
     (sym-constant-data-list (smt-app "dtail" (list values)))))

  (define (valid-fuel? fuel)
    (and (integer? fuel) (exact? fuel) (>= fuel 0)))

  (define (semantic-fuel-step fuel continuation)
    (if (= fuel 0)
        timeout-outcomes
        (continuation (- fuel 1))))

  ;;; ---- Fueled symbolic evaluator ---------------------------------------

  (define (symbolic-evaluate fuel environment term)
    (unless (valid-fuel? fuel)
      (assertion-violation 'symbolic-evaluate
                           "fuel must be a nonnegative exact integer" fuel))
    (semantic-fuel-step
     fuel
     (lambda (next)
          (if (not (and (vector? term) (> (vector-length term) 0)))
              error-outcomes
              (case (vector-ref term 0)
                ((var)
                 (let ((value (and (= (vector-length term) 2)
                                   (integer? (vector-ref term 1))
                                   (environment-ref environment
                                                    (vector-ref term 1)))))
                   (if value (successful-outcomes value) error-outcomes)))
                ((con)
                 (if (= (vector-length term) 2)
                     (successful-outcomes
                      (let ((constant (vector-ref term 1)))
                        (if (exact-const? constant)
                            (symbolic-value-from-exact-constant constant)
                            ;; The checked boundary admits conventional
                            ;; constants after validating their recursively
                            ;; typed source representation.
                            (symbolic-constant-from-uplc constant))))
                     error-outcomes))
                ((builtin)
                 (if (= (vector-length term) 2)
                     (successful-outcomes
                      (sym-value-builtin
                       (vector-ref term 1) '()
                       (compiler-expected-arguments (vector-ref term 1))))
                     error-outcomes))
                ((lam)
                 (if (= (vector-length term) 3)
                     (successful-outcomes
                      (sym-value-lambda (vector-ref term 2) environment))
                     error-outcomes))
                ((delay)
                 (if (= (vector-length term) 2)
                     (successful-outcomes
                      (sym-value-delay (vector-ref term 1) environment))
                     error-outcomes))
                ((app)
                 (if (= (vector-length term) 3)
                     (compact-symbolic-outcomes
                      (bind-outcomes
                       (symbolic-evaluate next environment (vector-ref term 1))
                       (lambda (function)
                         (bind-outcomes
                          (symbolic-evaluate next environment
                                             (vector-ref term 2))
                          (lambda (argument)
                            (symbolic-apply next function argument))))))
                     error-outcomes))
                ((force)
                 (if (= (vector-length term) 2)
                     (compact-symbolic-outcomes
                      (bind-outcomes
                       (symbolic-evaluate next environment (vector-ref term 1))
                       (lambda (value) (symbolic-force next value))))
                     error-outcomes))
                ((constr)
                 (if (and (= (vector-length term) 3)
                          (integer? (vector-ref term 1))
                          (>= (vector-ref term 1) 0)
                          (list? (vector-ref term 2)))
                     (bind-outcomes
                      (symbolic-evaluate-list next environment
                                              (vector-ref term 2))
                      (lambda (values)
                        (if (and (eq? (sym-value-tag values) 'constructor)
                                 (equal? (vector-ref values 1) (smt-int -1)))
                            (successful-outcomes
                             (sym-value-constructor
                              (smt-int (vector-ref term 1))
                              (vector-ref values 2)))
                            error-outcomes)))
                     error-outcomes))
                ((case)
                 (if (and (= (vector-length term) 3)
                          (list? (vector-ref term 2)))
                     (compact-symbolic-outcomes
                      (bind-outcomes
                       (symbolic-evaluate next environment (vector-ref term 1))
                       (lambda (value)
                         (symbolic-case next environment value
                                        (vector-ref term 2)))))
                     error-outcomes))
                ((uerror) error-outcomes)
                (else error-outcomes))))))

  (define (symbolic-evaluate-list fuel environment terms)
    (if (null? terms)
        (successful-outcomes
         (sym-value-constructor (smt-int -1) '()))
        (bind-outcomes
         (symbolic-evaluate fuel environment (car terms))
         (lambda (value)
           (bind-outcomes
            (symbolic-evaluate-list fuel environment (cdr terms))
            (lambda (rest)
              (if (and (eq? (sym-value-tag rest) 'constructor)
                       (equal? (vector-ref rest 1) (smt-int -1)))
                  (successful-outcomes
                   (sym-value-constructor
                    (smt-int -1) (cons value (vector-ref rest 2))))
                  error-outcomes)))))))

  (define (symbolic-apply fuel function argument)
    (semantic-fuel-step
     fuel
     (lambda (next)
       (case (sym-value-tag function)
         ((lambda)
          (symbolic-evaluate next
                             (cons argument (vector-ref function 2))
                             (vector-ref function 1)))
         ((builtin)
          (let ((expected (vector-ref function 3)))
            (if (or (null? expected) (not (eq? (car expected) 'value)))
                error-outcomes
                (let ((arguments (cons argument (vector-ref function 2)))
                      (rest (cdr expected)))
                  (if (null? rest)
                      (symbolic-evaluate-saturated-builtin
                       (vector-ref function 1) arguments next)
                      (successful-outcomes
                       (sym-value-builtin
                        (vector-ref function 1) arguments rest)))))))
         (else error-outcomes)))))

  (define (symbolic-force fuel value)
    (semantic-fuel-step
     fuel
     (lambda (next)
       (case (sym-value-tag value)
         ((delay)
          (symbolic-evaluate next
                             (vector-ref value 2) (vector-ref value 1)))
         ((builtin)
          (let ((expected (vector-ref value 3)))
            (if (or (null? expected) (not (eq? (car expected) 'type)))
                error-outcomes
                (let ((rest (cdr expected)))
                  (if (null? rest)
                      (symbolic-evaluate-saturated-builtin
                       (vector-ref value 1) (vector-ref value 2) next)
                      (successful-outcomes
                       (sym-value-builtin
                        (vector-ref value 1) (vector-ref value 2) rest)))))))
         (else error-outcomes)))))

  (define (symbolic-apply-list fuel function arguments)
    (if (null? arguments)
        (successful-outcomes function)
        (bind-outcomes
         (symbolic-apply fuel function (car arguments))
         (lambda (next-function)
           (symbolic-apply-list fuel next-function (cdr arguments))))))

  ;; Keep CEK semantic fuel independent from the compiler's structural
  ;; ValList-unfolding budget.  ExactBigStep.applyList reuses semantic fuel for
  ;; every field application.  At the unfolding frontier we still compile the
  ;; next application, retaining a real error/semantic timeout; only a
  ;; successful continuation becomes conservatively unresolved.
  (define (symbolic-apply-value-list semantic-fuel unfold-fuel function values)
    (let ((nil-branch
           (cons (smt-is-ctor "VNil" values)
                 (successful-outcomes function))))
      (if (= unfold-fuel 0)
          (let ((cons-branch
                 (cons
                  (smt-not (smt-is-ctor "VNil" values))
                  (bind-outcomes
                   (symbolic-apply
                    semantic-fuel function
                    (sym-value-dynamic (smt-app "vhead" (list values))))
                   (lambda (ignored) timeout-outcomes)))))
            (branch-outcomes (list nil-branch cons-branch) '()))
          (let ((cons-branch
                 (cons
                  (smt-not (smt-is-ctor "VNil" values))
                  (bind-outcomes
                   (symbolic-apply
                    semantic-fuel function
                    (sym-value-dynamic (smt-app "vhead" (list values))))
                   (lambda (next-function)
                     (symbolic-apply-value-list
                      semantic-fuel (- unfold-fuel 1) next-function
                      (smt-app "vtail" (list values))))))))
            (branch-outcomes (list nil-branch cons-branch) '())))))

  ;; Applying a case alternative to an unknown constructor field list has a
  ;; small independent frontier. Ledger constructors used by the target
  ;; scripts are far below this limit; crossing it remains a timeout, never a
  ;; successful proof path.
  (define (constructor-field-unfold-fuel fuel)
    (min fuel 32))

  ;;; ---- Case evaluation -------------------------------------------------

  (define (covered-tag-expression enumerated tag)
    (smt-any
     (map (lambda (entry) (smt-eq tag (smt-int (car entry)))) enumerated)))

  ;; Bool cases have exactly the tags false=0 and true=1. Encoding a symbolic
  ;; Bool through `(ite condition 1 0)` and immediately comparing that integer
  ;; with 0 or 1 creates large, repeated arithmetic-shaped branch guards.
  ;; Retain the equivalent Boolean condition directly.
  (define (bool-case-condition expression index)
    (case index
      ((0) (smt-not expression))
      ((1) expression)
      (else smt-false)))

  (define (bool-case-covered alternatives expression)
    (case (length alternatives)
      ((0) smt-false)
      ((1) (smt-not expression))
      (else smt-true)))

  (define (case-constructor fuel environment tag fields alternatives)
    (if (eq? (smt-expr-tag tag) 'int)
        (let* ((index (vector-ref tag 1))
               (alternative (list-ref/option alternatives index)))
          (if (and (>= index 0) alternative)
              (bind-outcomes
               (symbolic-evaluate fuel environment alternative)
               (lambda (function)
                 (symbolic-apply-list fuel function fields)))
              error-outcomes))
        (let* ((enumerated (enumerate-values alternatives))
               (branches
                (map
                 (lambda (entry)
                   (cons
                    (smt-eq tag (smt-int (car entry)))
                    (bind-outcomes
                     (symbolic-evaluate fuel environment (cdr entry))
                     (lambda (alternative)
                       (symbolic-apply-list fuel alternative fields)))))
                 enumerated)))
          (branch-outcomes
           branches
           (list (smt-not (covered-tag-expression enumerated tag)))))))

  (define (case-bool fuel environment expression alternatives)
    (if (> (length alternatives) 2)
        error-outcomes
        (if (eq? (smt-expr-tag expression) 'bool)
            (let ((alternative
                   (list-ref/option
                    alternatives (if (vector-ref expression 1) 1 0))))
              (if alternative
                  (symbolic-evaluate fuel environment alternative)
                  error-outcomes))
            (let* ((enumerated (enumerate-values alternatives))
               (branches
                (map (lambda (entry)
                       (cons (bool-case-condition expression (car entry))
                             (symbolic-evaluate fuel environment (cdr entry))))
                     enumerated)))
              (branch-outcomes
               branches
               (list
                (smt-not
                 (bool-case-covered alternatives expression))))))))

  (define (case-unit fuel environment alternatives)
    (if (> (length alternatives) 1)
        error-outcomes
        (let ((alternative (list-ref/option alternatives 0)))
          (if alternative
              (symbolic-evaluate fuel environment alternative)
              error-outcomes))))

  (define (case-integer fuel environment expression alternatives)
    (if (eq? (smt-expr-tag expression) 'int)
        (let* ((index (vector-ref expression 1))
               (alternative (list-ref/option alternatives index)))
          (if (and (>= index 0) alternative)
              (symbolic-evaluate fuel environment alternative)
              error-outcomes))
        (let* ((enumerated (enumerate-values alternatives))
           (branches
            (map (lambda (entry)
                   (cons
                    (smt-and (nonnegative-guard expression)
                             (smt-eq expression (smt-int (car entry))))
                    (symbolic-evaluate fuel environment (cdr entry))))
                 enumerated))
           (covered
            (smt-and (nonnegative-guard expression)
                     (covered-tag-expression enumerated expression))))
          (branch-outcomes branches (list (smt-not covered))))))

  (define (case-list fuel environment expression alternatives data?
                     element-type)
    (if (> (length alternatives) 2)
        error-outcomes
        (let* ((nil-name (if data? "DNil" "VNil"))
               (nil-test (smt-is-ctor nil-name expression))
               (nil-alternative (list-ref/option alternatives 1))
               (cons-alternative (list-ref/option alternatives 0)))
          (define (evaluate-cons)
            (bind-outcomes
             (symbolic-evaluate fuel environment cons-alternative)
             (lambda (alternative)
               (symbolic-apply-list
                fuel alternative
                (if data?
                    (list (field-from-data-list expression)
                          (tail-from-data-list expression))
                    (list (field-from-value-list expression element-type)
                          (tail-from-value-list expression element-type)))))))
          (cond
           ((smt-true? nil-test)
            (if nil-alternative
                (symbolic-evaluate fuel environment nil-alternative)
                error-outcomes))
           ((smt-false? nil-test)
            (if cons-alternative
                (evaluate-cons)
                error-outcomes))
           (else
            (let* ((nil-branch
                    (if nil-alternative
                        (list
                         (cons
                          nil-test
                          (symbolic-evaluate
                           fuel environment nil-alternative)))
                        '()))
                   (cons-branch
                    (if cons-alternative
                        (list
                         (cons
                          (smt-not nil-test)
                          (evaluate-cons)))
                        '()))
                   (branches (append cons-branch nil-branch)))
              (branch-outcomes
               branches
               (list (smt-not (smt-any (map car branches)))))))))))

  (define (case-pair-data-list fuel environment expression alternatives)
    (if (> (length alternatives) 2)
        error-outcomes
        (let* ((nil-test (smt-is-ctor "DPNil" expression))
               (nil-alternative (list-ref/option alternatives 1))
               (cons-alternative (list-ref/option alternatives 0)))
          (define (evaluate-cons)
            (bind-outcomes
             (symbolic-evaluate fuel environment cons-alternative)
             (lambda (alternative)
               (symbolic-apply-list
                fuel alternative
                (list
                 (sym-value-constant
                  (sym-constant-pair-data
                   (smt-app "dpKey" (list expression))
                   (smt-app "dpValue" (list expression))))
                 (sym-value-constant
                  (sym-constant-pair-data-list
                   (smt-app "dpTail" (list expression)))))))))
          (cond
           ((smt-true? nil-test)
            (if nil-alternative
                (symbolic-evaluate fuel environment nil-alternative)
                error-outcomes))
           ((smt-false? nil-test)
            (if cons-alternative (evaluate-cons) error-outcomes))
           (else
            (let* ((nil-branch
                    (if nil-alternative
                        (list
                         (cons nil-test
                               (symbolic-evaluate
                                fuel environment nil-alternative)))
                        '()))
                   (cons-branch
                    (if cons-alternative
                        (list (cons (smt-not nil-test) (evaluate-cons)))
                        '()))
                   (branches (append cons-branch nil-branch)))
              (branch-outcomes
               branches
               (list (smt-not (smt-any (map car branches)))))))))))

  (define (case-pair fuel environment first second alternatives)
    (if (> (length alternatives) 1)
        error-outcomes
        (let ((alternative (list-ref/option alternatives 0)))
          (if alternative
              (bind-outcomes
               (symbolic-evaluate fuel environment alternative)
               (lambda (function)
                 (symbolic-apply-list fuel function (list first second))))
              error-outcomes))))

  ;; Expression construction records a conservative constructor set while
  ;; sharing is enabled.  Reading that metadata is constant-time even when the
  ;; symbolic value is a large DAG of joined recursive results.
  (define (possible-val-constructors value)
    (smt-known-val-constructors value))

  (define (dynamic-case-branches fuel environment value alternatives
                                 builtin-type)
    (let* ((possible-constructors (possible-val-constructors value))
           (possible?
            (lambda (constructor)
              (or (not possible-constructors)
                  (member constructor possible-constructors))))
           (enumerated (enumerate-values alternatives))
           (tag-covered
            (lambda (tag) (covered-tag-expression enumerated tag)))
           (bool-expression (smt-app "unVBool" (list value)))
           (bool-branches
            (if (or (not (possible? "VBool"))
                    (> (length alternatives) 2))
                '()
                (map (lambda (entry)
                       (cons
                        (smt-all
                         (list (smt-is-ctor "VBool" value)
                               (bool-case-condition
                                bool-expression (car entry))))
                        (symbolic-evaluate fuel environment (cdr entry))))
                     enumerated)))
           (bool-error
            (cond
             ((not (possible? "VBool")) smt-false)
             ((> (length alternatives) 2)
              (smt-is-ctor "VBool" value))
             (else
              (smt-and (smt-is-ctor "VBool" value)
                       (smt-not
                        (bool-case-covered
                         alternatives bool-expression))))))
           (unit-alternative (list-ref/option alternatives 0))
           (unit-branches
            (if (or (not (possible? "VUnit"))
                    (> (length alternatives) 1) (not unit-alternative))
                '()
                (list
                 (cons (smt-is-ctor "VUnit" value)
                       (symbolic-evaluate fuel environment unit-alternative)))))
           (unit-error
            (cond
             ((not (possible? "VUnit")) smt-false)
             ((> (length alternatives) 1)
              (smt-is-ctor "VUnit" value))
             (else
              (smt-and (smt-is-ctor "VUnit" value)
                       (smt-not (smt-any (map car unit-branches)))))))
           (integer-value (smt-app "unVInt" (list value)))
           (integer-branches
            (if (not (possible? "VInt"))
                '()
                (map
                 (lambda (entry)
                   (cons
                    (smt-all
                     (list (smt-is-ctor "VInt" value)
                           (nonnegative-guard integer-value)
                           (smt-eq integer-value (smt-int (car entry)))))
                    (symbolic-evaluate fuel environment (cdr entry))))
                 enumerated)))
           (integer-error
            (if (not (possible? "VInt"))
                smt-false
                (smt-and
                 (smt-is-ctor "VInt" value)
                 (smt-not
                  (smt-and (nonnegative-guard integer-value)
                           (tag-covered integer-value))))))
           (value-list (smt-app "unVList" (list value)))
           (value-list-element-type
            (and (pair? builtin-type) (eq? (car builtin-type) 'list)
                 (cadr builtin-type)))
           (list-parts
            (if (possible? "VList")
                (dynamic-list-case-parts
                 fuel environment value value-list alternatives #f
                 value-list-element-type)
                (cons '() smt-false)))
           (data-list (smt-app "unVDataList" (list value)))
           (data-list-parts
            (if (possible? "VDataList")
                (dynamic-list-case-parts
                 fuel environment value data-list alternatives #t 'data)
                (cons '() smt-false)))
           (pair-data-list
            (smt-app "unVPairDataList" (list value)))
           (pair-data-list-parts
            (if (possible? "VPairDataList")
                (dynamic-pair-data-list-case-parts
                 fuel environment value pair-data-list alternatives)
                (cons '() smt-false)))
           (pair-parts
            (if (possible? "VPair")
                (dynamic-pair-case-parts
                 fuel environment value alternatives #f builtin-type)
                (cons '() smt-false)))
           (pair-data-parts
            (if (possible? "VPairData")
                (dynamic-pair-case-parts
                 fuel environment value alternatives #t
                 '(pair data data))
                (cons '() smt-false)))
           (constructor-tag (smt-app "vConstrTag" (list value)))
           (constructor-branches
            (if (not (possible? "VConstr"))
                '()
                (map
                 (lambda (entry)
                   (cons
                    (smt-all
                     (list (smt-is-ctor "VConstr" value)
                           (smt-eq constructor-tag (smt-int (car entry)))))
                    (bind-outcomes
                     (symbolic-evaluate fuel environment (cdr entry))
                     (lambda (alternative)
                       (symbolic-apply-value-list
                        fuel (constructor-field-unfold-fuel fuel) alternative
                        (smt-app "vConstrFields" (list value)))))))
                 enumerated)))
           (constructor-error
            (if (not (possible? "VConstr"))
                smt-false
                (smt-and (smt-is-ctor "VConstr" value)
                         (smt-not (tag-covered constructor-tag)))))
           (unsupported-error
            (smt-any
             (map (lambda (name) (smt-is-ctor name value))
                  (filter
                   possible?
                   '("VBytes" "VString" "VData" "VArray"
                     "VG1" "VG2" "VMlResult")))))
           (branches
            (append bool-branches unit-branches integer-branches
                    (car list-parts) (car data-list-parts)
                    (car pair-data-list-parts)
                    (car pair-parts) (car pair-data-parts)
                    constructor-branches))
           (errors
            (list bool-error unit-error integer-error
                  (cdr list-parts) (cdr data-list-parts)
                  (cdr pair-data-list-parts)
                  (cdr pair-parts) (cdr pair-data-parts)
                  constructor-error unsupported-error)))
      (branch-outcomes branches errors)))

  ;; Return (branches . error-expression).
  (define (dynamic-list-case-parts fuel environment wrapped list-value
                                   alternatives data? element-type)
    (let ((wrapper-name (if data? "VDataList" "VList"))
          (nil-name (if data? "DNil" "VNil")))
      (if (> (length alternatives) 2)
          (cons '() (smt-is-ctor wrapper-name wrapped))
          (let* ((nil-alternative (list-ref/option alternatives 1))
                 (cons-alternative (list-ref/option alternatives 0))
                 (nil-branch
                  (if nil-alternative
                      (list
                       (cons
                        (smt-all
                         (list (smt-is-ctor wrapper-name wrapped)
                               (smt-is-ctor nil-name list-value)))
                        (symbolic-evaluate fuel environment nil-alternative)))
                      '()))
                 (cons-branch
                  (if cons-alternative
                      (list
                       (cons
                        (smt-all
                         (list (smt-is-ctor wrapper-name wrapped)
                               (smt-not (smt-is-ctor nil-name list-value))))
                        (bind-outcomes
                         (symbolic-evaluate fuel environment cons-alternative)
                         (lambda (alternative)
                           (symbolic-apply-list
                            fuel alternative
                            (if data?
                                (list (field-from-data-list list-value)
                                      (tail-from-data-list list-value))
                                (list
                                 (field-from-value-list
                                  list-value element-type)
                                 (tail-from-value-list
                                  list-value element-type))))))))
                      '()))
                 (branches (append cons-branch nil-branch)))
            (cons branches
                  (smt-and (smt-is-ctor wrapper-name wrapped)
                           (smt-not (smt-any (map car branches)))))))))

  ;; Return (branches . error-expression).  Pair-data lists use their own
  ;; first-order representation: each cons head is exposed to UPLC as a
  ;; PairData value and the tail remains a PairDataList.
  (define (dynamic-pair-data-list-case-parts
           fuel environment wrapped list-value alternatives)
    (if (> (length alternatives) 2)
        (cons '() (smt-is-ctor "VPairDataList" wrapped))
        (let* ((nil-alternative (list-ref/option alternatives 1))
               (cons-alternative (list-ref/option alternatives 0))
               (nil-branch
                (if nil-alternative
                    (list
                     (cons
                      (smt-all
                       (list (smt-is-ctor "VPairDataList" wrapped)
                             (smt-is-ctor "DPNil" list-value)))
                      (symbolic-evaluate fuel environment nil-alternative)))
                    '()))
               (cons-branch
                (if cons-alternative
                    (list
                     (cons
                      (smt-all
                       (list (smt-is-ctor "VPairDataList" wrapped)
                             (smt-not (smt-is-ctor "DPNil" list-value))))
                      (bind-outcomes
                       (symbolic-evaluate fuel environment cons-alternative)
                       (lambda (alternative)
                         (symbolic-apply-list
                          fuel alternative
                          (list
                           (sym-value-constant
                            (sym-constant-pair-data
                             (smt-app "dpKey" (list list-value))
                             (smt-app "dpValue" (list list-value))))
                           (sym-value-constant
                            (sym-constant-pair-data-list
                             (smt-app "dpTail" (list list-value))))))))))
                    '()))
               (branches (append cons-branch nil-branch)))
          (cons branches
                (smt-and
                 (smt-is-ctor "VPairDataList" wrapped)
                 (smt-not (smt-any (map car branches))))))))

  (define (dynamic-pair-case-parts fuel environment value alternatives data?
                                   builtin-type)
    (let ((constructor-name (if data? "VPairData" "VPair")))
      (if (> (length alternatives) 1)
          (cons '() (smt-is-ctor constructor-name value))
          (let ((alternative (list-ref/option alternatives 0)))
            (if (not alternative)
                (cons '()
                      (smt-and (smt-is-ctor constructor-name value)
                               (smt-not smt-false)))
                (let ((branches
                       (list
                        (cons
                         (smt-is-ctor constructor-name value)
                         (bind-outcomes
                          (symbolic-evaluate fuel environment alternative)
                          (lambda (function)
                            (symbolic-apply-list
                             fuel function
                             (if data?
                                 (list
                                  (sym-value-constant
                                   (sym-constant-data
                                    (smt-app "pdfst" (list value))))
                                  (sym-value-constant
                                   (sym-constant-data
                                    (smt-app "pdsnd" (list value)))))
                                 (list
                                  (sym-value-dynamic
                                   (smt-app "vfst" (list value))
                                   (and (pair? builtin-type)
                                        (eq? (car builtin-type) 'pair)
                                        (cadr builtin-type)))
                                  (sym-value-dynamic
                                   (smt-app "vsnd" (list value))
                                   (and (pair? builtin-type)
                                        (eq? (car builtin-type) 'pair)
                                        (caddr builtin-type))))))))))))
                  (cons branches
                        (smt-and (smt-is-ctor constructor-name value)
                                 (smt-not (smt-any (map car branches)))))))))))

  (define (symbolic-case fuel environment value alternatives)
    (case (sym-value-tag value)
      ((constructor)
       (case-constructor fuel environment
                         (vector-ref value 1) (vector-ref value 2)
                         alternatives))
      ((pair)
       (case-pair fuel environment (vector-ref value 1) (vector-ref value 2)
                  alternatives))
      ((dynamic)
       (dynamic-case-branches fuel environment (vector-ref value 1)
                              alternatives
                              (symbolic-value-builtin-type value)))
      ((constant)
       (let ((constant (vector-ref value 1)))
         (case (sym-constant-tag constant)
           ((bool) (case-bool fuel environment (vector-ref constant 1)
                              alternatives))
           ((unit) (case-unit fuel environment alternatives))
           ((integer) (case-integer fuel environment (vector-ref constant 1)
                                    alternatives))
           ((constant-list)
            (case-list fuel environment (vector-ref constant 1)
                       alternatives #f (vector-ref constant 3)))
           ((data-list)
            (case-list fuel environment (vector-ref constant 1)
                       alternatives #t 'data))
           ((pair-data-list)
            (case-pair-data-list
             fuel environment (vector-ref constant 1) alternatives))
           ((pair-data)
           (case-pair
             fuel environment
             (sym-value-constant
              (sym-constant-data (vector-ref constant 1)))
             (sym-value-constant
              (sym-constant-data (vector-ref constant 2)))
             alternatives))
           (else error-outcomes))))
      (else error-outcomes)))

  ;;; ---- Saturated builtin boundary --------------------------------------

  (define symbolic-evaluate-saturated-builtin
    (case-lambda
      ((builtin arguments)
       (symbolic-evaluate-saturated-builtin builtin arguments 32))
      ((builtin arguments fuel)
       (or (evaluate-static-builtin builtin arguments)
           (symbolic-evaluate-builtin builtin arguments fuel)))))

  ;; The full symbolic dispatcher follows below.  Keeping the boundary above
  ;; separate makes it testable that every supported ground call uses CEK.

  (define (binary-projection first-project second-project procedure
                             first second)
    (projection-map2 procedure (first-project first) (second-project second)))

  (define (symbolic-integer-arithmetic name arguments)
    (and (= (length arguments) 2)
         (let ((right (car arguments)) (left (cadr arguments)))
           (cond
            ((string=? name "addInteger")
             (checked-constant
              (projection-map2 smt-int-add
                               (project-integer left) (project-integer right))
              sym-constant-integer))
            ((string=? name "subtractInteger")
             (checked-constant
              (projection-map2 smt-int-sub
                               (project-integer left) (project-integer right))
              sym-constant-integer))
            ((string=? name "multiplyInteger")
             (checked-constant
              (projection-map2 smt-int-mul
                               (project-integer left) (project-integer right))
              sym-constant-integer))
            ((member name
                     '("divideInteger" "quotientInteger"
                       "remainderInteger" "modInteger"))
             (let ((projected
                    (projection-map2 cons
                                     (project-integer left)
                                     (project-integer right)))
                   (operator
                    (cond ((string=? name "divideInteger") "uplc_div")
                          ((string=? name "quotientInteger") "uplc_tdiv")
                          ((string=? name "remainderInteger") "uplc_tmod")
                          (else "uplc_mod"))))
               (checked-continuation
                projected
                (lambda (pair)
                  (let ((left-expression (car pair))
                        (right-expression (cdr pair)))
                    (list
                     (outcome-ok
                      (division-guard right-expression)
                      (sym-value-constant
                       (sym-constant-integer
                        (smt-app operator
                                 (list left-expression right-expression)))))
                     (outcome-error
                      (smt-not (division-guard right-expression)))))))))
            ((string=? name "equalsInteger")
             (checked-bool
              (projection-map2 smt-reflexive-eq
                               (project-integer left) (project-integer right))))
            ((string=? name "lessThanInteger")
             (checked-bool
              (projection-map2 smt-lt
                               (project-integer left) (project-integer right))))
            ((string=? name "lessThanEqualsInteger")
             (checked-bool
              (projection-map2 smt-le
                               (project-integer left) (project-integer right))))
            (else #f)))))

  (define (symbolic-basic-bytes name arguments)
    (cond
     ((and (string=? name "appendByteString") (= (length arguments) 2))
      (let ((right (car arguments)) (left (cadr arguments)))
        (checked-constant
         (projection-map2 smt-seq-append
                          (project-bytes left) (project-bytes right))
         sym-constant-bytes)))
     ((and (string=? name "consByteString") (= (length arguments) 2))
      (let* ((bytes (car arguments)) (integer (cadr arguments))
             (projected
              (projection-map2 cons (project-integer integer)
                               (project-bytes bytes))))
        (checked-continuation
         projected
         (lambda (pair)
           (let* ((integer-expression (car pair))
                  (bytes-expression (cdr pair))
                  (in-byte
                   (smt-and (smt-ge integer-expression (smt-int 0))
                            (smt-le integer-expression (smt-int 255)))))
             (list
              (outcome-ok
               in-byte
               (sym-value-constant
                (sym-constant-bytes
                 (smt-seq-append
                  (smt-seq-unit integer-expression) bytes-expression))))
              (outcome-error (smt-not in-byte))))))))
     ((and (string=? name "sliceByteString") (= (length arguments) 3))
      (let ((bytes (car arguments))
            (length-value (cadr arguments))
            (start (caddr arguments)))
        (checked-constant
         (projection-map3
          (lambda (start-expression length-expression bytes-expression)
            (smt-seq-extract
             bytes-expression
             (smt-ite (smt-lt start-expression (smt-int 0))
                      (smt-int 0) start-expression)
             (smt-ite (smt-lt length-expression (smt-int 0))
                      (smt-int 0) length-expression)))
          (project-integer start) (project-integer length-value)
          (project-bytes bytes))
         sym-constant-bytes)))
     ((and (string=? name "lengthOfByteString") (= (length arguments) 1))
      (checked-constant
       (projection-map smt-seq-length (project-bytes (car arguments)))
       sym-constant-integer))
     ((and (string=? name "indexByteString") (= (length arguments) 2))
      (let* ((index (car arguments)) (bytes (cadr arguments))
             (projected
              (projection-map2 cons (project-bytes bytes)
                               (project-integer index))))
        (checked-continuation
         projected
         (lambda (pair)
           (let* ((bytes-expression (car pair))
                  (index-expression (cdr pair))
                  (in-range
                   (smt-and (smt-ge index-expression (smt-int 0))
                            (smt-lt index-expression
                                    (smt-seq-length bytes-expression)))))
             (list
              (outcome-ok
               in-range
               (sym-value-constant
                (sym-constant-integer
                 (smt-seq-nth bytes-expression index-expression))))
              (outcome-error (smt-not in-range))))))))
     ((and (member name '("equalsByteString" "lessThanByteString"
                           "lessThanEqualsByteString"))
           (= (length arguments) 2))
      (let ((right (car arguments)) (left (cadr arguments)))
        (checked-bool
         (projection-map2
          (cond ((string=? name "equalsByteString") smt-reflexive-eq)
                ((string=? name "lessThanByteString")
                 (lambda (left right)
                   (smt-app "bytes_lt" (list left right))))
                (else
                 (lambda (left right)
                   (smt-app "bytes_le" (list left right)))))
          (project-bytes left) (project-bytes right)))))
     (else #f)))

  (define (symbolic-strings name arguments)
    (cond
     ((and (string=? name "appendString") (= (length arguments) 2))
      (let ((right (car arguments)) (left (cadr arguments)))
        (checked-constant
         (projection-map2 smt-seq-append
                          (project-string left) (project-string right))
         sym-constant-string)))
     ((and (string=? name "equalsString") (= (length arguments) 2))
      (let ((right (car arguments)) (left (cadr arguments)))
        (checked-bool
         (projection-map2 smt-reflexive-eq
                          (project-string left) (project-string right)))))
     ((and (string=? name "encodeUtf8") (= (length arguments) 1))
      (checked-constant
       (projection-map
        (lambda (expression) (smt-app "uplc_encodeUtf8" (list expression)))
        (project-string (car arguments)))
       sym-constant-bytes))
     ((and (string=? name "decodeUtf8") (= (length arguments) 1))
      (checked-continuation
       (project-bytes (car arguments))
       (lambda (bytes)
         (let ((valid (smt-app "valid_utf8" (list bytes))))
           (list
            (outcome-ok
             valid
             (sym-value-constant
              (sym-constant-string
               (smt-app "uplc_decodeUtf8" (list bytes)))))
            (outcome-error (smt-not valid)))))))
     (else #f)))

  (define (symbolic-control-and-pairs name arguments)
    (cond
     ((and (string=? name "ifThenElse") (= (length arguments) 3))
      (let* ((otherwise (car arguments))
             (then-value (cadr arguments))
             (condition (caddr arguments))
             (projected (project-bool condition))
             ;; Normalize before splitting control flow.  Besides ordinary
             ;; constant folding, this prevents the evaluator from entering a
             ;; branch whose accumulated symbolic condition is already false.
             (condition-expression
              (smt-simplify-bool (projection-value projected))))
        (list
         (outcome-ok
          (smt-and (projection-guard projected)
                   condition-expression)
          then-value)
         (outcome-ok
          (smt-and (projection-guard projected)
                   (smt-not condition-expression))
          otherwise)
         (outcome-error (smt-not (projection-guard projected))))))
     ((and (string=? name "chooseUnit") (= (length arguments) 2))
      (let ((result (car arguments)) (unit-value (cadr arguments)))
        (cond
         ((and (eq? (sym-value-tag unit-value) 'constant)
               (eq? (sym-constant-tag (vector-ref unit-value 1)) 'unit))
          (successful-outcomes result))
         ((eq? (sym-value-tag unit-value) 'dynamic)
          (let ((guard
                 (smt-is-ctor "VUnit" (vector-ref unit-value 1))))
            (list (outcome-ok guard result)
                  (outcome-error (smt-not guard)))))
         (else error-outcomes))))
     ((and (string=? name "trace") (= (length arguments) 2))
      (let ((result (car arguments)) (message (cadr arguments)))
        (checked-continuation (project-string message)
                              (lambda (_) (successful-outcomes result)))))
     ((and (member name '("fstPair" "sndPair"))
           (= (length arguments) 1))
      (let* ((value (car arguments))
             (pair (project-pair value))
             (data-pair (project-pair-data value))
             (first? (string=? name "fstPair")))
        (list
         (outcome-ok
          (projection-guard pair)
          (if first? (car (projection-value pair))
              (cdr (projection-value pair))))
         (outcome-ok
          (projection-guard data-pair)
          (sym-value-constant
           (sym-constant-data
            (if first? (car (projection-value data-pair))
                (cdr (projection-value data-pair))))))
         (outcome-error
          (smt-not
           (smt-or (projection-guard pair)
                   (projection-guard data-pair)))))))
     (else #f)))

  (define (symbolic-choose-list arguments)
    (let* ((cons-case (car arguments))
           (nil-case (cadr arguments))
           (values (caddr arguments))
           (data-list (project-data-list values))
           (pair-data-list (project-pair-data-list values))
           (constant-list (project-constant-list values))
           (nil-outcome
            (outcome-ok
             (smt-and (projection-guard constant-list)
                      (smt-is-ctor "VNil"
                                   (projection-value constant-list)))
             nil-case))
           (cons-outcome
            (outcome-ok
             (smt-and (projection-guard constant-list)
                      (smt-not
                       (smt-is-ctor "VNil"
                                    (projection-value constant-list))))
             cons-case)))
      (append
       (list
        (outcome-ok
         (smt-and (projection-guard data-list)
                  (smt-is-ctor "DNil" (projection-value data-list)))
         nil-case)
        (outcome-ok
         (smt-and (projection-guard data-list)
                  (smt-not
                   (smt-is-ctor "DNil" (projection-value data-list))))
         cons-case)
        (outcome-ok
         (smt-and (projection-guard pair-data-list)
                  (smt-is-ctor "DPNil" (projection-value pair-data-list)))
         nil-case)
        (outcome-ok
         (smt-and (projection-guard pair-data-list)
                  (smt-not
                   (smt-is-ctor "DPNil"
                                (projection-value pair-data-list))))
         cons-case))
       (constant-list-branches
        (known-symbolic-constant-list-length values)
        nil-outcome cons-outcome)
       (list
        (outcome-error
         (smt-not
          (smt-or (projection-guard data-list)
                  (smt-or (projection-guard pair-data-list)
                          (projection-guard constant-list)))))))))

  (define (symbolic-mk-cons arguments)
    (let* ((tail (car arguments))
           (head (cadr arguments))
           (data-list (project-data-list tail))
           (head-data (project-data head))
           (pair-data-list (project-pair-data-list tail))
           (head-pair-data (project-pair-data head))
           (constant-list (project-constant-list tail))
           (head-value (project-constant-value head))
           (tail-type (symbolic-value-builtin-type tail))
           (tail-element-type
            (and (pair? tail-type) (eq? (car tail-type) 'list)
                 (cadr tail-type)))
           (head-type (symbolic-value-builtin-type head))
           (data-ok
            (smt-and (projection-guard data-list)
                     (projection-guard head-data)))
           (pair-data-ok
            (smt-and (projection-guard pair-data-list)
                     (projection-guard head-pair-data)))
           (constant-shape-ok
            (smt-and (projection-guard constant-list)
                     (projection-guard head-value)))
           (constant-type-known? (and tail-element-type head-type #t))
           (constant-type-ok?
            (and constant-type-known?
                 (equal? tail-element-type head-type)))
           (constant-ok
            (if constant-type-ok? constant-shape-ok smt-false))
           (constant-type-error
            (if (and constant-type-known? (not constant-type-ok?))
                constant-shape-ok smt-false))
           (constant-type-timeout
            (if constant-type-known? smt-false constant-shape-ok))
           (recognized-shape
            (smt-or data-ok (smt-or pair-data-ok constant-shape-ok))))
      (list
       (outcome-ok
        data-ok
        (sym-value-constant
         (sym-constant-data-list
          (smt-app "DCons"
                   (list (projection-value head-data)
                         (projection-value data-list))))))
       (outcome-ok
        pair-data-ok
        (sym-value-constant
         (sym-constant-pair-data-list
          (smt-app "DPCons"
                   (list (car (projection-value head-pair-data))
                         (cdr (projection-value head-pair-data))
                         (projection-value pair-data-list))))))
       (outcome-ok
        constant-ok
        (constant-list-cons-value (projection-value head-value) tail))
       (outcome-error constant-type-error)
       (outcome-error (smt-not recognized-shape))
       (outcome-timeout constant-type-timeout))))

  (define (symbolic-list-accessor name arguments)
    (let* ((values (car arguments))
           (data-list (project-data-list values))
           (pair-data-list (project-pair-data-list values))
           (constant-list (project-constant-list values))
           (constant-list-type (symbolic-value-builtin-type values))
           (constant-element-type
            (and (pair? constant-list-type)
                 (eq? (car constant-list-type) 'list)
                 (cadr constant-list-type)))
           (data-nonempty
            (smt-and (projection-guard data-list)
                     (smt-not
                      (smt-is-ctor "DNil" (projection-value data-list)))))
           (pair-data-nonempty
            (smt-and (projection-guard pair-data-list)
                     (smt-not
                      (smt-is-ctor "DPNil"
                                   (projection-value pair-data-list)))))
           (constant-nonempty
            (smt-and (projection-guard constant-list)
                     (smt-not
                      (smt-is-ctor "VNil"
                                   (projection-value constant-list)))))
           (nonempty-error
            (outcome-error
             (smt-not
              (smt-or data-nonempty
                      (smt-or pair-data-nonempty constant-nonempty)))))
           (projectable-error
            (outcome-error
             (smt-not
              (smt-or (projection-guard data-list)
                      (smt-or (projection-guard pair-data-list)
                              (projection-guard constant-list)))))))
      (cond
       ((string=? name "headList")
        (list
         (outcome-ok
          data-nonempty
          (sym-value-constant
           (sym-constant-data
            (smt-app "dhead" (list (projection-value data-list))))))
         (outcome-ok
          pair-data-nonempty
          (sym-value-constant
           (sym-constant-pair-data
            (smt-app "dpKey" (list (projection-value pair-data-list)))
            (smt-app "dpValue" (list (projection-value pair-data-list))))))
         (outcome-ok
          constant-nonempty
          (sym-value-dynamic
           (smt-app "vhead" (list (projection-value constant-list)))
           constant-element-type))
         nonempty-error))
       ((string=? name "tailList")
        (list
         (outcome-ok
          data-nonempty
          (sym-value-constant
           (sym-constant-data-list
            (smt-app "dtail" (list (projection-value data-list))))))
         (outcome-ok
          pair-data-nonempty
          (sym-value-constant
           (sym-constant-pair-data-list
            (smt-app "dpTail" (list (projection-value pair-data-list))))))
         (outcome-ok constant-nonempty (constant-list-tail-value values))
         nonempty-error))
       (else
        (list
         (outcome-ok
          (projection-guard data-list)
          (sym-value-constant
           (sym-constant-bool
            (smt-is-ctor "DNil" (projection-value data-list)))))
         (outcome-ok
          (projection-guard pair-data-list)
          (sym-value-constant
           (sym-constant-bool
            (smt-is-ctor "DPNil" (projection-value pair-data-list)))))
         (outcome-ok
          (projection-guard constant-list)
          (sym-value-constant
           (sym-constant-bool
            (smt-is-ctor "VNil" (projection-value constant-list)))))
         projectable-error)))))

  (define (symbolic-lists name arguments)
    (cond
     ((and (string=? name "chooseList") (= (length arguments) 3))
      (symbolic-choose-list arguments))
     ((and (string=? name "mkCons") (= (length arguments) 2))
      (symbolic-mk-cons arguments))
     ((and (member name '("headList" "tailList" "nullList"))
           (= (length arguments) 1))
      (symbolic-list-accessor name arguments))
     (else #f)))

  (define (symbolic-data-builtins name arguments)
    (cond
     ((and (string=? name "chooseData") (= (length arguments) 6))
      (let* ((bytes-case (car arguments))
             (integer-case (cadr arguments))
             (list-case (caddr arguments))
             (map-case (cadddr arguments))
             (constructor-case (list-ref arguments 4))
             (data-value (list-ref arguments 5))
             (data (project-data data-value)))
        (list
         (outcome-ok
          (smt-and (projection-guard data)
                   (smt-is-ctor "DConstr" (projection-value data)))
          constructor-case)
         (outcome-ok
          (smt-and (projection-guard data)
                   (smt-is-ctor "DMap" (projection-value data)))
          map-case)
         (outcome-ok
          (smt-and (projection-guard data)
                   (smt-is-ctor "DList" (projection-value data)))
          list-case)
         (outcome-ok
          (smt-and (projection-guard data)
                   (smt-is-ctor "DI" (projection-value data)))
          integer-case)
         (outcome-ok
          (smt-and (projection-guard data)
                   (smt-is-ctor "DB" (projection-value data)))
          bytes-case)
         (outcome-error (smt-not (projection-guard data))))))
     ((and (string=? name "constrData") (= (length arguments) 2))
      (let ((fields (car arguments)) (tag (cadr arguments)))
        (checked-constant
         (projection-map2
          (lambda (tag fields) (smt-app "DConstr" (list tag fields)))
          (project-integer tag) (project-data-list fields))
         sym-constant-data)))
     ((and (string=? name "mapData") (= (length arguments) 1))
      (let* ((value (car arguments))
             (pairs (project-pair-data-list value))
             (generic (project-constant-list value))
             (generic-type (symbolic-value-builtin-type value))
             (generic-element-type
              (and (pair? generic-type) (eq? (car generic-type) 'list)
                   (cadr generic-type)))
             (generic-type-known? (and generic-element-type #t))
             (generic-type-ok?
              (and generic-type-known?
                   (equal? generic-element-type '(pair data data))))
             (generic-shape-valid
              (smt-and
               (projection-guard generic)
               (smt-app "vlist_pair_data"
                        (list (projection-value generic)))))
             (generic-valid
              (if generic-type-ok? generic-shape-valid smt-false))
             (generic-error
              (cond
               ((not generic-type-known?) smt-false)
               (generic-type-ok?
                (smt-and (projection-guard generic)
                         (smt-not generic-shape-valid)))
               (else (projection-guard generic))))
             (generic-timeout
              (if generic-type-known?
                  smt-false (projection-guard generic)))
             (recognized
              (smt-or (projection-guard pairs)
                      (projection-guard generic))))
        (list
         (outcome-ok
          (projection-guard pairs)
          (sym-value-constant
           (sym-constant-data
            (smt-app "DMap" (list (projection-value pairs))))))
         (outcome-ok
          generic-valid
          (sym-value-constant
           (sym-constant-data
            (smt-app
             "DMap"
             (list
              (smt-app "vlist_to_dplist"
                       (list (projection-value generic))))))))
         (outcome-error generic-error)
         (outcome-error (smt-not recognized))
         (outcome-timeout generic-timeout))))
     ((and (string=? name "listData") (= (length arguments) 1))
      (checked-constant
       (projection-map
        (lambda (values) (smt-app "DList" (list values)))
        (project-data-list (car arguments)))
       sym-constant-data))
     ((and (string=? name "iData") (= (length arguments) 1))
      (checked-constant
       (projection-map (lambda (value) (smt-app "DI" (list value)))
                       (project-integer (car arguments)))
       sym-constant-data))
     ((and (string=? name "bData") (= (length arguments) 1))
      (checked-constant
       (projection-map (lambda (value) (smt-app "DB" (list value)))
                       (project-bytes (car arguments)))
       sym-constant-data))
     ((and (member name
                   '("unConstrData" "unMapData" "unListData"
                     "unIData" "unBData"))
           (= (length arguments) 1))
      (checked-continuation
       (project-data (car arguments))
       (lambda (data)
         (let* ((constructor
                 (cond ((string=? name "unConstrData") "DConstr")
                       ((string=? name "unMapData") "DMap")
                       ((string=? name "unListData") "DList")
                       ((string=? name "unIData") "DI")
                       (else "DB")))
                (is (smt-is-ctor constructor data))
                (value
                 (cond
                  ((string=? name "unConstrData")
                   ;; UPLC unConstrData returns Pair Integer (List Data), not
                   ;; Pair Data Data.  Preserve those component types so the
                   ;; ordinary forced fstPair/sndPair followed by headList is
                   ;; usable by ScriptContext decoders.
                   (sym-value-pair
                    (sym-value-constant
                     (sym-constant-integer
                      (smt-app "dataConstrTag" (list data))))
                    (sym-value-constant
                     (sym-constant-data-list
                      (smt-app "dataConstrFields" (list data))))))
                  ((string=? name "unMapData")
                   (sym-value-constant
                    (sym-constant-pair-data-list
                     (smt-app "dataMapEntries" (list data)))))
                  ((string=? name "unListData")
                   (sym-value-constant
                    (sym-constant-data-list
                     (smt-app "dataListItems" (list data)))))
                  ((string=? name "unIData")
                   (sym-value-constant
                    (sym-constant-integer
                     (smt-app "dataInt" (list data)))))
                  (else
                   (sym-value-constant
                    (sym-constant-bytes
                     (smt-app "dataBytes" (list data))))))))
           (list (outcome-ok is value)
                 (outcome-error (smt-not is)))))))
     ((and (string=? name "equalsData") (= (length arguments) 2))
      (let ((right (car arguments)) (left (cadr arguments)))
        (checked-bool
         (projection-map2 smt-reflexive-eq
                          (project-data left) (project-data right)))))
     ((and (string=? name "mkPairData") (= (length arguments) 2))
      (let ((right (car arguments)) (left (cadr arguments)))
        (checked-projection
         (projection-map2 cons (project-data left) (project-data right))
         (lambda (pair)
           (sym-value-constant
            (sym-constant-pair-data (car pair) (cdr pair)))))))
     ((and (string=? name "mkNilData") (= (length arguments) 1))
      (let ((guard (unit-value-guard (car arguments))))
        (list
         (outcome-ok
          guard
          (sym-value-constant
           (sym-constant-data-list (smt-app "DNil" '()))))
         (outcome-error (smt-not guard)))))
     ((and (string=? name "mkNilPairData") (= (length arguments) 1))
      (let ((guard (unit-value-guard (car arguments))))
        (list
         (outcome-ok
          guard
          (sym-value-constant
           (sym-constant-pair-data-list (smt-app "DPNil" '()))))
         (outcome-error (smt-not guard)))))
     (else #f)))

  (define (symbolic-advanced-bytes name arguments)
    (cond
     ((and (string=? name "integerToByteString")
           (= (length arguments) 3))
      (let* ((integer (car arguments))
             (width (cadr arguments))
             (endian (caddr arguments))
             (projected
              (projection-map3
               (lambda (endian width integer)
                 (vector endian width integer))
               (project-bool endian) (project-integer width)
               (project-integer integer))))
        (checked-continuation
         projected
         (lambda (values)
           (let* ((endian-expression (vector-ref values 0))
                  (width-expression (vector-ref values 1))
                  (integer-expression (vector-ref values 2))
                  (defined
                   (smt-app
                    "uplc_integerToByteString_defined"
                    (list endian-expression width-expression
                          integer-expression))))
             (list
              (outcome-ok
               defined
               (sym-value-constant
                (sym-constant-bytes
                 (smt-app "uplc_integerToByteString"
                          (list endian-expression width-expression
                                integer-expression)))))
              (outcome-error (smt-not defined))))))))
     ((and (string=? name "byteStringToInteger")
           (= (length arguments) 2))
      (let ((bytes (car arguments)) (endian (cadr arguments)))
        (checked-constant
         (projection-map2
          (lambda (endian bytes)
            (smt-app "uplc_byteStringToInteger" (list endian bytes)))
          (project-bool endian) (project-bytes bytes))
         sym-constant-integer)))
     ((and (member name '("andByteString" "orByteString" "xorByteString"))
           (= (length arguments) 3))
      (let ((right (car arguments))
            (left (cadr arguments))
            (pad (caddr arguments)))
        (checked-constant
         (projection-map3
          (lambda (pad left right)
            (smt-app
             (cond ((string=? name "andByteString") "uplc_andByteString")
                   ((string=? name "orByteString") "uplc_orByteString")
                   (else "uplc_xorByteString"))
             (list pad left right)))
          (project-bool pad) (project-bytes left) (project-bytes right))
         sym-constant-bytes)))
     ((and (string=? name "complementByteString")
           (= (length arguments) 1))
      (checked-constant
       (projection-map
        (lambda (bytes)
          (smt-app "uplc_complementByteString" (list bytes)))
        (project-bytes (car arguments)))
       sym-constant-bytes))
     ((and (string=? name "readBit") (= (length arguments) 2))
      (let* ((index (car arguments)) (bytes (cadr arguments))
             (projected
              (projection-map2 cons (project-bytes bytes)
                               (project-integer index))))
        (checked-continuation
         projected
         (lambda (pair)
           (let* ((bytes-expression (car pair))
                  (index-expression (cdr pair))
                  (defined
                   (smt-app "uplc_readBit_defined"
                            (list bytes-expression index-expression))))
             (list
              (outcome-ok
               defined
               (sym-value-constant
                (sym-constant-bool
                 (smt-app "uplc_readBit"
                          (list bytes-expression index-expression)))))
              (outcome-error (smt-not defined))))))))
     ((and (string=? name "writeBits") (= (length arguments) 3))
      (let* ((value (car arguments))
             (indices (cadr arguments))
             (bytes (caddr arguments))
             (indices-type (symbolic-value-builtin-type indices))
             (indices-element-type
              (and (pair? indices-type) (eq? (car indices-type) 'list)
                   (cadr indices-type)))
             (indices-type-known? (and indices-element-type #t))
             (indices-type-ok? (eq? indices-element-type 'integer))
             (projected
              (projection-map3
               (lambda (bytes indices value)
                 (vector bytes indices value))
               (project-bytes bytes) (project-constant-list indices)
               (project-bool value))))
        (let ((guard (projection-guard projected)))
          (append
           (if indices-type-ok?
               (let* ((values (projection-value projected))
                      (bytes-expression (vector-ref values 0))
                      (indices-expression (vector-ref values 1))
                      (value-expression (vector-ref values 2))
                      (defined
                       (smt-app "uplc_writeBits_defined"
                                (list bytes-expression indices-expression
                                      value-expression))))
                 (list
                  (outcome-ok
                   (smt-and guard defined)
                   (sym-value-constant
                    (sym-constant-bytes
                     (smt-app "uplc_writeBits"
                              (list bytes-expression indices-expression
                                    value-expression)))))
                  (outcome-error (smt-and guard (smt-not defined)))))
               '())
           (list
            (outcome-error
             (if (and indices-type-known? (not indices-type-ok?))
                 guard smt-false))
            (outcome-error (smt-not guard))
            (outcome-timeout
             (if indices-type-known? smt-false guard)))))))
     ((and (string=? name "replicateByte") (= (length arguments) 2))
      (let* ((byte (car arguments)) (count (cadr arguments))
             (projected
              (projection-map2 cons (project-integer count)
                               (project-integer byte))))
        (checked-continuation
         projected
         (lambda (pair)
           (let* ((count-expression (car pair))
                  (byte-expression (cdr pair))
                  (defined
                   (smt-app "uplc_replicateByte_defined"
                            (list count-expression byte-expression))))
             (list
              (outcome-ok
               defined
               (sym-value-constant
                (sym-constant-bytes
                 (smt-app "uplc_replicateByte"
                          (list count-expression byte-expression)))))
              (outcome-error (smt-not defined))))))))
     ((and (member name '("shiftByteString" "rotateByteString"))
           (= (length arguments) 2))
      (let ((amount (car arguments)) (bytes (cadr arguments)))
        (checked-constant
         (projection-map2
          (lambda (bytes amount)
            (smt-app
             (if (string=? name "shiftByteString")
                 "uplc_shiftByteString" "uplc_rotateByteString")
             (list bytes amount)))
          (project-bytes bytes) (project-integer amount))
         sym-constant-bytes)))
     ((and (member name '("countSetBits" "findFirstSetBit"))
           (= (length arguments) 1))
      (checked-constant
       (projection-map
        (lambda (bytes)
          (smt-app
           (if (string=? name "countSetBits")
               "uplc_countSetBits" "uplc_findFirstSetBit")
           (list bytes)))
        (project-bytes (car arguments)))
       sym-constant-integer))
     ((and (string=? name "expModInteger") (= (length arguments) 3))
      (let* ((modulus (car arguments))
             (exponent (cadr arguments))
             (base (caddr arguments))
             (projected
              (projection-map3
               (lambda (base exponent modulus)
                 (vector base exponent modulus))
               (project-integer base) (project-integer exponent)
               (project-integer modulus))))
        (checked-continuation
         projected
         (lambda (values)
           (let* ((base-expression (vector-ref values 0))
                  (exponent-expression (vector-ref values 1))
                  (modulus-expression (vector-ref values 2))
                  (defined
                   (smt-app "uplc_expModInteger_defined"
                            (list base-expression exponent-expression
                                  modulus-expression))))
             (list
              (outcome-ok
               defined
               (sym-value-constant
                (sym-constant-integer
                 (smt-app "uplc_expModInteger"
                          (list base-expression exponent-expression
                                modulus-expression)))))
              (outcome-error (smt-not defined))))))))
     (else #f)))

  ;; `dropList` is an atomic UPLC builtin, but its symbolic argument can be an
  ;; inductive SMT list.  Expanding it here keeps UPLC compilation free of an
  ;; emitted recursive helper.  Crossing the finite structural frontier is a
  ;; timeout outcome, never a fabricated successful value.
  (define (bounded-list-drop nil-constructor tail-selector count values fuel)
    ;; Keep COUNT fixed and advance an integer offset.  This is equivalent to
    ;; repeatedly testing `(count - offset) <= 0`, but avoids materializing a
    ;; linear chain of symbolic subtraction bindings in the rendered query.
    (let loop ((offset 0) (current values) (remaining fuel))
      (let ((stop
             (smt-smart-or
              (smt-le count (smt-int offset))
              (smt-is-ctor nil-constructor current))))
        (cond
         ((smt-true? stop) (vector smt-true current))
         ((= remaining 0) (vector stop current))
         (else
          (let ((rest
                 (loop (+ offset 1)
                       (smt-app tail-selector (list current))
                       (- remaining 1))))
            (vector
             (smt-smart-or stop (vector-ref rest 0))
             (smt-smart-ite stop current (vector-ref rest 1)))))))))

  ;; Result is (guard completed value), or #f for a statically impossible
  ;; projection.
  (define (bounded-drop-result projected nil-constructor tail-selector fuel)
    (let ((guard (projection-guard projected)))
      (and
       (not (smt-false? guard))
       (let* ((arguments (projection-value projected))
              (dropped
               (bounded-list-drop
                nil-constructor tail-selector
                (car arguments) (cdr arguments) fuel)))
         (vector guard (vector-ref dropped 0) (vector-ref dropped 1))))))

  (define (bounded-drop-outcomes result make-value)
    (if (not result)
        '()
        (let ((guard (vector-ref result 0))
              (completed (vector-ref result 1))
              (value (vector-ref result 2)))
          (list
           (outcome-ok (smt-smart-and guard completed)
                       (make-value value))
           (outcome-timeout
            (smt-smart-and guard (smt-smart-not completed)))))))

  (define (symbolic-list-array-builtins name arguments fuel)
    (cond
     ((and (string=? name "dropList") (= (length arguments) 2))
      (let* ((unroll-fuel (if (integer? fuel) (min fuel 64) 32))
             (values (car arguments)) (count (cadr arguments))
             (constant-type (symbolic-value-builtin-type values))
             (constant-element-type
              (and (pair? constant-type) (eq? (car constant-type) 'list)
                   (cadr constant-type)))
             (constant-projection
              (projection-map2
               cons
               (project-integer count) (project-constant-list values)))
             (data-projection
              (projection-map2
               cons
               (project-integer count) (project-data-list values)))
             (pair-data-projection
              (projection-map2
               cons
               (project-integer count)
               (project-pair-data-list values)))
             (constant-result
              (bounded-drop-result
               constant-projection "VNil" "vtail" unroll-fuel))
             (data-result
              (bounded-drop-result
               data-projection "DNil" "dtail" unroll-fuel))
             (pair-data-result
              (bounded-drop-result
               pair-data-projection "DPNil" "dpTail" unroll-fuel)))
        (append
         (bounded-drop-outcomes
          constant-result
          (lambda (expression)
            (sym-value-constant
             (sym-constant-list
              expression length-unknown constant-element-type))))
         (bounded-drop-outcomes
          data-result
          (lambda (expression)
            (sym-value-constant (sym-constant-data-list expression))))
         (bounded-drop-outcomes
          pair-data-result
          (lambda (expression)
            (sym-value-constant
             (sym-constant-pair-data-list expression))))
         (list
          (outcome-error
           (smt-smart-not
            (smt-smart-or
             (projection-guard constant-projection)
             (smt-smart-or
              (projection-guard data-projection)
              (projection-guard pair-data-projection)))))))))
     ((and (string=? name "indexArray") (= (length arguments) 2))
      (let* ((index (car arguments)) (array (cadr arguments))
             (array-type (symbolic-value-builtin-type array))
             (array-element-type
              (and (pair? array-type) (eq? (car array-type) 'array)
                   (cadr array-type)))
             (projected
              (projection-map2 cons (project-array array)
                               (project-integer index))))
        (checked-continuation
         projected
         (lambda (pair)
           (let* ((array-expression (car pair))
                  (index-expression (cdr pair))
                  (in-range
                   (smt-and
                    (smt-ge index-expression (smt-int 0))
                    (smt-lt
                     index-expression
                     (smt-app "vlist_length" (list array-expression))))))
             (list
              (outcome-ok
               in-range
               (sym-value-dynamic
                (smt-app "vlist_index"
                         (list index-expression array-expression))
                array-element-type))
              (outcome-error (smt-not in-range))))))))
     ((and (string=? name "lengthOfArray") (= (length arguments) 1))
      (checked-constant
       (projection-map
        (lambda (values) (smt-app "vlist_length" (list values)))
        (project-array (car arguments)))
       sym-constant-integer))
     ((and (string=? name "listToArray") (= (length arguments) 1))
      (let* ((value (car arguments))
             (type (symbolic-value-builtin-type value))
             (element-type
              (and (pair? type) (eq? (car type) 'list) (cadr type))))
        (checked-constant
         (project-constant-list value)
         (lambda (expression)
           (sym-constant-array expression element-type)))))
     (else #f)))

  ;; CIP-153 Value is kept as its canonical Data map in the symbolic IR.
  ;;
  ;; Do not delegate symbolic Value operations to recursive SMT helpers.  Z3
  ;; otherwise has to discover the same list frontier independently for every
  ;; recursive helper in a query.  These routines construct a finite decision
  ;; DAG instead.  A result always carries a `completed` expression: reaching
  ;; a non-empty list after the selected compiler frontier becomes an explicit
  ;; UPLC timeout outcome, never a fabricated builtin result or error.

  (define value-min-quantity
    (smt-int -170141183460469231731687303715884105728))
  (define value-max-quantity
    (smt-int 170141183460469231731687303715884105727))
  (define value-empty-pairs (smt-app "DPNil" '()))
  (define value-empty-bytes (smt-seq-empty "Bytes"))

  (define current-value-builtin-unroll-limit
    (make-parameter
     20
     (lambda (limit)
       (unless (and (integer? limit) (exact? limit) (>= limit 0))
         (assertion-violation
          'current-value-builtin-unroll-limit
          "Value builtin unroll limit must be a nonnegative exact integer"
          limit))
       limit)))

  ;; Inner token-name maps and outer policy maps have different realistic
  ;; widths. Keep a separate cap so a query can cover Ada + one policy while
  ;; specializing each policy to one token name. The default preserves the
  ;; historical single-frontier behavior.
  (define current-value-token-unroll-limit
    (make-parameter
     20
     (lambda (limit)
       (unless (and (integer? limit) (exact? limit) (>= limit 0))
         (assertion-violation
          'current-value-token-unroll-limit
          "Value token-map unroll limit must be a nonnegative exact integer"
          limit))
       limit)))

  (define (value-smart-all expressions)
    (fold-left smt-smart-and smt-true expressions))
  (define (value-smart-any expressions)
    (fold-left smt-smart-or smt-false expressions))
  (define (value-pairs-empty? entries)
    (smt-is-ctor "DPNil" entries))
  (define (value-pair-key entries)
    (smt-app "dpKey" (list entries)))
  (define (value-pair-value entries)
    (smt-app "dpValue" (list entries)))
  (define (value-pair-tail entries)
    (smt-app "dpTail" (list entries)))
  (define (value-data-bytes datum)
    (smt-app "dataBytes" (list datum)))
  (define (value-data-integer datum)
    (smt-app "dataInt" (list datum)))
  (define (value-data-map datum)
    (smt-app "dataMapEntries" (list datum)))
  (define (value-data-map-expression entries)
    (smt-app "DMap" (list entries)))
  (define (value-bytes-data-expression bytes)
    (smt-app "DB" (list bytes)))
  (define (value-integer-data-expression integer)
    (smt-app "DI" (list integer)))
  (define (value-pair-cons key datum tail)
    (smt-app "DPCons" (list key datum tail)))

  ;; Key traversal itself is unrolled here.  Keep byte ordering factored
  ;; through the shared byte comparator so one 32-byte lexicographic formula
  ;; is not copied into every unrolled map step.  This helper is independent of
  ;; the Value list recursion eliminated below.
  (define (value-bytes-lt left right)
    (smt-app "bytes_lt" (list left right)))

  (define (value-quantity-valid quantity)
    (value-smart-all
     (list (smt-ne quantity (smt-int 0))
           (smt-ge quantity value-min-quantity)
           (smt-le quantity value-max-quantity))))
  (define (value-sum-valid quantity)
    (value-smart-all
     (list (smt-ge quantity value-min-quantity)
           (smt-le quantity value-max-quantity))))

  ;; Bounded predicate: #(completed value).
  (define (value-bounded-predicate completed value)
    (vector completed value))
  (define (value-bounded-predicate-completed result) (vector-ref result 0))
  (define (value-bounded-predicate-value result) (vector-ref result 1))

  ;; Bounded lookup: #(completed found value).  `found` is used by the outer
  ;; currency-map scan; token lookup exposes only its integer result.
  (define (value-bounded-lookup completed found value)
    (vector completed found value))
  (define (value-bounded-lookup-completed result) (vector-ref result 0))
  (define (value-bounded-lookup-found result) (vector-ref result 1))
  (define (value-bounded-lookup-value result) (vector-ref result 2))

  ;; Bounded transform: #(completed defined value).  `defined` distinguishes
  ;; a real builtin failure (for example signed-128 addition overflow) from a
  ;; frontier timeout.
  (define (value-bounded-transform completed defined value)
    (vector completed defined value))
  (define (value-bounded-transform-completed result) (vector-ref result 0))
  (define (value-bounded-transform-defined result) (vector-ref result 1))
  (define (value-bounded-transform-value result) (vector-ref result 2))

  (define (value-structural-fuel fuel)
    ;; Value traversal has an explicit cap independent of CEK fuel.
    (min
     (current-value-builtin-unroll-limit)
     fuel))

  (define (value-token-structural-fuel outer-fuel)
    (min outer-fuel (current-value-token-unroll-limit)))

  (define (bounded-value-token-map-valid entries fuel)
    (let loop ((current entries)
               (previous value-empty-bytes)
               (has-previous? #f)
               (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (value-bounded-predicate empty? empty?)
            (let* ((key-data (value-pair-key current))
                   (quantity-data (value-pair-value current))
                   (key (value-data-bytes key-data))
                   (quantity (value-data-integer quantity-data))
                   (local-valid
                    (value-smart-all
                     (list
                      (smt-is-ctor "DB" key-data)
                      (smt-le (smt-seq-length key) (smt-int 32))
                      (smt-is-ctor "DI" quantity-data)
                      (value-quantity-valid quantity)
                      (if has-previous?
                          (value-bytes-lt previous key)
                          smt-true))))
                   (rest
                    (loop (value-pair-tail current) key #t (- remaining 1)))
                   (rest-completed
                    (value-bounded-predicate-completed rest))
                   (rest-valid (value-bounded-predicate-value rest)))
              (value-bounded-predicate
               (value-smart-any
                (list empty? (smt-smart-not local-valid) rest-completed))
               (smt-smart-or
                empty? (smt-smart-and local-valid rest-valid))))))))

  (define (bounded-value-outer-map-valid entries fuel)
    (let loop ((current entries)
               (previous value-empty-bytes)
               (has-previous? #f)
               (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (value-bounded-predicate empty? empty?)
            (let* ((key-data (value-pair-key current))
                   (token-map-data (value-pair-value current))
                   (key (value-data-bytes key-data))
                   (token-entries (value-data-map token-map-data))
                   (local-valid
                    (value-smart-all
                     (list
                      (smt-is-ctor "DB" key-data)
                      (smt-le (smt-seq-length key) (smt-int 32))
                      (smt-is-ctor "DMap" token-map-data)
                      (smt-smart-not (value-pairs-empty? token-entries))
                      (if has-previous?
                          (value-bytes-lt previous key)
                          smt-true))))
                   (tokens
                    (bounded-value-token-map-valid
                     token-entries (value-token-structural-fuel fuel)))
                   (rest
                    (loop (value-pair-tail current) key #t (- remaining 1)))
                   (tokens-completed
                    (value-bounded-predicate-completed tokens))
                   (tokens-valid (value-bounded-predicate-value tokens))
                   (rest-completed
                    (value-bounded-predicate-completed rest))
                   (rest-valid (value-bounded-predicate-value rest))
                   (entry-completed
                    (smt-smart-or
                     (smt-smart-not local-valid)
                     (smt-smart-and
                      tokens-completed
                      (smt-smart-or
                       (smt-smart-not tokens-valid) rest-completed))))
                   (entry-valid
                    (value-smart-all
                     (list local-valid tokens-valid rest-valid))))
              (value-bounded-predicate
               (smt-smart-or empty? entry-completed)
               (smt-smart-or empty? entry-valid)))))))

  (define (bounded-value-data-valid datum fuel)
    (let* ((map? (smt-is-ctor "DMap" datum))
           (outer
            (bounded-value-outer-map-valid (value-data-map datum) fuel)))
      (value-bounded-predicate
       (smt-smart-or
        (smt-smart-not map?)
        (value-bounded-predicate-completed outer))
       (smt-smart-and map? (value-bounded-predicate-value outer)))))

  (define (bounded-value-token-lookup entries token fuel)
    (let loop ((current entries) (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (value-bounded-lookup empty? smt-false (smt-int 0))
            (let* ((key
                    (value-data-bytes (value-pair-key current)))
                   (equal? (smt-eq key token))
                   (before? (value-bytes-lt token key))
                   (rest
                    (loop (value-pair-tail current) (- remaining 1)))
                   (rest-completed (value-bounded-lookup-completed rest))
                   (rest-found (value-bounded-lookup-found rest))
                   (rest-value (value-bounded-lookup-value rest)))
              (value-bounded-lookup
               (value-smart-any (list empty? equal? before? rest-completed))
               (smt-smart-and
                (smt-smart-not empty?)
                (smt-smart-or
                 equal?
                 (smt-smart-and
                  (smt-smart-not before?) rest-found)))
               (smt-smart-ite
                empty? (smt-int 0)
                (smt-smart-ite
                 equal?
                 (value-data-integer (value-pair-value current))
                 (smt-smart-ite before? (smt-int 0) rest-value)))))))))

  (define (bounded-value-currency-lookup entries currency fuel)
    (let loop ((current entries) (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (value-bounded-lookup empty? smt-false value-empty-pairs)
            (let* ((key
                    (value-data-bytes (value-pair-key current)))
                   (equal? (smt-eq key currency))
                   (before? (value-bytes-lt currency key))
                   (rest
                    (loop (value-pair-tail current) (- remaining 1)))
                   (rest-completed (value-bounded-lookup-completed rest))
                   (rest-found (value-bounded-lookup-found rest))
                   (rest-value (value-bounded-lookup-value rest)))
              (value-bounded-lookup
               (value-smart-any (list empty? equal? before? rest-completed))
               (smt-smart-and
                (smt-smart-not empty?)
                (smt-smart-or
                 equal?
                 (smt-smart-and
                  (smt-smart-not before?) rest-found)))
               (smt-smart-ite
                empty? value-empty-pairs
                (smt-smart-ite
                 equal?
                 (value-data-map (value-pair-value current))
                 (smt-smart-ite before? value-empty-pairs rest-value)))))))))

  (define (bounded-value-lookup entries currency token fuel)
    (let* ((currency-result
            (bounded-value-currency-lookup entries currency fuel))
           (found? (value-bounded-lookup-found currency-result))
           (token-result
            (bounded-value-token-lookup
             (value-bounded-lookup-value currency-result) token
             (value-token-structural-fuel fuel))))
      (value-bounded-lookup
       (smt-smart-and
        (value-bounded-lookup-completed currency-result)
        (smt-smart-or
         (smt-smart-not found?)
         (value-bounded-lookup-completed token-result)))
       (smt-smart-and found? (value-bounded-lookup-found token-result))
       (smt-smart-ite
        found? (value-bounded-lookup-value token-result) (smt-int 0)))))

  (define (bounded-value-token-union left right fuel)
    (let loop ((left-current left)
               (right-current right)
               (remaining fuel))
      (let ((left-empty? (value-pairs-empty? left-current))
            (right-empty? (value-pairs-empty? right-current)))
        (if (= remaining 0)
            (value-bounded-transform
             (smt-smart-or left-empty? right-empty?) smt-true
             (smt-smart-ite left-empty? right-current left-current))
            (let* ((left-key-data (value-pair-key left-current))
                   (right-key-data (value-pair-key right-current))
                   (left-key (value-data-bytes left-key-data))
                   (right-key (value-data-bytes right-key-data))
                   (equal? (smt-eq left-key right-key))
                   (left-before? (value-bytes-lt left-key right-key))
                   (quantity
                    (smt-int-add
                     (value-data-integer (value-pair-value left-current))
                     (value-data-integer (value-pair-value right-current))))
                   (local-defined
                    (smt-smart-or
                     (smt-smart-not equal?) (value-sum-valid quantity)))
                   (next-left
                    (smt-smart-ite
                     equal? (value-pair-tail left-current)
                     (smt-smart-ite
                      left-before? (value-pair-tail left-current)
                      left-current)))
                   (next-right
                    (smt-smart-ite
                     equal? (value-pair-tail right-current)
                     (smt-smart-ite
                      left-before? right-current
                      (value-pair-tail right-current))))
                   (rest (loop next-left next-right (- remaining 1)))
                   (rest-completed
                    (value-bounded-transform-completed rest))
                   (rest-defined (value-bounded-transform-defined rest))
                   (rest-value (value-bounded-transform-value rest))
                   (equal-value
                    (smt-smart-ite
                     (smt-eq quantity (smt-int 0))
                     rest-value
                     (value-pair-cons
                      left-key-data
                      (value-integer-data-expression quantity)
                      rest-value)))
                   (step-value
                    (smt-smart-ite
                     equal? equal-value
                     (smt-smart-ite
                      left-before?
                      (value-pair-cons
                       left-key-data (value-pair-value left-current)
                       rest-value)
                      (value-pair-cons
                       right-key-data (value-pair-value right-current)
                       rest-value))))
                   (base? (smt-smart-or left-empty? right-empty?)))
              (value-bounded-transform
               (value-smart-any
                (list base? (smt-smart-not local-defined) rest-completed))
               (smt-smart-or
                base? (smt-smart-and local-defined rest-defined))
               (smt-smart-ite
                left-empty? right-current
                (smt-smart-ite right-empty? left-current step-value))))))))

  (define (bounded-value-outer-union left right fuel)
    (let loop ((left-current left)
               (right-current right)
               (remaining fuel))
      (let ((left-empty? (value-pairs-empty? left-current))
            (right-empty? (value-pairs-empty? right-current)))
        (if (= remaining 0)
            (value-bounded-transform
             (smt-smart-or left-empty? right-empty?) smt-true
             (smt-smart-ite left-empty? right-current left-current))
            (let* ((left-key-data (value-pair-key left-current))
                   (right-key-data (value-pair-key right-current))
                   (left-key (value-data-bytes left-key-data))
                   (right-key (value-data-bytes right-key-data))
                   (equal? (smt-eq left-key right-key))
                   (left-before? (value-bytes-lt left-key right-key))
                   (inner
                    (bounded-value-token-union
                     (value-data-map (value-pair-value left-current))
                     (value-data-map (value-pair-value right-current))
                     (value-token-structural-fuel fuel)))
                   (inner-completed
                    (value-bounded-transform-completed inner))
                   (inner-defined (value-bounded-transform-defined inner))
                   (inner-value (value-bounded-transform-value inner))
                   (next-left
                    (smt-smart-ite
                     equal? (value-pair-tail left-current)
                     (smt-smart-ite
                      left-before? (value-pair-tail left-current)
                      left-current)))
                   (next-right
                    (smt-smart-ite
                     equal? (value-pair-tail right-current)
                     (smt-smart-ite
                      left-before? right-current
                      (value-pair-tail right-current))))
                   (rest (loop next-left next-right (- remaining 1)))
                   (rest-completed
                    (value-bounded-transform-completed rest))
                   (rest-defined (value-bounded-transform-defined rest))
                   (rest-value (value-bounded-transform-value rest))
                   (local-failed
                    (smt-smart-and
                     equal?
                     (smt-smart-and
                      inner-completed (smt-smart-not inner-defined))))
                   (local-ready
                    (smt-smart-or
                     (smt-smart-not equal?)
                     (smt-smart-and inner-completed inner-defined)))
                   (equal-value
                    (smt-smart-ite
                     (value-pairs-empty? inner-value)
                     rest-value
                     (value-pair-cons
                      left-key-data (value-data-map-expression inner-value)
                      rest-value)))
                   (step-value
                    (smt-smart-ite
                     equal? equal-value
                     (smt-smart-ite
                      left-before?
                      (value-pair-cons
                       left-key-data (value-pair-value left-current)
                       rest-value)
                      (value-pair-cons
                       right-key-data (value-pair-value right-current)
                       rest-value))))
                   (base? (smt-smart-or left-empty? right-empty?)))
              (value-bounded-transform
               (value-smart-any
                (list base? local-failed
                      (smt-smart-and local-ready rest-completed)))
               (smt-smart-or
                base? (smt-smart-and local-ready rest-defined))
               (smt-smart-ite
                left-empty? right-current
                (smt-smart-ite right-empty? left-current step-value))))))))

  (define (bounded-value-token-nonnegative entries fuel)
    (let loop ((current entries) (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (value-bounded-predicate empty? empty?)
            (let* ((local
                    (smt-ge
                     (value-data-integer (value-pair-value current))
                     (smt-int 0)))
                   (rest
                    (loop (value-pair-tail current) (- remaining 1)))
                   (rest-completed
                    (value-bounded-predicate-completed rest))
                   (rest-value (value-bounded-predicate-value rest)))
              (value-bounded-predicate
               (value-smart-any
                (list empty? (smt-smart-not local) rest-completed))
               (smt-smart-or
                empty? (smt-smart-and local rest-value))))))))

  (define (bounded-value-outer-nonnegative entries fuel)
    (let loop ((current entries) (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (value-bounded-predicate empty? empty?)
            (let* ((inner
                    (bounded-value-token-nonnegative
                     (value-data-map (value-pair-value current))
                     (value-token-structural-fuel fuel)))
                   (rest
                    (loop (value-pair-tail current) (- remaining 1)))
                   (inner-completed
                    (value-bounded-predicate-completed inner))
                   (inner-value (value-bounded-predicate-value inner))
                   (rest-completed
                    (value-bounded-predicate-completed rest))
                   (rest-value (value-bounded-predicate-value rest))
                   (inner-failed
                    (smt-smart-and
                     inner-completed (smt-smart-not inner-value)))
                   (inner-ready
                    (smt-smart-and inner-completed inner-value)))
              (value-bounded-predicate
               (value-smart-any
                (list empty? inner-failed
                      (smt-smart-and inner-ready rest-completed)))
               (smt-smart-or
                empty? (smt-smart-and inner-value rest-value))))))))

  (define (bounded-value-token-contains source target fuel)
    (let loop ((current target) (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (value-bounded-predicate empty? empty?)
            (let* ((token
                    (value-data-bytes (value-pair-key current)))
                   (source-quantity
                    (bounded-value-token-lookup source token fuel))
                   (comparison
                    (smt-ge
                     (value-bounded-lookup-value source-quantity)
                     (value-data-integer (value-pair-value current))))
                   (local-completed
                    (value-bounded-lookup-completed source-quantity))
                   (local-failed
                    (smt-smart-and
                     local-completed (smt-smart-not comparison)))
                   (local-ready
                    (smt-smart-and local-completed comparison))
                   (rest
                    (loop (value-pair-tail current) (- remaining 1)))
                   (rest-completed
                    (value-bounded-predicate-completed rest))
                   (rest-value (value-bounded-predicate-value rest)))
              (value-bounded-predicate
               (value-smart-any
                (list empty? local-failed
                      (smt-smart-and local-ready rest-completed)))
               (smt-smart-or
                empty? (smt-smart-and comparison rest-value))))))))

  (define (bounded-value-outer-contains source target fuel)
    (let loop ((current target) (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (value-bounded-predicate empty? empty?)
            (let* ((currency
                    (value-data-bytes (value-pair-key current)))
                   (source-currency
                    (bounded-value-currency-lookup source currency fuel))
                   (source-tokens
                    (smt-smart-ite
                     (value-bounded-lookup-found source-currency)
                     (value-bounded-lookup-value source-currency)
                     value-empty-pairs))
                   (tokens
                    (bounded-value-token-contains
                     source-tokens
                     (value-data-map (value-pair-value current))
                     (value-token-structural-fuel fuel)))
                   (entry-completed
                    (smt-smart-and
                     (value-bounded-lookup-completed source-currency)
                     (value-bounded-predicate-completed tokens)))
                   (entry-value (value-bounded-predicate-value tokens))
                   (entry-failed
                    (smt-smart-and
                     entry-completed (smt-smart-not entry-value)))
                   (entry-ready
                    (smt-smart-and entry-completed entry-value))
                   (rest
                    (loop (value-pair-tail current) (- remaining 1)))
                   (rest-completed
                    (value-bounded-predicate-completed rest))
                   (rest-value (value-bounded-predicate-value rest)))
              (value-bounded-predicate
               (value-smart-any
                (list empty? entry-failed
                      (smt-smart-and entry-ready rest-completed)))
               (smt-smart-or
                empty? (smt-smart-and entry-value rest-value))))))))

  (define (bounded-value-token-put token quantity entries fuel)
    (let loop ((current entries) (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (value-bounded-transform empty? smt-true
                                     (smt-smart-ite
                                      (smt-eq quantity (smt-int 0))
                                      value-empty-pairs
                                      (value-pair-cons
                                       (value-bytes-data-expression token)
                                       (value-integer-data-expression quantity)
                                       value-empty-pairs)))
            (let* ((key
                    (value-data-bytes (value-pair-key current)))
                   (equal? (smt-eq token key))
                   (before? (value-bytes-lt token key))
                   (rest
                    (loop (value-pair-tail current) (- remaining 1)))
                   (rest-completed
                    (value-bounded-transform-completed rest))
                   (rest-value (value-bounded-transform-value rest))
                   (new-entry
                    (value-pair-cons
                     (value-bytes-data-expression token)
                     (value-integer-data-expression quantity)
                     value-empty-pairs))
                   (empty-value
                    (smt-smart-ite
                     (smt-eq quantity (smt-int 0))
                     value-empty-pairs new-entry))
                   (equal-value
                    (smt-smart-ite
                     (smt-eq quantity (smt-int 0))
                     (value-pair-tail current)
                     (value-pair-cons
                      (value-bytes-data-expression token)
                      (value-integer-data-expression quantity)
                      (value-pair-tail current))))
                   (before-value
                    (smt-smart-ite
                     (smt-eq quantity (smt-int 0))
                     current
                     (value-pair-cons
                      (value-bytes-data-expression token)
                      (value-integer-data-expression quantity) current)))
                   (after-value
                    (value-pair-cons
                     (value-pair-key current) (value-pair-value current)
                     rest-value)))
              (value-bounded-transform
               (value-smart-any
                (list empty? equal? before? rest-completed))
               smt-true
               (smt-smart-ite
                empty? empty-value
                (smt-smart-ite
                 equal? equal-value
                 (smt-smart-ite before? before-value after-value)))))))))

  (define (bounded-value-outer-put currency token quantity entries fuel)
    (let loop ((current entries) (remaining fuel))
      (let ((empty? (value-pairs-empty? current)))
        (if (= remaining 0)
            (let ((new-entry
                   (value-pair-cons
                    (value-bytes-data-expression currency)
                    (value-data-map-expression
                     (value-pair-cons
                      (value-bytes-data-expression token)
                      (value-integer-data-expression quantity)
                      value-empty-pairs))
                    value-empty-pairs)))
              (value-bounded-transform
               empty? smt-true
               (smt-smart-ite
                (smt-eq quantity (smt-int 0)) value-empty-pairs new-entry)))
            (let* ((key
                    (value-data-bytes (value-pair-key current)))
                   (equal? (smt-eq currency key))
                   (before? (value-bytes-lt currency key))
                   (inner
                    (bounded-value-token-put
                     token quantity
                     (value-data-map (value-pair-value current))
                     (value-token-structural-fuel fuel)))
                   (inner-completed
                    (value-bounded-transform-completed inner))
                   (inner-value (value-bounded-transform-value inner))
                   (rest
                    (loop (value-pair-tail current) (- remaining 1)))
                   (rest-completed
                    (value-bounded-transform-completed rest))
                   (rest-value (value-bounded-transform-value rest))
                   (new-entry
                    (value-pair-cons
                     (value-bytes-data-expression currency)
                     (value-data-map-expression
                      (value-pair-cons
                       (value-bytes-data-expression token)
                       (value-integer-data-expression quantity)
                       value-empty-pairs))
                     value-empty-pairs))
                   (empty-value
                    (smt-smart-ite
                     (smt-eq quantity (smt-int 0))
                     value-empty-pairs new-entry))
                   (equal-value
                    (smt-smart-ite
                     (value-pairs-empty? inner-value)
                     (value-pair-tail current)
                     (value-pair-cons
                      (value-bytes-data-expression currency)
                      (value-data-map-expression inner-value)
                      (value-pair-tail current))))
                   (before-value
                    (smt-smart-ite
                     (smt-eq quantity (smt-int 0))
                     current
                     (value-pair-cons
                      (value-bytes-data-expression currency)
                      (value-data-map-expression
                       (value-pair-cons
                        (value-bytes-data-expression token)
                        (value-integer-data-expression quantity)
                        value-empty-pairs))
                      current)))
                   (after-value
                    (value-pair-cons
                     (value-pair-key current) (value-pair-value current)
                     rest-value))
                   (equal-completed
                    (smt-smart-and equal? inner-completed))
                   (after-completed
                    (smt-smart-and
                     (smt-smart-and
                      (smt-smart-not equal?) (smt-smart-not before?))
                     rest-completed)))
              (value-bounded-transform
               (value-smart-any
                (list empty? before? equal-completed after-completed))
               smt-true
               (smt-smart-ite
                empty? empty-value
                (smt-smart-ite
                 equal? equal-value
                 (smt-smart-ite before? before-value after-value)))))))))

  (define (value-transform-outcomes guard result make-value)
    (let ((completed (value-bounded-transform-completed result))
          (defined (value-bounded-transform-defined result))
          (value (value-bounded-transform-value result)))
      (list
       (outcome-ok
        (value-smart-all (list guard completed defined))
        (make-value value))
       (outcome-error
        (smt-smart-or
         (smt-smart-not guard)
         (value-smart-all
          (list guard completed (smt-smart-not defined)))))
       (outcome-timeout
        (smt-smart-and guard (smt-smart-not completed))))))

  (define (symbolic-value-builtins name arguments fuel)
    (let ((unroll-fuel (value-structural-fuel fuel)))
    (cond
     ((and (string=? name "unValueData") (= (length arguments) 1))
      (let* ((data (project-data (car arguments)))
             (expression (projection-value data))
             (checked (bounded-value-data-valid expression unroll-fuel))
             (typed (projection-guard data))
             (completed (value-bounded-predicate-completed checked))
             (valid (value-bounded-predicate-value checked)))
        (list
         (outcome-ok
          (value-smart-all (list typed completed valid))
          (sym-value-constant (sym-constant-value expression)))
         (outcome-error
          (smt-smart-or
           (smt-smart-not typed)
           (value-smart-all
            (list typed completed (smt-smart-not valid)))))
         (outcome-timeout
          (smt-smart-and typed (smt-smart-not completed))))))
     ((and (string=? name "valueData") (= (length arguments) 1))
      (checked-constant
       (project-value (car arguments)) sym-constant-data))
     ((and (string=? name "lookupCoin") (= (length arguments) 3))
      ;; CEK arguments are stored newest-first: Value, token, currency.
      (let* ((value (project-value (car arguments)))
             (token (project-bytes (cadr arguments)))
             (currency (project-bytes (caddr arguments)))
             (value-expression (projection-value value))
             (token-expression (projection-value token))
             (currency-expression (projection-value currency))
             (defined
              (smt-all
               (list (projection-guard value)
                     (projection-guard token)
                     (projection-guard currency))))
             (lookup
              (bounded-value-lookup
               (value-data-map value-expression)
               currency-expression token-expression unroll-fuel))
             (completed (value-bounded-lookup-completed lookup)))
        (list
         (outcome-ok
          (smt-smart-and defined completed)
          (sym-value-constant
           (sym-constant-integer
            (value-bounded-lookup-value lookup))))
         (outcome-error (smt-smart-not defined))
         (outcome-timeout
          (smt-smart-and defined (smt-smart-not completed))))))
     ((and (string=? name "unionValue") (= (length arguments) 2))
      (let* ((right (project-value (car arguments)))
             (left (project-value (cadr arguments)))
             (left-expression (projection-value left))
             (right-expression (projection-value right))
             (typed
              (smt-all
               (list
                (projection-guard left)
                (projection-guard right))))
             (merged
              (bounded-value-outer-union
               (value-data-map left-expression)
               (value-data-map right-expression)
               unroll-fuel)))
        (value-transform-outcomes
         typed merged
         (lambda (entries)
           (sym-value-constant
            (sym-constant-value (value-data-map-expression entries)))))))
     ((and (string=? name "valueContains") (= (length arguments) 2))
      (let* ((right (project-value (car arguments)))
             (left (project-value (cadr arguments)))
             (left-expression (projection-value left))
             (right-expression (projection-value right))
             (typed
              (smt-all
               (list
                (projection-guard left)
                (projection-guard right))))
             (left-entries (value-data-map left-expression))
             (right-entries (value-data-map right-expression))
             (left-domain
              (bounded-value-outer-nonnegative left-entries unroll-fuel))
             (right-domain
              (bounded-value-outer-nonnegative right-entries unroll-fuel))
             (contains
              (bounded-value-outer-contains
               left-entries right-entries unroll-fuel))
             (left-completed
              (value-bounded-predicate-completed left-domain))
             (right-completed
              (value-bounded-predicate-completed right-domain))
             (left-valid (value-bounded-predicate-value left-domain))
             (right-valid (value-bounded-predicate-value right-domain))
             (domain-failed
              (smt-smart-or
               (smt-smart-and
                left-completed (smt-smart-not left-valid))
               (smt-smart-and
                right-completed (smt-smart-not right-valid))))
             (domain-ready
              (value-smart-all
               (list left-completed left-valid
                     right-completed right-valid)))
             (completed
              (smt-smart-or
               domain-failed
               (smt-smart-and
                domain-ready
                (value-bounded-predicate-completed contains)))))
        (list
         (outcome-ok
          (smt-smart-and typed
                         (smt-smart-and domain-ready completed))
          (sym-value-constant
           (sym-constant-bool
            (value-bounded-predicate-value contains))))
         (outcome-error
          (smt-smart-or
           (smt-smart-not typed)
           (smt-smart-and typed domain-failed)))
         (outcome-timeout
          (smt-smart-and typed (smt-smart-not completed))))))
     ((and (string=? name "insertCoin") (= (length arguments) 4))
      (let* ((value (project-value (car arguments)))
             (quantity (project-integer (cadr arguments)))
             (token (project-bytes (caddr arguments)))
             (currency (project-bytes (cadddr arguments)))
             (value-expression (projection-value value))
             (quantity-expression (projection-value quantity))
             (token-expression (projection-value token))
             (currency-expression (projection-value currency))
             (typed
              (smt-all
               (list
                (projection-guard value)
                (projection-guard quantity)
                (projection-guard token)
                (projection-guard currency))))
             (arguments-defined
              (smt-smart-or
               (smt-eq quantity-expression (smt-int 0))
               (value-smart-all
                (list
                 (smt-le (smt-seq-length currency-expression) (smt-int 32))
                 (smt-le (smt-seq-length token-expression) (smt-int 32))
                 (value-quantity-valid quantity-expression)))))
             (put
              (bounded-value-outer-put
               currency-expression token-expression quantity-expression
               (value-data-map value-expression) unroll-fuel))
             (completed (value-bounded-transform-completed put)))
        (list
         (outcome-ok
          (value-smart-all (list typed arguments-defined completed))
          (sym-value-constant
           (sym-constant-value
            (value-data-map-expression
             (value-bounded-transform-value put)))))
         (outcome-error
          (smt-smart-or
           (smt-smart-not typed)
           (smt-smart-and typed (smt-smart-not arguments-defined))))
         (outcome-timeout
          (value-smart-all
           (list typed arguments-defined (smt-smart-not completed)))))))
     (else #f))))

  (define unsupported-builtin-names
    '("sha2_256" "sha3_256" "blake2b_256"
      "verifyEd25519Signature" "serialiseData"
      "verifyEcdsaSecp256k1Signature" "verifySchnorrSecp256k1Signature"
      "keccak_256" "blake2b_224" "ripemd_160"
      "scaleValue"
      "bls12_381_G1_add" "bls12_381_G1_neg"
      "bls12_381_G1_scalarMul" "bls12_381_G1_equal"
      "bls12_381_G1_compress" "bls12_381_G1_uncompress"
      "bls12_381_G1_hashToGroup" "bls12_381_G2_add"
      "bls12_381_G2_neg" "bls12_381_G2_scalarMul"
      "bls12_381_G2_equal" "bls12_381_G2_compress"
      "bls12_381_G2_uncompress" "bls12_381_G2_hashToGroup"
      "bls12_381_millerLoop" "bls12_381_mulMlResult"
      "bls12_381_finalVerify" "bls12_381_G1_multiScalarMul"
      "bls12_381_G2_multiScalarMul"))

  (define integer-builtin-names
    '("addInteger" "subtractInteger" "multiplyInteger" "divideInteger"
      "quotientInteger" "remainderInteger" "modInteger" "equalsInteger"
      "lessThanInteger" "lessThanEqualsInteger"))

  (define basic-byte-builtin-names
    '("appendByteString" "consByteString" "sliceByteString"
      "lengthOfByteString" "indexByteString" "equalsByteString"
      "lessThanByteString" "lessThanEqualsByteString"))

  (define string-builtin-names
    '("appendString" "equalsString" "encodeUtf8" "decodeUtf8"))

  (define control-pair-builtin-names
    '("ifThenElse" "chooseUnit" "trace" "fstPair" "sndPair"))

  (define list-builtin-names
    '("chooseList" "mkCons" "headList" "tailList" "nullList"))

  (define data-builtin-names
    '("chooseData" "constrData" "mapData" "listData" "iData" "bData"
      "unConstrData" "unMapData" "unListData" "unIData" "unBData"
      "equalsData" "mkPairData" "mkNilData" "mkNilPairData"))

  (define advanced-byte-builtin-names
    '("integerToByteString" "byteStringToInteger" "andByteString"
      "orByteString" "xorByteString" "complementByteString" "readBit"
      "writeBits" "replicateByte" "shiftByteString" "rotateByteString"
      "countSetBits" "findFirstSetBit" "expModInteger"))

  (define array-list-builtin-names
    '("dropList" "indexArray" "lengthOfArray" "listToArray"))

  (define value-builtin-names
    '("insertCoin" "lookupCoin" "unionValue" "valueContains" "valueData"
      "unValueData"))

  (define symbolic-evaluate-builtin
    (case-lambda
      ((builtin arguments) (symbolic-evaluate-builtin builtin arguments 32))
      ((builtin arguments fuel)
       (let ((name (compiler-builtin-name builtin)))
         (cond
          ((member name integer-builtin-names)
           (or (symbolic-integer-arithmetic name arguments) error-outcomes))
          ((member name basic-byte-builtin-names)
           (or (symbolic-basic-bytes name arguments) error-outcomes))
          ((member name string-builtin-names)
           (or (symbolic-strings name arguments) error-outcomes))
          ((member name control-pair-builtin-names)
           (or (symbolic-control-and-pairs name arguments) error-outcomes))
          ((member name list-builtin-names)
           (or (symbolic-lists name arguments) error-outcomes))
          ((member name data-builtin-names)
           (or (symbolic-data-builtins name arguments) error-outcomes))
          ((member name advanced-byte-builtin-names)
           (or (symbolic-advanced-bytes name arguments) error-outcomes))
          ((member name array-list-builtin-names)
           (or (symbolic-list-array-builtins name arguments fuel)
               error-outcomes))
          ((member name value-builtin-names)
           (or (symbolic-value-builtins name arguments fuel) error-outcomes))
          ((member name unsupported-builtin-names) timeout-outcomes)
          (else error-outcomes))))))

)
