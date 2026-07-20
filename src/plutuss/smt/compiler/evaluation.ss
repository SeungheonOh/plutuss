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
   symbolic-evaluate-builtin symbolic-evaluate-saturated-builtin)
  (import (chezscheme)
          (plutuss builtins)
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
             (all-exact-integers? (vector-ref (cadr constants) 1)))
        ;; The old runtime representation is safe after deriving the one
        ;; admissible element type from the exact contents.  In particular an
        ;; empty ConstList succeeds independently of its source annotation,
        ;; exactly like Moist.CEK.constListToInts [].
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
                        '(const-list data-list))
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
                 (exact-success
                  (exact-const-list
                   (cons head (vector-ref tail 1)))))
                ((data-list)
                 (if (exact-tag? head 'data)
                     (exact-success
                      (exact-const-data-list
                       (cons (vector-ref head 1)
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
                     (exact-success (exact-const-list (cdr items)))))))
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
        (if (and (= (length constants) 1)
                 (exact-tag? (car constants) 'pair-data-list))
            (exact-success
             (exact-const-data
              (list 'Map (vector-ref (car constants) 1))))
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
               (exact-const-pair-data
                (list 'I (cadr data))
                (list 'List (caddr data)))))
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
                   (drop-exact (vector-ref values 1) count))))
                ((data-list)
                 (exact-success
                  (exact-const-data-list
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
             (exact-const-array (vector-ref (car constants) 1)))
            error-outcomes))
       (else #f))))

  (define (evaluate-static-builtin builtin arguments)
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
                (else #f)))))))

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

  (define (field-from-value-list values)
    (sym-value-dynamic (smt-app "vhead" (list values))))
  (define (tail-from-value-list values)
    (sym-value-constant
     (sym-constant-list (smt-app "vtail" (list values)) length-unknown)))
  (define (field-from-data-list values)
    (sym-value-constant
     (sym-constant-data (smt-app "dhead" (list values)))))
  (define (tail-from-data-list values)
    (sym-value-constant
     (sym-constant-data-list (smt-app "dtail" (list values)))))

  (define (valid-fuel? fuel)
    (and (integer? fuel) (exact? fuel) (>= fuel 0)))

  ;;; ---- Fueled symbolic evaluator ---------------------------------------

  (define (symbolic-evaluate fuel environment term)
    (unless (valid-fuel? fuel)
      (assertion-violation 'symbolic-evaluate
                           "fuel must be a nonnegative exact integer" fuel))
    (if (= fuel 0)
        timeout-outcomes
        (let ((next (- fuel 1)))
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
                            ;; constants only when text and Flat decoding pick
                            ;; the same recursive Const constructors.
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
    (if (= fuel 0)
        timeout-outcomes
        (case (sym-value-tag function)
          ((lambda)
           (symbolic-evaluate (- fuel 1)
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
                        (vector-ref function 1) arguments)
                       (successful-outcomes
                        (sym-value-builtin
                         (vector-ref function 1) arguments rest)))))))
          (else error-outcomes))))

  (define (symbolic-force fuel value)
    (if (= fuel 0)
        timeout-outcomes
        (case (sym-value-tag value)
          ((delay)
           (symbolic-evaluate (- fuel 1)
                              (vector-ref value 2) (vector-ref value 1)))
          ((builtin)
           (let ((expected (vector-ref value 3)))
             (if (or (null? expected) (not (eq? (car expected) 'type)))
                 error-outcomes
                 (let ((rest (cdr expected)))
                   (if (null? rest)
                       (symbolic-evaluate-saturated-builtin
                        (vector-ref value 1) (vector-ref value 2))
                       (successful-outcomes
                        (sym-value-builtin
                         (vector-ref value 1) (vector-ref value 2) rest)))))))
          (else error-outcomes))))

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

  ;;; ---- Case evaluation -------------------------------------------------

  (define (covered-tag-expression enumerated tag)
    (smt-any
     (map (lambda (entry) (smt-eq tag (smt-int (car entry)))) enumerated)))

  (define (case-constructor fuel environment tag fields alternatives)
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
       (list (smt-not (covered-tag-expression enumerated tag))))))

  (define (case-bool fuel environment expression alternatives)
    (if (> (length alternatives) 2)
        error-outcomes
        (let* ((tag (smt-ite expression (smt-int 1) (smt-int 0)))
               (enumerated (enumerate-values alternatives))
               (branches
                (map (lambda (entry)
                       (cons (smt-eq tag (smt-int (car entry)))
                             (symbolic-evaluate fuel environment (cdr entry))))
                     enumerated)))
          (branch-outcomes
           branches
           (list (smt-not (covered-tag-expression enumerated tag)))))))

  (define (case-unit fuel environment alternatives)
    (if (> (length alternatives) 1)
        error-outcomes
        (let ((alternative (list-ref/option alternatives 0)))
          (if alternative
              (symbolic-evaluate fuel environment alternative)
              error-outcomes))))

  (define (case-integer fuel environment expression alternatives)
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
      (branch-outcomes branches (list (smt-not covered)))))

  (define (case-list fuel environment expression alternatives data?)
    (if (> (length alternatives) 2)
        error-outcomes
        (let* ((nil-name (if data? "DNil" "VNil"))
               (nil-alternative (list-ref/option alternatives 1))
               (cons-alternative (list-ref/option alternatives 0))
               (nil-branch
                (if nil-alternative
                    (list
                     (cons (smt-is-ctor nil-name expression)
                           (symbolic-evaluate fuel environment nil-alternative)))
                    '()))
               (cons-branch
                (if cons-alternative
                    (list
                     (cons
                      (smt-not (smt-is-ctor nil-name expression))
                      (bind-outcomes
                       (symbolic-evaluate fuel environment cons-alternative)
                       (lambda (alternative)
                         (symbolic-apply-list
                          fuel alternative
                          (if data?
                              (list (field-from-data-list expression)
                                    (tail-from-data-list expression))
                              (list (field-from-value-list expression)
                                    (tail-from-value-list expression))))))))
                    '()))
               (branches (append cons-branch nil-branch)))
          (branch-outcomes
           branches
           (list (smt-not (smt-any (map car branches))))))))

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

  (define (dynamic-case-branches fuel environment value alternatives)
    (let* ((enumerated (enumerate-values alternatives))
           (tag-covered
            (lambda (tag) (covered-tag-expression enumerated tag)))
           (bool-tag
            (smt-ite (smt-app "unVBool" (list value))
                     (smt-int 1) (smt-int 0)))
           (bool-branches
            (if (> (length alternatives) 2) '()
                (map (lambda (entry)
                       (cons
                        (smt-all
                         (list (smt-is-ctor "VBool" value)
                               (smt-eq bool-tag (smt-int (car entry)))))
                        (symbolic-evaluate fuel environment (cdr entry))))
                     enumerated)))
           (bool-error
            (if (> (length alternatives) 2)
                (smt-is-ctor "VBool" value)
                (smt-and (smt-is-ctor "VBool" value)
                         (smt-not (tag-covered bool-tag)))))
           (unit-alternative (list-ref/option alternatives 0))
           (unit-branches
            (if (or (> (length alternatives) 1) (not unit-alternative)) '()
                (list
                 (cons (smt-is-ctor "VUnit" value)
                       (symbolic-evaluate fuel environment unit-alternative)))))
           (unit-error
            (if (> (length alternatives) 1)
                (smt-is-ctor "VUnit" value)
                (smt-and (smt-is-ctor "VUnit" value)
                         (smt-not (smt-any (map car unit-branches))))))
           (integer-value (smt-app "unVInt" (list value)))
           (integer-branches
            (map
             (lambda (entry)
               (cons
                (smt-all
                 (list (smt-is-ctor "VInt" value)
                       (nonnegative-guard integer-value)
                       (smt-eq integer-value (smt-int (car entry)))))
                (symbolic-evaluate fuel environment (cdr entry))))
             enumerated))
           (integer-error
            (smt-and
             (smt-is-ctor "VInt" value)
             (smt-not
              (smt-and (nonnegative-guard integer-value)
                       (tag-covered integer-value)))))
           (value-list (smt-app "unVList" (list value)))
           (list-parts
            (dynamic-list-case-parts
             fuel environment value value-list alternatives #f))
           (data-list (smt-app "unVDataList" (list value)))
           (data-list-parts
            (dynamic-list-case-parts
             fuel environment value data-list alternatives #t))
           (pair-parts
            (dynamic-pair-case-parts fuel environment value alternatives #f))
           (pair-data-parts
            (dynamic-pair-case-parts fuel environment value alternatives #t))
           (constructor-tag (smt-app "vConstrTag" (list value)))
           (constructor-branches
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
                    fuel fuel alternative
                    (smt-app "vConstrFields" (list value)))))))
             enumerated))
           (constructor-error
            (smt-and (smt-is-ctor "VConstr" value)
                     (smt-not (tag-covered constructor-tag))))
           (unsupported-error
            (smt-any
             (map (lambda (name) (smt-is-ctor name value))
                  '("VBytes" "VString" "VData" "VPairDataList"
                    "VArray" "VG1" "VG2" "VMlResult"))))
           (branches
            (append bool-branches unit-branches integer-branches
                    (car list-parts) (car data-list-parts)
                    (car pair-parts) (car pair-data-parts)
                    constructor-branches))
           (errors
            (list bool-error unit-error integer-error
                  (cdr list-parts) (cdr data-list-parts)
                  (cdr pair-parts) (cdr pair-data-parts)
                  constructor-error unsupported-error)))
      (branch-outcomes branches errors)))

  ;; Return (branches . error-expression).
  (define (dynamic-list-case-parts fuel environment wrapped list-value
                                   alternatives data?)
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
                                (list (field-from-value-list list-value)
                                      (tail-from-value-list list-value))))))))
                      '()))
                 (branches (append cons-branch nil-branch)))
            (cons branches
                  (smt-and (smt-is-ctor wrapper-name wrapped)
                           (smt-not (smt-any (map car branches)))))))))

  (define (dynamic-pair-case-parts fuel environment value alternatives data?)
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
                                   (smt-app "vfst" (list value)))
                                  (sym-value-dynamic
                                   (smt-app "vsnd" (list value))))))))))))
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
                              alternatives))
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
                       alternatives #f))
           ((data-list)
            (case-list fuel environment (vector-ref constant 1)
                       alternatives #t))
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

  (define (symbolic-evaluate-saturated-builtin builtin arguments)
    (or (evaluate-static-builtin builtin arguments)
        (symbolic-evaluate-builtin builtin arguments)))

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
             (projected (project-bool condition)))
        (list
         (outcome-ok
          (smt-and (projection-guard projected)
                   (projection-value projected))
          then-value)
         (outcome-ok
          (smt-and (projection-guard projected)
                   (smt-not (projection-value projected)))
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

  (define (symbolic-lists name arguments)
    (cond
     ((and (string=? name "chooseList") (= (length arguments) 3))
      (let* ((cons-case (car arguments))
             (nil-case (cadr arguments))
             (values (caddr arguments))
             (data-list (project-data-list values))
             (constant-list (project-constant-list values))
             (data-branches
              (list
               (outcome-ok
                (smt-and (projection-guard data-list)
                         (smt-is-ctor "DNil" (projection-value data-list)))
                nil-case)
               (outcome-ok
                (smt-and (projection-guard data-list)
                         (smt-not
                          (smt-is-ctor "DNil" (projection-value data-list))))
                cons-case)))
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
         data-branches
         (constant-list-branches
          (known-symbolic-constant-list-length values)
          nil-outcome cons-outcome)
         (list
          (outcome-error
           (smt-not
            (smt-or (projection-guard data-list)
                    (projection-guard constant-list))))))))
     ((and (string=? name "mkCons") (= (length arguments) 2))
      (let* ((tail (car arguments)) (head (cadr arguments))
             (data-list (project-data-list tail))
             (head-data (project-data head))
             (constant-list (project-constant-list tail))
             (head-value (project-constant-value head))
             (data-ok
              (smt-and (projection-guard data-list)
                       (projection-guard head-data)))
             (constant-ok
              (smt-and (projection-guard constant-list)
                       (projection-guard head-value))))
        (list
         (outcome-ok
          data-ok
          (sym-value-constant
           (sym-constant-data-list
            (smt-app "DCons"
                     (list (projection-value head-data)
                           (projection-value data-list))))))
         (outcome-ok
          constant-ok
          (constant-list-cons-value (projection-value head-value) tail))
         (outcome-error (smt-not (smt-or data-ok constant-ok))))))
     ((and (member name '("headList" "tailList" "nullList"))
           (= (length arguments) 1))
      (let* ((values (car arguments))
             (data-list (project-data-list values))
             (constant-list (project-constant-list values))
             (data-nonempty
              (smt-and (projection-guard data-list)
                       (smt-not
                        (smt-is-ctor "DNil" (projection-value data-list)))))
             (constant-nonempty
              (smt-and (projection-guard constant-list)
                       (smt-not
                        (smt-is-ctor "VNil"
                                     (projection-value constant-list))))))
        (cond
         ((string=? name "headList")
          (list
           (outcome-ok
            data-nonempty
            (sym-value-constant
             (sym-constant-data
              (smt-app "dhead" (list (projection-value data-list))))))
           (outcome-ok
            constant-nonempty
            (sym-value-dynamic
             (smt-app "vhead" (list (projection-value constant-list)))))
           (outcome-error
            (smt-not (smt-or data-nonempty constant-nonempty)))))
         ((string=? name "tailList")
          (list
           (outcome-ok
            data-nonempty
            (sym-value-constant
             (sym-constant-data-list
              (smt-app "dtail" (list (projection-value data-list))))))
           (outcome-ok constant-nonempty (constant-list-tail-value values))
           (outcome-error
            (smt-not (smt-or data-nonempty constant-nonempty)))))
         (else
          (list
           (outcome-ok
            (projection-guard data-list)
            (sym-value-constant
             (sym-constant-bool
              (smt-is-ctor "DNil" (projection-value data-list)))))
           (outcome-ok
            (projection-guard constant-list)
            (sym-value-constant
             (sym-constant-bool
              (smt-is-ctor "VNil" (projection-value constant-list)))))
           (outcome-error
            (smt-not
             (smt-or (projection-guard data-list)
                     (projection-guard constant-list)))))))))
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
      (checked-constant
       (projection-map
        (lambda (pairs) (smt-app "DMap" (list pairs)))
        (project-pair-data-list (car arguments)))
       sym-constant-data))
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
                   (sym-value-constant
                    (sym-constant-pair-data
                     (smt-app "DI"
                              (list (smt-app "dataConstrTag" (list data))))
                     (smt-app "DList"
                              (list (smt-app "dataConstrFields"
                                             (list data)))))))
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
             (projected
              (projection-map3
               (lambda (bytes indices value)
                 (vector bytes indices value))
               (project-bytes bytes) (project-constant-list indices)
               (project-bool value))))
        (checked-continuation
         projected
         (lambda (values)
           (let* ((bytes-expression (vector-ref values 0))
                  (indices-expression (vector-ref values 1))
                  (value-expression (vector-ref values 2))
                  (defined
                   (smt-app "uplc_writeBits_defined"
                            (list bytes-expression indices-expression
                                  value-expression))))
             (list
              (outcome-ok
               defined
               (sym-value-constant
                (sym-constant-bytes
                 (smt-app "uplc_writeBits"
                          (list bytes-expression indices-expression
                                value-expression)))))
              (outcome-error (smt-not defined))))))))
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

  (define (symbolic-list-array-builtins name arguments)
    (cond
     ((and (string=? name "dropList") (= (length arguments) 2))
      (let* ((values (car arguments)) (count (cadr arguments))
             (constant-list
              (projection-map2
               (lambda (count values)
                 (smt-app "vlist_drop" (list count values)))
               (project-integer count) (project-constant-list values)))
             (data-list
              (projection-map2
               (lambda (count values)
                 (smt-app "dlist_drop" (list count values)))
               (project-integer count) (project-data-list values))))
        (list
         (outcome-ok
          (projection-guard constant-list)
          (sym-value-constant
           (sym-constant-list (projection-value constant-list)
                              length-unknown)))
         (outcome-ok
          (projection-guard data-list)
          (sym-value-constant
           (sym-constant-data-list (projection-value data-list))))
         (outcome-error
          (smt-not
           (smt-or (projection-guard constant-list)
                   (projection-guard data-list)))))))
     ((and (string=? name "indexArray") (= (length arguments) 2))
      (let* ((index (car arguments)) (array (cadr arguments))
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
                         (list index-expression array-expression))))
              (outcome-error (smt-not in-range))))))))
     ((and (string=? name "lengthOfArray") (= (length arguments) 1))
      (checked-constant
       (projection-map
        (lambda (values) (smt-app "vlist_length" (list values)))
        (project-array (car arguments)))
       sym-constant-integer))
     ((and (string=? name "listToArray") (= (length arguments) 1))
      (checked-constant
       (project-constant-list (car arguments)) sym-constant-array))
     (else #f)))

  (define unsupported-builtin-names
    '("sha2_256" "sha3_256" "blake2b_256"
      "verifyEd25519Signature" "serialiseData"
      "verifyEcdsaSecp256k1Signature" "verifySchnorrSecp256k1Signature"
      "keccak_256" "blake2b_224" "ripemd_160"
      "insertCoin" "lookupCoin" "unionValue" "valueContains"
      "valueData" "unValueData" "scaleValue"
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

  (define (symbolic-evaluate-builtin builtin arguments)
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
        (or (symbolic-list-array-builtins name arguments) error-outcomes))
       ((member name unsupported-builtin-names) timeout-outcomes)
       (else error-outcomes))))
)
