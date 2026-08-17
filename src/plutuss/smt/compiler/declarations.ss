;;; First-order symbolic input declarations.
;;;
;;; Declarations are proof-free runtime records.  The checked public compiler
;;; revalidates the relationship between name, sort, symbolic value, and every
;;; mandatory decoding assumption before emitting SMT-LIB.
(library (plutuss smt compiler declarations)
  (export
   make-symbolic-declaration symbolic-declaration?
   symbolic-declaration-name symbolic-declaration-sort
   symbolic-declaration-value symbolic-declaration-assumptions
   symbolic-declaration-with-assumptions
   symbolic-integer symbolic-boolean symbolic-bytes symbolic-string
   symbolic-data symbolic-arbitrary-data symbolic-data-shaped symbolic-data-list
   symbolic-bounded-bytes symbolic-bounded-data symbolic-bounded-data-list
   symbolic-data-composed
   symbolic-data-pair-list
   symbolic-value symbolic-constructor-tag
   declaration-semantic-sort
   required-declaration-assumptions
   declarations->environment declaration-commands declaration-assumption-commands)
  (import (chezscheme)
          (plutuss smt syntax)
          (plutuss smt compiler value))

  (define-record-type
    (symbolic-declaration make-symbolic-declaration symbolic-declaration?)
    (fields
     (immutable name symbolic-declaration-name)
     (immutable sort symbolic-declaration-sort)
     (immutable value symbolic-declaration-value)
     (immutable assumptions symbolic-declaration-assumptions)))

  ;; Some checked declaration kinds carry a static validation domain while
  ;; still rendering as an ordinary SMT sort.  The metadata is deliberately
  ;; part of the declaration sort so the checked boundary can reconstruct the
  ;; exact mandatory guard instead of trusting caller-provided assumptions.
  (define (bounded-sort? sort tag length)
    (and (vector? sort)
         (= (vector-length sort) length)
         (eq? (vector-ref sort 0) tag)))

  (define (static-bound? value)
    (and (integer? value) (exact? value) (>= value 0)))

  (define (declaration-semantic-sort sort)
    (cond
     ((bounded-sort? sort 'bounded-bytes 2) 'bytes)
     ((bounded-sort? sort 'bounded-data 3) 'data)
     ((bounded-sort? sort 'bounded-data-list 4) 'data-list)
     ((eq? sort 'composed-data) 'data)
     ((eq? sort 'arbitrary-data) 'data)
     (else sort)))

  (define (symbolic-declaration-with-assumptions declaration extra)
    (make-symbolic-declaration
     (symbolic-declaration-name declaration)
     (symbolic-declaration-sort declaration)
     (symbolic-declaration-value declaration)
     (append (symbolic-declaration-assumptions declaration) extra)))

  (define (symbolic-integer external-name)
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'int
       (sym-value-constant (sym-constant-integer (smt-sym name)))
       '())))

  (define (symbolic-boolean external-name)
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'bool
       (sym-value-constant (sym-constant-bool (smt-sym name)))
       '())))

  (define (symbolic-bytes external-name)
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'bytes
       (sym-value-constant (sym-constant-bytes (smt-sym name)))
       (list (smt-app "bytes_valid" (list (smt-sym name)))))))

  (define (symbolic-string external-name)
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'string
       (sym-value-constant (sym-constant-string (smt-sym name)))
       (list (smt-app "ustring_valid" (list (smt-sym name)))))))

  (define (symbolic-data external-name)
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'data
       (sym-value-constant (sym-constant-data (smt-sym name)))
       (list (smt-app "data_valid" (list (smt-sym name)))))))

  ;; Deliberately over-approximated SMT Data.  Unlike `symbolic-data`, this
  ;; declaration carries no recursive validity or byte-range assumption.  It
  ;; is useful when the UPLC program itself is the parser/shape checker and a
  ;; caller explicitly wants malformed encodings included in the search.
  (define (symbolic-arbitrary-data external-name)
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'arbitrary-data
       (sym-value-constant (sym-constant-data (smt-sym name)))
       '())))

  ;; Declare a Data input whose outer/schema shape is known to the compiler
  ;; while all leaves referenced by EXPRESSION remain symbolic declarations.
  ;; The checked input gate accepts this only with the exact equality and
  ;; recursive validity assumptions generated here.
  (define (symbolic-data-shaped external-name expression)
    (unless (smt-expr? expression)
      (assertion-violation
       'symbolic-data-shaped "expected an SMT Data expression" expression))
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'data
       (sym-value-constant (sym-constant-data expression))
       (list
        (smt-eq (smt-sym name) expression)
        (smt-app "data_valid" (list expression))))))

  (define (symbolic-data-list external-name)
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'data-list
       (sym-value-constant (sym-constant-data-list (smt-sym name)))
       (list (smt-app "dlist_valid" (list (smt-sym name)))))))

  ;; These declarations use explicit, host-selected bounds.  Their guards are
  ;; separate from CEK fuel and reject a non-empty sequence when their static
  ;; fuel is exhausted.
  (define (symbolic-bounded-bytes external-name maximum)
    (unless (static-bound? maximum)
      (assertion-violation
       'symbolic-bounded-bytes "maximum must be a nonnegative exact integer"
       maximum))
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name (immutable-vector 'bounded-bytes maximum)
       (sym-value-constant (sym-constant-bytes (smt-sym name)))
       (list
        (smt-app "bytes_valid_bounded"
                 (list (smt-sym name) (smt-int maximum)))))))

  (define (symbolic-bounded-data external-name depth width)
    (unless (and (static-bound? depth) (static-bound? width))
      (assertion-violation
       'symbolic-bounded-data
       "depth and width must be nonnegative exact integers" depth width))
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name (immutable-vector 'bounded-data depth width)
       (sym-value-constant (sym-constant-data (smt-sym name)))
       (list
        (smt-app "data_bounded"
                 (list (smt-sym name) (smt-int depth) (smt-int width)))))))

  (define (symbolic-bounded-data-list external-name depth width maximum)
    (unless (and (static-bound? depth) (static-bound? width)
                 (static-bound? maximum))
      (assertion-violation
       'symbolic-bounded-data-list
       "depth, width, and maximum must be nonnegative exact integers"
       depth width maximum))
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name (immutable-vector 'bounded-data-list depth width maximum)
       (sym-value-constant (sym-constant-data-list (smt-sym name)))
       (list
        (smt-app "dlist_bounded"
                 (list (smt-sym name) (smt-int depth) (smt-int width)
                       (smt-int maximum)))))))

  ;; A composed Data value is assembled only from checked declarations and
  ;; Data constructors.  The production validator proves this restricted
  ;; expression shape compositionally, allowing the outer equality to avoid a
  ;; second recursive data_valid traversal.
  (define (symbolic-data-composed external-name expression)
    (unless (smt-expr? expression)
      (assertion-violation
       'symbolic-data-composed "expected an SMT Data expression" expression))
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'composed-data
       (sym-value-constant (sym-constant-data expression))
       (list (smt-eq (smt-sym name) expression)))))

  (define (symbolic-data-pair-list external-name)
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'data-pair-list
       (sym-value-constant (sym-constant-pair-data-list (smt-sym name)))
       (list (smt-app "dplist_valid" (list (smt-sym name)))))))

  (define (symbolic-value external-name)
    (let ((name (smt-sanitize external-name)))
      (make-symbolic-declaration
       name 'val (sym-value-dynamic (smt-sym name))
       (list (smt-app "val_valid" (list (smt-sym name)))))))

  (define symbolic-constructor-tag
    (case-lambda
      ((external-name) (symbolic-constructor-tag external-name '()))
      ((external-name fields)
       (let ((name (smt-sanitize external-name)))
         (make-symbolic-declaration
          name 'int
          (sym-value-constructor (smt-sym name) fields)
          (list (smt-ge (smt-sym name) (smt-int 0))))))))

  ;; Return #f for any shape outside the exact production declaration schema.
  (define (required-declaration-assumptions name sort value)
    (cond
     ((bounded-sort? sort 'bounded-bytes 2)
      (let ((maximum (vector-ref sort 1)))
        (and
         (static-bound? maximum)
         (eq? (sym-value-tag value) 'constant)
         (eq? (sym-constant-tag (vector-ref value 1)) 'bytes)
         (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name))
         (list
          (smt-app "bytes_valid_bounded"
                   (list (smt-sym name) (smt-int maximum)))))))
     ((bounded-sort? sort 'bounded-data 3)
      (let ((depth (vector-ref sort 1)) (width (vector-ref sort 2)))
        (and
         (static-bound? depth) (static-bound? width)
         (eq? (sym-value-tag value) 'constant)
         (eq? (sym-constant-tag (vector-ref value 1)) 'data)
         (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name))
         (list
          (smt-app "data_bounded"
                   (list (smt-sym name) (smt-int depth) (smt-int width)))))))
     ((bounded-sort? sort 'bounded-data-list 4)
      (let ((depth (vector-ref sort 1))
            (width (vector-ref sort 2))
            (maximum (vector-ref sort 3)))
        (and
         (static-bound? depth) (static-bound? width)
         (static-bound? maximum)
         (eq? (sym-value-tag value) 'constant)
         (eq? (sym-constant-tag (vector-ref value 1)) 'data-list)
         (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name))
         (list
          (smt-app "dlist_bounded"
                   (list (smt-sym name) (smt-int depth) (smt-int width)
                         (smt-int maximum)))))))
     ((eq? sort 'composed-data)
      (and
       (eq? (sym-value-tag value) 'constant)
       (eq? (sym-constant-tag (vector-ref value 1)) 'data)
       (let ((expression (vector-ref (vector-ref value 1) 1)))
         (and (not (equal? expression (smt-sym name)))
              (list (smt-eq (smt-sym name) expression))))))
     ((eq? sort 'arbitrary-data)
      (and
       (eq? (sym-value-tag value) 'constant)
       (eq? (sym-constant-tag (vector-ref value 1)) 'data)
       (equal? (vector-ref (vector-ref value 1) 1) (smt-sym name))
       '()))
     (else
      (case sort
      ((int)
       (cond
        ((and (eq? (sym-value-tag value) 'constant)
              (eq? (sym-constant-tag (vector-ref value 1)) 'integer)
              (eq? (smt-expr-tag (vector-ref (vector-ref value 1) 1)) 'sym)
              (string=? (vector-ref (vector-ref (vector-ref value 1) 1) 1)
                        name))
         '())
        ((and (eq? (sym-value-tag value) 'constructor)
              (eq? (smt-expr-tag (vector-ref value 1)) 'sym)
              (string=? (vector-ref (vector-ref value 1) 1) name))
         (list (smt-ge (smt-sym name) (smt-int 0))))
        (else #f)))
      ((bool)
       (and (eq? (sym-value-tag value) 'constant)
            (eq? (sym-constant-tag (vector-ref value 1)) 'bool)
            (eq? (smt-expr-tag (vector-ref (vector-ref value 1) 1)) 'sym)
            (string=? (vector-ref (vector-ref (vector-ref value 1) 1) 1) name)
            '()))
      ((bytes)
       (and (eq? (sym-value-tag value) 'constant)
            (eq? (sym-constant-tag (vector-ref value 1)) 'bytes)
            (eq? (smt-expr-tag (vector-ref (vector-ref value 1) 1)) 'sym)
            (string=? (vector-ref (vector-ref (vector-ref value 1) 1) 1) name)
            (list (smt-app "bytes_valid" (list (smt-sym name))))))
      ((string)
       (and (eq? (sym-value-tag value) 'constant)
            (eq? (sym-constant-tag (vector-ref value 1)) 'string)
            (eq? (smt-expr-tag (vector-ref (vector-ref value 1) 1)) 'sym)
            (string=? (vector-ref (vector-ref (vector-ref value 1) 1) 1) name)
            (list (smt-app "ustring_valid" (list (smt-sym name))))))
      ((data)
       (and
        (eq? (sym-value-tag value) 'constant)
        (eq? (sym-constant-tag (vector-ref value 1)) 'data)
        (let ((expression (vector-ref (vector-ref value 1) 1)))
          (if (and (eq? (smt-expr-tag expression) 'sym)
                   (string=? (vector-ref expression 1) name))
              (list (smt-app "data_valid" (list (smt-sym name))))
              (list
               (smt-eq (smt-sym name) expression)
               (smt-app "data_valid" (list expression)))))))
      ((data-list)
       (and (eq? (sym-value-tag value) 'constant)
            (eq? (sym-constant-tag (vector-ref value 1)) 'data-list)
            (eq? (smt-expr-tag (vector-ref (vector-ref value 1) 1)) 'sym)
            (string=? (vector-ref (vector-ref (vector-ref value 1) 1) 1)
                      name)
            (list (smt-app "dlist_valid" (list (smt-sym name))))))
      ((data-pair-list)
       (and (eq? (sym-value-tag value) 'constant)
            (eq? (sym-constant-tag (vector-ref value 1)) 'pair-data-list)
            (eq? (smt-expr-tag (vector-ref (vector-ref value 1) 1)) 'sym)
            (string=? (vector-ref (vector-ref (vector-ref value 1) 1) 1)
                      name)
            (list (smt-app "dplist_valid" (list (smt-sym name))))))
      ((val)
       (and (eq? (sym-value-tag value) 'dynamic)
            (eq? (smt-expr-tag (vector-ref value 1)) 'sym)
            (string=? (vector-ref (vector-ref value 1) 1) name)
            (list (smt-app "val_valid" (list (smt-sym name))))))
       (else #f)))))

  (define (declarations->environment declarations)
    (map symbolic-declaration-value declarations))

  (define (declaration-commands declarations)
    (map (lambda (declaration)
           (smt-declare-const (symbolic-declaration-name declaration)
                              (declaration-semantic-sort
                               (symbolic-declaration-sort declaration))))
         declarations))

  (define (declaration-assumption-commands declarations)
    (let loop-declarations ((remaining declarations) (commands '()))
      (if (null? remaining)
          (reverse commands)
          (loop-declarations
           (cdr remaining)
           (fold-left
            (lambda (result expression)
              ;; Callers often assemble optional declaration refinements with
              ;; `smt-true`.  They remain part of the checked declaration
              ;; record, but emitting `(assert true)` only adds a command for
              ;; Z3 to parse and immediately discard.
              (if (smt-true? expression)
                  result
                  (cons (smt-assert expression) result)))
            commands
            (symbolic-declaration-assumptions (car remaining))))))))
