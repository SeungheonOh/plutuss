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
   symbolic-data symbolic-value symbolic-constructor-tag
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
       (and (eq? (sym-value-tag value) 'constant)
            (eq? (sym-constant-tag (vector-ref value 1)) 'data)
            (eq? (smt-expr-tag (vector-ref (vector-ref value 1) 1)) 'sym)
            (string=? (vector-ref (vector-ref (vector-ref value 1) 1) 1) name)
            (list (smt-app "data_valid" (list (smt-sym name))))))
      ((val)
       (and (eq? (sym-value-tag value) 'dynamic)
            (eq? (smt-expr-tag (vector-ref value 1)) 'sym)
            (string=? (vector-ref (vector-ref value 1) 1) name)
            (list (smt-app "val_valid" (list (smt-sym name))))))
      (else #f)))

  (define (declarations->environment declarations)
    (map symbolic-declaration-value declarations))

  (define (declaration-commands declarations)
    (map (lambda (declaration)
           (smt-declare-const (symbolic-declaration-name declaration)
                              (symbolic-declaration-sort declaration)))
         declarations))

  (define (declaration-assumption-commands declarations)
    (let loop-declarations ((remaining declarations) (commands '()))
      (if (null? remaining)
          (reverse commands)
          (loop-declarations
           (cdr remaining)
           (fold-left
            (lambda (result expression) (cons (smt-assert expression) result))
            commands
            (symbolic-declaration-assumptions (car remaining))))))))
