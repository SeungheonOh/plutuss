;;; (plutuss dsl core) -- FFI-free UPLC AST construction syntax.
;;;
;;; The runtime DSL facade installs a builtin descriptor resolver.  Compiler-only
;;; clients can use the default symbolic names without loading the native builtin
;;; implementation.
(library (plutuss dsl core)
  (export uplc uplc-program hex ->bytes define-uplc-syntax
          %define-uplc-transformer
          set-uplc-builtin-resolver!
          lam con builtin constr I B List Map Constr
          integer bytestring bool unit data pair)
  (import (chezscheme) (plutuss base))

  (define-syntax lam (syntax-rules ()))
  (define-syntax con (syntax-rules ()))
  (define-syntax builtin (syntax-rules ()))
  (define-syntax constr (syntax-rules ()))
  (define-syntax I (syntax-rules ()))
  (define-syntax B (syntax-rules ()))
  (define-syntax List (syntax-rules ()))
  (define-syntax Map (syntax-rules ()))
  (define-syntax Constr (syntax-rules ()))
  (define-syntax integer (syntax-rules ()))
  (define-syntax bytestring (syntax-rules ()))
  (define-syntax bool (syntax-rules ()))
  (define-syntax unit (syntax-rules ()))
  (define-syntax data (syntax-rules ()))
  (define-syntax pair (syntax-rules ()))

  (define hex hex->bytevector)

  (define (->bytes v)
    (cond ((string? v) (hex->bytevector v))
          ((bytevector? v) v)
          ((list? v) (apply bytevector v))
          (else (error 'uplc "bytestring expects a hex string or bytevector" v))))

  (define builtin-resolver (lambda (name) name))
  (define (set-uplc-builtin-resolver! resolver)
    (set! builtin-resolver resolver))
  (define (dsl-builtin name) (builtin-resolver name))

  (define-syntax uplc-type (syntax-rules () ((_ t) (quote t))))

  (define-syntax unq
    (syntax-rules (unquote)
      ((_ (unquote e)) e)
      ((_ e) e)))

  (define-syntax uplc-list
    (syntax-rules (unquote-splicing)
      ((_ ()) '())
      ((_ ((unquote-splicing e) . rest)) (append e (uplc-list rest)))
      ((_ (t . rest)) (cons (uplc t) (uplc-list rest)))))

  (define-syntax uplc-app
    (syntax-rules (unquote-splicing)
      ((_ acc ()) acc)
      ((_ acc ((unquote-splicing e) . rest))
       (uplc-app (fold-left (lambda (f a) (vector 'app f a)) acc e) rest))
      ((_ acc (a . rest)) (uplc-app (vector 'app acc (uplc a)) rest))))

  (define-syntax uplc-unquote-splicing-outside-list (syntax-rules ()))

  (define-syntax %uplc-keyword (syntax-rules ()))

  (define-syntax uplc-app-or-macro
    (lambda (stx)
      (lambda (lookup)
        (syntax-case stx ()
          ((_ f a ...) (and (identifier? #'f) (lookup #'f #'%uplc-keyword))
           #'(f a ...))
          ((_ f a ...)
           #'(uplc-app (uplc f) (a ...)))))))

  (define-syntax up-data
    (syntax-rules (I B List Map Constr unquote)
      ((_ (unquote e))   e)
      ((_ (I n))         (list 'I (unq n)))
      ((_ (B bv))        (list 'B (->bytes (unq bv))))
      ((_ (List d ...))  (list 'List (up-data-list (d ...))))
      ((_ (Map e ...))   (list 'Map (up-data-map (e ...))))
      ((_ (Constr t d ...)) (list 'Constr (unq t) (up-data-list (d ...))))
      ((_ e)             e)))

  (define-syntax up-data-list
    (syntax-rules (unquote-splicing)
      ((_ ()) '())
      ((_ ((unquote-splicing e) . rest)) (append e (up-data-list rest)))
      ((_ (d . rest)) (cons (up-data d) (up-data-list rest)))))

  (define-syntax up-data-map
    (syntax-rules (unquote-splicing)
      ((_ ()) '())
      ((_ ((unquote-splicing e) . rest)) (append e (up-data-map rest)))
      ((_ ((k v) . rest)) (cons (cons (up-data k) (up-data v)) (up-data-map rest)))))

  (define-syntax up-cval
    (syntax-rules (integer bytestring string bool unit data list pair unquote)
      ((_ t (unquote e)) e)
      ((_ integer v)    v)
      ((_ bytestring v) (->bytes v))
      ((_ string v)     v)
      ((_ bool v)       v)
      ((_ unit v)       '())
      ((_ data v)       (up-data v))
      ((_ (list t) (e ...)) (up-cval-list t (e ...)))
      ((_ (pair a b) (x y))
       (cons (up-cval a x) (up-cval b y)))
      ((_ (pair a b) (x . y))
       (cons (up-cval a x) (up-cval b y)))))

  (define-syntax up-cval-list
    (syntax-rules (unquote-splicing)
      ((_ t ()) '())
      ((_ t ((unquote-splicing e) . rest)) (append e (up-cval-list t rest)))
      ((_ t (x . rest)) (cons (up-cval t x) (up-cval-list t rest)))))

  (define-syntax uplc
    (syntax-rules (lam delay force con builtin error constr case
                   unquote unquote-splicing)
      ((_ (unquote e))      e)
      ((_ (unquote-splicing e)) (uplc-unquote-splicing-outside-list))
      ((_ (lam (unquote x) body)) (vector 'lam x (uplc body)))
      ((_ (lam x body))     (vector 'lam (symbol->string 'x) (uplc body)))
      ((_ (delay t))        (vector 'delay (uplc t)))
      ((_ (force t))        (vector 'force (uplc t)))
      ((_ (con type val))   (vector 'con (cons (uplc-type type) (up-cval type val))))
      ((_ (builtin name))   (vector 'builtin (dsl-builtin 'name)))
      ((_ (error))          (vector 'uerror))
      ((_ (constr tag f ...)) (vector 'constr (unq tag) (uplc-list (f ...))))
      ((_ (case s b ...))   (vector 'case (uplc s) (uplc-list (b ...))))
      ((_ (f))              (uplc f))
      ((_ (f a as ...))     (uplc-app-or-macro f a as ...))
      ((_ x)                (vector 'var (symbol->string 'x)))))

  (define-syntax define-uplc-syntax
    (syntax-rules ()
      ((_ (name . pat) template)
       (begin
         (define-syntax name (syntax-rules () ((_ . pat) (uplc template))))
         (define-property name %uplc-keyword #t)))))

  (define-syntax %define-uplc-transformer
    (syntax-rules ()
      ((_ name transformer)
       (begin
         (define-syntax name transformer)
         (define-property name %uplc-keyword #t)))))

  (define-syntax uplc-program
    (syntax-rules ()
      ((_ (maj min pat) term) (vector 'program (vector maj min pat) (uplc term))))))
