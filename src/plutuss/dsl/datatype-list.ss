#| dsl/datatype-list.ss - Data-backed datatypes encoded as Plutus Data lists.

This is a twin of (plutuss dsl datatype)'s Data implementation.  Constructors
encode as:

  List [I constructor-index, field1, field2, ...]

instead of:

  Constr constructor-index [field1, field2, ...]

The generated API mirrors define-plutus-type-Data, but is intentionally kept in
a separate library so both encodings can coexist in the same program:

  (define-plutus-type-DataList <name>
    (<constructor-name> <field-name> ...)
    ...)

This generates mk<constructor-name> and match<name>.
|#

(library (plutuss dsl datatype-list)
  (export define-plutus-type-DataList define-plutus-type-ListData)
  (import (chezscheme) (plutuss base) (plutuss dsl core))

(meta define (indexp f lst)
  (let loop ((rest-lst lst) (index 0))
    (cond
     ((null? rest-lst) #f)
     ((f (car rest-lst)) index)
     (else (loop (cdr rest-lst) (+ index 1))))))

(meta define (prefix-id prefix id)
  (datum->syntax id
                 (string->symbol
                  (string-append prefix
                                 (symbol->string (syntax->datum id))))))

(meta define (mkListDataMatchHandler ctors fields-list handler)
  (syntax-case handler ()
    [(ctor ((binder fieldname) ...) body)
     (let* ([ctor-idx (indexp (lambda (x)
                                (eq? (syntax->datum (car x))
                                     (syntax->datum #'ctor)))
                              ctors)]
            [_ (unless ctor-idx (syntax-error #'ctor "Unknown constructor:"))]
            [ctor-fields (cdr (list-ref ctors ctor-idx))]
            [bs
             (sort
              (lambda (x y) (< (cadr x) (cadr y)))
              (map
               (lambda (b f)
                 (let ([i (indexp (lambda (x)
                                    (eq? (syntax->datum x)
                                         (syntax->datum f)))
                                  ctor-fields)])
                   (unless i (syntax-error f "Try to match unknown field:"))
                   (list b i)))
               #'(binder ...) #'(fieldname ...)))]
            [h
             (let loop ([idx 0]
                        [lastBindIdx 0]
                        [lastBindTerm fields-list]
                        [bs bs]
                        [acc '()])
               (cond
                [(null? bs)
                 (with-syntax ([(binder ...)
                                (map car (reverse acc))]
                               [(corres ...)
                                (map cadr (reverse acc))])
                   #'(,(let ([binder corres] ...)
                         (uplc body))))]
                [(eq? (cadar bs) idx)
                 (let* ([current-term
                         (let loop ([n (- idx lastBindIdx)] [expr lastBindTerm])
                           (if (zero? n)
                               expr
                               (loop (- n 1)
                                     #`(case #,expr (lam x (lam xs xs))))))]
                        [new-bind-name (car (generate-temporaries #'(newBinds)))])
                   (cond
                    [(null? (cdr bs))
                     (loop
                      (+ idx 1) idx new-bind-name (cdr bs)
                      (cons
                       (list (caar bs)
                             #`(uplc (case #,current-term (lam x (lam xs x)))))
                       acc))]
                    [(= 0 idx)
                     (loop
                      (+ idx 1) idx current-term (cdr bs)
                      (cons
                       (list (caar bs)
                             #`(uplc (case #,current-term (lam x (lam xs x)))))
                       acc))]
                    [else
                     #`([(lam #,new-bind-name
                              #,@(loop
                                  (+ idx 1) idx new-bind-name (cdr bs)
                                  (cons
                                   (list
                                    (caar bs)
                                    #`(uplc (case #,new-bind-name
                                             (lam x (lam xs x)))))
                                   acc)))
                         #,current-term])]))]
                [else (loop (+ idx 1) lastBindIdx lastBindTerm bs acc)]))])
       #`(#,ctor-idx #,@h))]))

(define-syntax define-plutus-type-ListData
  (lambda (stx)
    (define (normalize ctor)
      (syntax-case ctor ()
        [name
         (identifier? #'name)
         #'(name)]
        [(name fields ...)
         #'(name fields ...)]))

    (define (constructorDef ctor i)
      (syntax-case ctor ()
        [(ctor-name fields ...)
         (with-syntax ([mk-name (prefix-id "mk" #'ctor-name)])
           (if (null? (syntax->list #'(fields ...)))
               #`(define-syntax mk-name
                   (lambda stx
                     (syntax-case stx ()
                       [_ #'(uplc (con data (List (I #,i))))]
                       [(_) #'(uplc (con data (List (I #,i))))])))
               (with-syntax
                   ([field-tail
                     (fold-right
                      (lambda (field acc)
                        #`[(force (builtin mkCons)) #,field #,acc])
                      #'(con (list data) ())
                      (syntax->list #'(fields ...)))])
                 (with-syntax
                     ([field-list
                       #`[(force (builtin mkCons))
                          (con data (I #,i))
                          field-tail]])
                   #`(define-syntax mk-name
                       (syntax-rules ()
                         [(_ fields ...)
                          (uplc [(builtin listData) field-list])]))))))]))

    (define (constructorDefs ctors)
      (let loop ([ctors ctors] [i 0])
        (if (null? ctors)
            '()
            (cons (constructorDef (car ctors) i)
                  (loop (cdr ctors) (+ i 1))))))

    (define (mkMatch match-name ctors)
      #`(define-syntax #,match-name
          (lambda (stx)
            (define ctors '(#,@(map (lambda (ctor) #`(#,@ctor)) ctors)))
            (syntax-case stx ()
              [(_ val handlers (... ...))
               (with-syntax ([(tag-data fields-list)
                              (generate-temporaries #'(tag-data fields-list))])
                 (let* ([expanded-handlers
                         (sort
                          (lambda (x y) (< (car x) (car y)))
                          (map (lambda (h)
                                 (mkListDataMatchHandler ctors #'fields-list h))
                               (syntax->list #'(handlers (... ...)))))]
                        [expanded-handlers-complete
                         (let loop ([is (iota (length ctors))]
                                    [hs expanded-handlers]
                                    [acc '()])
                           (cond
                            [(null? is) (reverse acc)]
                            [(and (pair? hs) (= (car is) (caar hs)))
                             (loop (cdr is) (cdr hs) (cons (cadar hs) acc))]
                            [else
                             (loop (cdr is) hs (cons #'(error) acc))]))])
                   #`(uplc (case [(builtin unListData) val]
                             (lam tag-data
                                  (lam fields-list
                                       (case [(builtin unIData) tag-data]
                                         #,@expanded-handlers-complete)))
                             (error)))))]))))

    (syntax-case stx ()
      [(_ name ctor ...)
       (with-syntax ([match-name (prefix-id "match" #'name)])
         (let* ([ctors (map normalize (syntax->list #'(ctor ...)))])
           #`(begin
               #,@(constructorDefs ctors)
               #,(mkMatch #'match-name ctors))))])))

(define-syntax define-plutus-type-DataList
  (syntax-rules ()
    [(_ name ctor ...)
     (define-plutus-type-ListData name ctor ...)]))

)  ; library (plutuss dsl datatype-list)
