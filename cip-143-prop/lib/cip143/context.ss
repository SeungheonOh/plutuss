;;; ScriptContext fixture inspection and symbolic UPLC reconstruction.
(library (cip143 context)
  (export read-cbor-hex-data
          find-asset-quantity-paths data-ref-path data->uplc-template
          path-under-context-tx-info-field?
          data-path->string)
  (import (chezscheme)
          (plutuss base)
          (plutuss builtins)
          (plutuss cbor))

  (define (read-cbor-hex-data path)
    (let ((text (call-with-input-file path get-string-all)))
      (cbor-decode
       (hex->bytevector
        (list->string
         (filter (lambda (character) (not (char-whitespace? character)))
                 (string->list text)))))))

  (define (bytes=? left right)
    (and (= (bytevector-length left) (bytevector-length right))
         (let loop ((index 0))
           (or (= index (bytevector-length left))
               (and (= (bytevector-u8-ref left index)
                       (bytevector-u8-ref right index))
                    (loop (+ index 1)))))))

  (define (b-data=? datum expected)
    (and (pair? datum) (eq? (car datum) 'B)
         (bytevector? (cadr datum))
         (bytes=? (cadr datum) expected)))

  ;; Paths contain selectors `(field N)`, `(item N)`, `(map-key N)`, and
  ;; `(map-value N)`.  They are stable over the decoded Plutus Data tree and
  ;; also drive the minimal symbolic reconstruction below.
  (define (find-asset-quantity-paths datum currency-symbol token-name)
    (let ((result '()))
      (define (walk current path)
        (case (car current)
          ((Constr)
           (let loop ((fields (caddr current)) (index 0))
             (unless (null? fields)
               (walk (car fields)
                     (append path (list (list 'field index))))
               (loop (cdr fields) (+ index 1)))))
          ((List)
           (let loop ((items (cadr current)) (index 0))
             (unless (null? items)
               (walk (car items)
                     (append path (list (list 'item index))))
               (loop (cdr items) (+ index 1)))))
          ((Map)
           (let loop ((pairs (cadr current)) (index 0))
             (unless (null? pairs)
               (let ((key (caar pairs)) (value (cdar pairs)))
                 (when (and (b-data=? key currency-symbol)
                            (pair? value) (eq? (car value) 'Map))
                   (let inner ((coins (cadr value)) (coin-index 0))
                     (unless (null? coins)
                       (let ((coin-key (caar coins))
                             (quantity (cdar coins)))
                         (when (and (b-data=? coin-key token-name)
                                    (pair? quantity)
                                    (eq? (car quantity) 'I))
                           (set! result
                                 (cons
                                  (append
                                   path
                                   (list (list 'map-value index)
                                         (list 'map-value coin-index)))
                                  result)))
                         (inner (cdr coins) (+ coin-index 1))))))
                 (walk key
                       (append path (list (list 'map-key index))))
                 (walk value
                       (append path (list (list 'map-value index)))))
               (loop (cdr pairs) (+ index 1)))))
          ((I B) (void))
          (else (error 'find-asset-quantity-paths
                       "invalid Plutus Data" current))))
      (walk datum '())
      (reverse result)))

  (define (indexed-ref values index who)
    (if (and (integer? index) (>= index 0) (< index (length values)))
        (list-ref values index)
        (error who "Data path index is out of range" index)))

  (define (data-ref-path datum path)
    (let loop ((current datum) (remaining path))
      (if (null? remaining)
          current
          (let* ((selector (car remaining))
                 (kind (car selector))
                 (index (cadr selector)))
            (loop
             (case kind
               ((field)
                (unless (eq? (car current) 'Constr)
                  (error 'data-ref-path "expected constructor" current))
                (indexed-ref (caddr current) index 'data-ref-path))
               ((item)
                (unless (eq? (car current) 'List)
                  (error 'data-ref-path "expected list" current))
                (indexed-ref (cadr current) index 'data-ref-path))
               ((map-key map-value)
                (unless (eq? (car current) 'Map)
                  (error 'data-ref-path "expected map" current))
                ((if (eq? kind 'map-key) car cdr)
                 (indexed-ref (cadr current) index 'data-ref-path)))
               (else (error 'data-ref-path "invalid selector" selector)))
             (cdr remaining))))))

  (define (path-prefix? prefix path)
    (cond ((null? prefix) #t)
          ((null? path) #f)
          ((equal? (car prefix) (car path))
           (path-prefix? (cdr prefix) (cdr path)))
          (else #f)))

  (define (path-under-context-tx-info-field? path field-index)
    (path-prefix? (list (list 'field 0) (list 'field field-index)) path))

  (define (data-path->string path)
    (apply string-append
           (map (lambda (selector)
                  (format "/~a[~a]" (car selector) (cadr selector)))
                path)))

  (define (var name) (vector 'var name))
  (define (app function argument) (vector 'app function argument))
  (define (force-term term) (vector 'force term))
  (define (constant type value) (vector 'con (cons type value)))
  (define (apply-all function arguments)
    (fold-left app function arguments))
  (define (force-n count term)
    (if (= count 0) term (force-n (- count 1) (force-term term))))
  (define (builtin-call name arguments)
    (let ((descriptor (builtin-lookup name)))
      (unless descriptor (error 'data->uplc-template "unknown builtin" name))
      (apply-all
       (force-n (bdesc-forces descriptor) (vector 'builtin descriptor))
       arguments)))
  (define unit-term (constant 'unit '()))
  (define (nil-data) (builtin-call "mkNilData" (list unit-term)))
  (define (nil-pair-data)
    (builtin-call "mkNilPairData" (list unit-term)))
  (define (cons-term head tail)
    (builtin-call "mkCons" (list head tail)))
  (define (data-list terms)
    (fold-right cons-term (nil-data) terms))
  (define (pair-data-list pairs)
    (fold-right
     (lambda (pair tail)
       (cons-term
        (builtin-call "mkPairData" (list (car pair) (cdr pair))) tail))
     (nil-pair-data) pairs))

  ;; REPLACEMENTS is an association list from a complete Data path to a UPLC
  ;; Integer term.  Every untouched subtree stays one Data constant, so even a
  ;; large ScriptContext only reconstructs the ancestors of symbolic coins.
  (define (data->uplc-template datum replacements)
    (define (affected? path)
      (exists (lambda (replacement) (path-prefix? path (car replacement)))
              replacements))
    (define (exact-replacement path)
      (find (lambda (replacement) (equal? path (car replacement)))
            replacements))
    (define (rebuild current path)
      (let ((replacement (exact-replacement path)))
        (cond
          (replacement
           (builtin-call "iData" (list (cdr replacement))))
          ((not (affected? path)) (constant 'data current))
          (else
           (case (car current)
             ((Constr)
              (builtin-call
               "constrData"
               (list
                (constant 'integer (cadr current))
                (data-list
                 (let loop ((fields (caddr current)) (index 0))
                   (if (null? fields)
                       '()
                       (cons
                        (rebuild
                         (car fields)
                         (append path (list (list 'field index))))
                        (loop (cdr fields) (+ index 1)))))))))
             ((List)
              (builtin-call
               "listData"
               (list
                (data-list
                 (let loop ((items (cadr current)) (index 0))
                   (if (null? items)
                       '()
                       (cons
                        (rebuild
                         (car items)
                         (append path (list (list 'item index))))
                        (loop (cdr items) (+ index 1)))))))))
             ((Map)
              (builtin-call
               "mapData"
               (list
                (pair-data-list
                 (let loop ((pairs (cadr current)) (index 0))
                   (if (null? pairs)
                       '()
                       (cons
                        (cons
                         (rebuild
                          (caar pairs)
                          (append path (list (list 'map-key index))))
                         (rebuild
                          (cdar pairs)
                          (append path (list (list 'map-value index)))))
                        (loop (cdr pairs) (+ index 1)))))))))
             ((I B)
              (error 'data->uplc-template
                     "affected scalar lacks an exact replacement" path))
             (else (error 'data->uplc-template
                          "invalid Plutus Data" current)))))))
    (for-each
     (lambda (replacement)
       (let ((leaf (data-ref-path datum (car replacement))))
         (unless (and (pair? leaf) (eq? (car leaf) 'I))
           (error 'data->uplc-template
                  "replacement path must select an integer Data leaf"
                  (car replacement) leaf))))
     replacements)
    (rebuild datum '())))
