;;; Fixture-free, structurally bounded symbolic Plutus V3 ScriptContext.
;;;
;;; This is a deliberately small witness family, not the arbitrary-collection
;;; family in `(cip143 symbolic-context)`. Its constructor tags and collection
;;; cardinalities describe one protocol-shaped transfer family, while all 67
;;; integer/byte leaves are independent SMT declarations. No CBOR fixture is
;;; read and no fixture leaf value is retained.
(library (cip143 bounded-symbolic-context)
  (export bounded-symbolic-script-context-declarations
          bounded-symbolic-script-context-term
          bounded-symbolic-token-name-term)
  (import (chezscheme)
          (plutuss smt compiler)
          (plutuss smt syntax))

  ;; C = Data constructor, L = Data list, M = Data map, I/B = symbolic leaf.
  ;; Collection cardinalities are intentionally fixed so constructor and
  ;; decoder control flow remains structural during this feasibility run.
  (define context-shape
    '(C 0
       ((C 0
          ((L ((C 0
                  ((C 0 (B I))
                   (C 0
                      ((C 0 ((C 1 (B)) (C 0 ((C 0 ((C 0 (B))))))))
                       (M ((B (M ((B I)))) (B (M ((B I))))))
                       (C 0 ())
                       (C 1 ())))))))
           (L ((C 0
                  ((C 0 (B I))
                   (C 0
                      ((C 0 ((C 0 (B)) (C 1 ())))
                       (M ((B (M ((B I)))) (B (M ((B I))))))
                       (C 2 ((L (B (C 1 (B)) (C 1 (B)) (C 1 (B))))))
                       (C 1 ())))))
                (C 0
                   ((C 0 (B I))
                    (C 0
                       ((C 0 ((C 0 (B)) (C 1 ())))
                        (M ((B (M ((B I)))) (B (M ((B I))))))
                        (C 2 ((L (B B (C 1 (B)) (C 1 (B)) B))))
                        (C 1 ())))))))
           (L ((C 0
                  ((C 0 ((C 1 (B)) (C 0 ((C 0 ((C 0 (B))))))))
                   (M ((B (M ((B I)))) (B (M ((B I))))))
                   (C 0 ())
                   (C 1 ())))
                (C 0
                   ((C 0 ((C 0 (B)) (C 1 ())))
                    (M ())
                    (C 0 ())
                    (C 1 ())))))
           I
           (M ((B (M ((B I))))))
           (L ())
           (M (((C 1 (B)) I) ((C 1 (B)) I)))
           (C 0 ((C 0 ((C 0 ()) (C 1 ())))
                 (C 0 ((C 2 ()) (C 1 ())))))
           (L (B))
           (M (((C 1 ((C 0 (B I)))) (C 0 ()))
               ((C 0 (B)) (C 0 ()))
               ((C 2 ((C 1 (B))))
                (C 0 ((L (I)) (L (I)) (L ()) (L ((C 0 ()))) I)))))
           (M ())
           B
           (M ())
           (L ())
           (C 1 ())
           (C 1 ())))
        (C 0 ((L (I)) (L (I)) (L ()) (L ((C 0 ()))) I))
        (C 2 ((C 1 (B)))))))

  (define (leaf-name kind index)
    (string-append
     "bounded_ctx_" (if (eq? kind 'I) "integer_" "bytes_")
     (number->string index)))

  (define (shape-leaf-declarations)
    (let ((integer-index 0) (bytes-index 0) (result '()))
      (define (walk shape)
        (case (if (pair? shape) (car shape) shape)
          ((C) (for-each walk (caddr shape)))
          ((L) (for-each walk (cadr shape)))
          ((M)
           (for-each
            (lambda (entry)
              (walk (car entry))
              (walk (cadr entry)))
            (cadr shape)))
          ((I)
           (set! result
                 (cons
                  (symbolic-integer (leaf-name 'I integer-index))
                  result))
           (set! integer-index (+ integer-index 1)))
          ((B)
           (set! result
                 (cons
                  (symbolic-bytes (leaf-name 'B bytes-index))
                  result))
           (set! bytes-index (+ bytes-index 1)))
          (else
           (assertion-violation
            'bounded-symbolic-context "invalid context shape" shape))))
      (walk context-shape)
      (reverse result)))

  (define (shape-expression)
    (let ((integer-index 0) (bytes-index 0))
      (define dnil (smt-app "DNil" '()))
      (define dpnil (smt-app "DPNil" '()))
      (define (data-list values)
        (fold-right
         (lambda (value tail) (smt-app "DCons" (list value tail)))
         dnil values))
      (define (data-map entries)
        (fold-right
         (lambda (entry tail)
           (smt-app "DPCons" (list (car entry) (cadr entry) tail)))
         dpnil entries))
      (define (symbol kind index)
        (smt-sym (smt-sanitize (leaf-name kind index))))
      (define (walk shape)
        (case (if (pair? shape) (car shape) shape)
          ((C)
           (smt-app
            "DConstr"
            (list (smt-int (cadr shape))
                  (data-list (map walk (caddr shape))))))
          ((L) (smt-app "DList" (list (data-list (map walk (cadr shape))))))
          ((M)
           (smt-app
            "DMap"
            (list
             (data-map
              (map
               (lambda (entry) (list (walk (car entry)) (walk (cadr entry))))
               (cadr shape))))))
          ((I)
           (let ((result (smt-app "DI" (list (symbol 'I integer-index)))))
             (set! integer-index (+ integer-index 1))
             result))
          ((B)
           (let ((result (smt-app "DB" (list (symbol 'B bytes-index)))))
             (set! bytes-index (+ bytes-index 1))
             result))))
      (walk context-shape)))

  (define (bounded-symbolic-script-context-declarations)
    (let ((leaves (shape-leaf-declarations)))
      (append
       leaves
       (list
        (symbolic-data-shaped "bounded_script_context" (shape-expression))
        (symbolic-bytes "token_name")))))

  (define (context-parameter-index)
    (+ (length (shape-leaf-declarations)) 1))

  (define (bounded-symbolic-script-context-term)
    (smt-parameter (context-parameter-index)))

  (define (bounded-symbolic-token-name-term)
    (smt-parameter (+ (context-parameter-index) 1)))
)
