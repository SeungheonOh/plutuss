;;; Small ground check for linked-list policy discovery and quantity lookup.
(import (chezscheme) (plutuss) (cip143 predicate))

(define policy (make-bytevector 28 #x1b))
(define token-name-bytes (bytevector #x30 #x63))
(define token-name (vector 'con (cons 'bytestring token-name-bytes)))
(define (value quantity)
  (list 'Map
        (list (cons (list 'B policy)
                    (list 'Map
                          (list (cons (list 'B token-name-bytes)
                                      (list 'I quantity))))))))
(define (tx-out quantity)
  (list 'Constr 0
        (list (list 'I 0) (value quantity)
              (list 'Constr 0 '()) (list 'Constr 1 '()))))
(define tx-input
  (list 'Constr 0 (list (list 'I 0) (tx-out 1))))
(define directory-node
  (list 'List
        (list (list 'B policy)
              (list 'B (make-bytevector 28 #xff))
              (list 'Constr 0 (list (list 'B (make-bytevector 28 #x15))))
              (list 'Constr 0 (list (list 'B (make-bytevector 28 #x14))))
              (list 'B (bytevector)))))
(define directory-output
  (list 'Constr 0
        (list (list 'I 0) (value 0)
              (list 'Constr 2 (list directory-node))
              (list 'Constr 1 '()))))
(define directory-reference-input
  (list 'Constr 0 (list (list 'I 0) directory-output)))
(define tx-info
  (list 'Constr 0
        (list (list 'List (list tx-input))
              (list 'List (list directory-reference-input))
              (list 'List (list (tx-out 2)))
              (list 'I 0)
              (value 1))))
(define transfer-redeemer
  (list 'Constr 0
        (list (list 'List (list (list 'I 0)))
              (list 'List '()) (list 'List '()) (list 'List '())
              (list 'I 0))))
(define context
  (vector 'con
          (cons 'data (list 'Constr 0 (list tx-info transfer-redeemer)))))
(define predicate
  (programmable-token-violation-predicate context token-name))

(define (free-variables root)
  (let ((result '()))
    (define (walk term bound)
      (case (vector-ref term 0)
        ((var)
         (let ((name (vector-ref term 1)))
           (when (and (string? name) (not (member name bound)))
             (unless (member name result) (set! result (cons name result))))))
        ((con builtin uerror) (void))
        ((delay force) (walk (vector-ref term 1) bound))
        ((lam) (walk (vector-ref term 2)
                     (cons (vector-ref term 1) bound)))
        ((app) (walk (vector-ref term 1) bound)
               (walk (vector-ref term 2) bound))
        ((constr) (for-each (lambda (field) (walk field bound))
                            (vector-ref term 2)))
        ((case) (walk (vector-ref term 1) bound)
                (for-each (lambda (alternative) (walk alternative bound))
                          (vector-ref term 2)))))
    (walk root '())
    (reverse result)))

(printf "free variables: ~s\n" (free-variables predicate))
(printf "CEK result: ~s\n" (uplc-eval predicate))
(let* ((compiled (smt-compile-flat-bool-true 1500 '() predicate))
       (result (and compiled (solve-compiled-query compiled))))
  (printf "SMT result: ~s\n" (and result (z3-result-status result))))
