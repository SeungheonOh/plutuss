;;; Benchmark literal Data representation sizes for datatype encodings.
;;;
;;; Run from the repo root:
;;;   chez --script tools/bench-datatype-representations.ss
;;;
;;; This benchmark does not import (plutuss dsl), so it can run without the
;;; native crypto libraries required by the CEK runtime.

(import (chezscheme))
(library-directories (list "src"))
(import (plutuss cbor) (plutuss cost))

(define (fields n)
  (let loop ([i 0] [acc '()])
    (if (= i n)
        (reverse acc)
        (loop (+ i 1) (cons `(I ,i) acc)))))

(define (constr-data tag arity)
  `(Constr ,tag ,(fields arity)))

(define (list-data tag arity)
  `(List ,(cons `(I ,tag) (fields arity))))

(define (cbor-bytes d)
  (bytevector-length (cbor-encode d)))

(printf "tag fields constr-bytes list-bytes constr-exmem list-exmem constr-nodes list-nodes\n")
(for-each
 (lambda (tag)
   (do ([arity 0 (+ arity 1)])
       ((> arity 6))
     (let ([c (constr-data tag arity)]
           [l (list-data tag arity)])
       (printf "~a ~a ~a ~a ~a ~a ~a ~a\n"
               tag arity
               (cbor-bytes c) (cbor-bytes l)
               (data-ex-mem c) (data-ex-mem l)
               (data-node-count c) (data-node-count l)))))
 '(0 6 7 127 128))
