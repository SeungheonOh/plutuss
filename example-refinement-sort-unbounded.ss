;;; Unbounded insertion sort, proved by structural induction and refinement
;;; summaries.  The proof is independent of input length; the concrete
;;; 50-element run below is a runtime regression, not a proof bound.
;;;
;;; Run: chez --script example-refinement-sort-unbounded.ss

(import (chezscheme))
(library-directories (list "src"))
(import (plutuss dsl) (plutuss refine))

(current-refinement-fuel 300)

(define-uplc-syntax (int-cons head tail)
  [(force (builtin mkCons)) head tail])

(define-upred lessEq
  ((a integer) (b integer))
  [(builtin lessThanEqualsInteger) a b])

;; Proof-mode calls to these predicates unfold one list layer.  Their recursive
;; calls remain compact logical atoms, while their ordinary UPLC definitions
;; remain available for concrete evaluation and fueled checks.
(define-upred integerList
  ((xs list))
  #:fuel 180 #:decreases xs
  (case xs
    (lam head
      (lam tail
        (force
         [[[(force (builtin ifThenElse))
            [(builtin equalsInteger) head head]]
           (delay (integerList tail))]
          (delay (con bool #f))])))
    (con bool #t)))

;; Every element in xs is an integer at least lo; each element becomes the
;; lower bound for the remainder.  This is the induction-strength form of
;; nondecreasing sortedness.
(define-upred sortedFrom
  ((lo integer) (xs list))
  #:fuel 220 #:decreases xs
  (case xs
    (lam head
      (lam tail
        (force
         [[[(force (builtin ifThenElse))
            [(builtin equalsInteger) head head]]
           (delay
            (force
             [[[(force (builtin ifThenElse))
                [(builtin lessThanEqualsInteger) lo head]]
               (delay (sortedFrom head tail))]
              (delay (con bool #f))]))]
          (delay (con bool #f))])))
    (con bool #t)))

(define-upred sorted
  ((xs list))
  #:decreases xs #:fuel 220
  (case xs
    (lam head
      (lam tail
        (force
         [[[(force (builtin ifThenElse))
            [(builtin equalsInteger) head head]]
           (delay (sortedFrom head tail))]
          (delay (con bool #f))])))
    (con bool #t)))

;; Insert x into a list already ordered above lo.  In the recursive branch the
;; new lower bound is the current head, exactly matching sortedFrom's invariant.
(define/refined-rec insertFrom
  ((lo integer)
   (x integer #:where (lessEq lo x))
   (xs list #:where (sortedFrom lo xs)))
  #:decreases xs
  #:returns (result list #:where (sortedFrom lo result))
  (case xs
    (lam head
      (lam tail
        (force
         [[[(force (builtin ifThenElse))
            [(builtin lessThanEqualsInteger) x head]]
           (delay (int-cons x (int-cons head tail)))]
          (delay (int-cons head (recur head x tail)))])))
    (int-cons x (con (list integer) ()))))

;; The public insertion operation chooses the first lower bound and delegates
;; the recursive branch to the proved helper.
(define/refined insert
  ((x integer)
   (xs list #:where (sorted xs)))
  #:returns (result list #:where (sorted result))
  (case xs
    (lam head
      (lam tail
        (force
         [[[(force (builtin ifThenElse))
            [(builtin lessThanEqualsInteger) x head]]
           (delay (int-cons x (int-cons head tail)))]
          (delay
           (int-cons
            head
            (refined-call #:summary insertFrom head x tail)))])))
    (int-cons x (con (list integer) ()))))

(define/refined-rec sort
  ((xs list #:where (integerList xs)))
  #:decreases xs
  #:returns (result list #:where (sorted result))
  (case xs
    (lam head
      (lam tail
        (refined-call #:summary insert head (recur tail))))
    (con (list integer) ())))

(define (expect-proof title rf want-ok?)
  (let* ((verification (verify/refine rf))
         (got (refinement-verification-ok? verification)))
    (printf "  [~a] ~a\n" (if (eq? got want-ok?) " ok " "FAIL") title)
    (unless (eq? got want-ok?)
      (display-refinement-report verification)
      (exit 1))
    verification))

(define insert-from-proof
  (expect-proof "insertFrom preserves its lower-bound sorted invariant"
                insertFrom #t))

(define insert-proof
  (expect-proof "insert preserves sortedness" insert #t))

(define sort-proof
  (expect-proof "sort is total and sorted for every finite integer list"
                sort #t))

;; A same-size recursive call must be rejected before SMT, demonstrating that
;; the induction hypothesis is available only for structurally smaller inputs.
(define/refined-rec bad-recursion
  ((xs list #:where (integerList xs)))
  #:decreases xs
  #:returns (result list #:where (sorted result))
  (case xs
    (lam head (lam tail (recur xs)))
    (con (list integer) ())))

(guard (condition
        (else (printf "  [ ok ] non-decreasing recursive call is rejected\n")))
  (verify/refine bad-recursion)
  (printf "  [FAIL] non-decreasing recursive call was accepted\n")
  (exit 1))

;; Execute the exact generated UPLC fixed point on a worst-order list of 50.
(define descending-50
  (let loop ((n 49) (acc '()))
    (if (< n 0) acc (loop (- n 1) (cons n acc)))))

;; The loop above produces ascending order; reverse it for insertion sort's
;; comparison-heavy case and include duplicate/negative regression inputs too.
(define runtime-inputs
  (list (reverse descending-50)
        descending-50
        '(-5 3 3 -1 20 0 20 -5)))

(define (term-list->integers term)
  (unless (and (vector? term) (eq? (vector-ref term 0) 'con))
    (error 'term-list->integers "expected constant list result" term))
  (let ((constant (vector-ref term 1)))
    (unless (and (pair? (car constant))
                 (eq? (caar constant) 'list)
                 (eq? (cadar constant) 'integer))
      (error 'term-list->integers "expected integer list result" term))
    (cdr constant)))

(define (nondecreasing? xs)
  (or (null? xs)
      (null? (cdr xs))
      (and (<= (car xs) (cadr xs))
           (nondecreasing? (cdr xs)))))

(for-each
 (lambda (xs)
   (let* ((call
           (vector 'app
                   (refined-function-inline-term sort)
                   (vector 'con (cons '(list integer) xs))))
          (result (uplc-eval call))
          (values (term-list->integers result)))
     (unless (and (= (length values) (length xs))
                  (nondecreasing? values)
                  (equal? values (list-sort < xs)))
       (error 'sort-runtime "bad concrete sort result" xs values))))
 runtime-inputs)

(printf "  [ ok ] generated UPLC sorts concrete lists through length 50\n")
