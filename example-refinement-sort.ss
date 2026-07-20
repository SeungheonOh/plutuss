;;; A bounded insertion sort in UPLC, checked with the recursive `sorted`
;;; predicate.
;;;
;;; Run: chez --script example-refinement-sort.ss

(import (chezscheme))
(library-directories (list "src"))
(import (plutuss refine))

;; Recursive predicates are fuel-bounded, even though this sorting body is
;; explicitly specialized to lists of length at most two.
(current-refinement-fuel 120)

;;; ---- Recursive predicates -------------------------------------------------

(define-upred integerList
  ((xs list))
  #:fuel 100
  (case xs
    (lam x
      (lam rest
        (force
         [[[(force (builtin ifThenElse))
            [(builtin equalsInteger) x x]]
           (delay (integerList rest))]
          (delay (con bool #f))])))
    (con bool #t)))

(define-upred lengthAtMost
  ((xs list) (remaining integer))
  #:fuel 100
  (case xs
    (lam ignored-head
      (lam rest
        (force
         [[[(force (builtin ifThenElse))
            [(builtin lessThanInteger) (con integer 0) remaining]]
           (delay
            (lengthAtMost
             rest
             [(builtin subtractInteger) remaining (con integer 1)]))]
          (delay (con bool #f))])))
    (con bool #t)))

;; `list` has no element-kind parameter, so the singleton arm explicitly checks
;; that its final element is an integer.
(define-upred sorted
  ((xs list))
  #:fuel 120
  (case xs
    (lam x
      (lam rest
        (case rest
          (lam y
            (lam ignored-tail
              (force
               [[[(force (builtin ifThenElse))
                  [(builtin lessThanEqualsInteger) x y]]
                 (delay (sorted rest))]
                (delay (con bool #f))])))
          [(builtin equalsInteger) x x])))
    (con bool #t)))

;;; ---- Bounded UPLC insertion sort ------------------------------------------

;; This is insertion sort specialized to the first non-trivial structural
;; bound.  Nil and singleton are already sorted; two elements are compared and
;; rebuilt in order.  Longer lists deliberately error, and the precondition
;; below proves that branch unreachable.
(define sort-two-term
  (uplc
   (lam xs
     (case xs
       (lam x
         (lam rest
           (case rest
             (lam y
               (lam tail
                 (case tail
                   (error)
                   (force
                    [[[(force (builtin ifThenElse))
                       [(builtin lessThanEqualsInteger) x y]]
                      (delay
                       [(force (builtin mkCons))
                        x
                        [(force (builtin mkCons))
                         y
                         (con (list integer) ())]])]
                     (delay
                      [(force (builtin mkCons))
                       y
                       [(force (builtin mkCons))
                        x
                        (con (list integer) ())]])]))))
             [(force (builtin mkCons))
              x
              (con (list integer) ())])))
       (con (list integer) ())))))

;;; ---- Refinement theorems --------------------------------------------------

;; Every integer list with length <= 2 is accepted and returns a sorted list.
(define/refined sort-two-correct
  ((xs list
       #:where (integerList xs)
       #:where (lengthAtMost xs 2)))
  #:returns (result list #:where (sorted result))
  [(unquote sort-two-term) xs])

;; Removing the structural bound exposes the longer-list error branch, so the
;; same implementation cannot claim total correctness over all integer lists.
(define/refined sort-two-without-bound
  ((xs list #:where (integerList xs)))
  #:returns (result list #:where (sorted result))
  [(unquote sort-two-term) xs])

(define passes 0)
(define failures 0)

(define (expect title refined want-ok?)
  (let* ((verification (verify/refine refined))
         (got (refinement-verification-ok? verification)))
    (if (eq? got want-ok?)
        (begin (set! passes (+ passes 1)) (display "  [ ok ] "))
        (begin
          (set! failures (+ failures 1))
          (display "  [FAIL] ")
          (display-refinement-report verification)))
    (display title)
    (newline)))

(expect "insertion sort returns sorted output for every integer list of length <= 2"
        sort-two-correct #t)
(expect "the same bounded implementation is not total without its length bound"
        sort-two-without-bound #f)

(printf "~n~a passed, ~a failed~n" passes failures)
(when (> failures 0) (exit 1))
