;;; Recursive UPLC predicates, including sorted integer lists.
;;;
;;; Run: chez --script example-refinement-recursive-predicates.ss

(import (chezscheme))
(library-directories (list "src"))
(import (plutuss refine))

;; `list` is the first-order UPLC constant-list kind.  It does not carry an
;; element kind, so this predicate also checks that the singleton/final element
;; is an integer.  Empty lists are sorted.
(define-upred sorted
  ((xs list))
  #:fuel 160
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

;; Calls are linked at evaluation time, so this forward reference and mutual
;; recursion are supported as well.
(define-upred evenNatural
  ((n integer))
  #:fuel 160
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanEqualsInteger) n (con integer 0)]]
     (delay [(builtin equalsInteger) n (con integer 0)])]
    (delay
     (oddNatural [(builtin subtractInteger) n (con integer 1)]))]))

(define-upred oddNatural
  ((n integer))
  #:fuel 160
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanEqualsInteger) n (con integer 0)]]
     (delay (con bool #f))]
    (delay
     (evenNatural [(builtin subtractInteger) n (con integer 1)]))]))

(define/refined keep-sorted
  ((xs list #:where (sorted xs)))
  #:returns (r list #:where (sorted r))
  xs)

(define/refined known-sorted
  ()
  #:returns (r list #:where (sorted r))
  (con (list integer) (-3 0 0 9)))

(define/refined known-unsorted
  ()
  #:returns (r list #:where (sorted r))
  (con (list integer) (1 3 2)))

(define/refined singleton-must-be-integer
  ()
  #:returns (r list #:where (sorted r))
  (con (list bool) (#t)))

(define/refined known-even
  ()
  #:returns (r integer #:where (evenNatural r))
  (con integer 4))

(define/refined known-odd-is-not-even
  ()
  #:returns (r integer #:where (evenNatural r))
  (con integer 3))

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

(expect "a recursive input predicate is preserved by identity" keep-sorted #t)
(expect "a sorted integer list satisfies the recursive return predicate" known-sorted #t)
(expect "an inversion violates sorted" known-unsorted #f)
(expect "sorted rejects a non-integer singleton" singleton-must-be-integer #f)
(expect "mutually recursive predicates follow forward references" known-even #t)
(expect "mutually recursive predicates can reject a result" known-odd-is-not-even #f)

(printf "~n~a passed, ~a failed~n" passes failures)
(when (> failures 0) (exit 1))
