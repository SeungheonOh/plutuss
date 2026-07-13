;;; example-refinement-branching.ss -- flow-sensitive refinement examples.
;;;
;;; These examples show the intended pattern:
;;;   check a value in a branch, then call a refined function whose precondition
;;;   is justified only on that branch.
;;;
;;; Calls use modular summaries.  A Boolean checker therefore declares the
;;; branch fact it establishes as a relational return predicate.
;;;
;;; Run:  chez --script example-refinement-branching.ss
;;;       chez --script example-refinement-branching.ss --verbose

(import (chezscheme))
(library-directories (list "src"))
(import (plutuss refine))

(define verbose? (and (> (length (command-line)) 1)
                      (string=? (cadr (command-line)) "--verbose")))

;;; ---- Common predicates ----------------------------------------------------

(define-upred nonNegative
  ((x integer))
  [(builtin lessThanEqualsInteger) (con integer 0) x])

(define-upred positive
  ((x integer))
  [(builtin lessThanInteger) (con integer 0) x])

(define-upred isMaybeInteger
  ((m anyV))
  (case m
    (con bool #t)
    (lam v [(builtin equalsInteger) v v])))

(define-upred isSomeNonNegative
  ((m anyV))
  (case m
    (con bool #f)
    (lam v [(builtin lessThanEqualsInteger) (con integer 0) v])))

(define-upred someNonNegativeWhenTrue
  ((ok bool) (m anyV))
  (case ok
    (con bool #t)
    (case m
      (con bool #f)
      (lam v [(builtin lessThanEqualsInteger) (con integer 0) v]))))

(define-upred maybeIntegerWhenTrue
  ((ok bool) (m anyV))
  (case ok
    (con bool #t)
    (case m
      (con bool #t)
      (lam v [(builtin equalsInteger) v v]))))

;;; ---- Maybe branch: then branch refines x to Some non-negative integer -----

(define/refined check-some-nonnegative
  ((m anyV #:where (isMaybeInteger m)))
  #:returns (ok bool #:where (someNonNegativeWhenTrue ok m))
  (case m
    (con bool #f)
    (lam v [(builtin lessThanEqualsInteger) (con integer 0) v])))

(define/refined from-some-nonnegative
  ((m anyV #:where (isSomeNonNegative m)))
  #:returns (n integer #:where (nonNegative n))
  (case m
    (error)
    (lam v v)))

(define/refined maybe-value-or-default
  ((m anyV #:where (isMaybeInteger m))
   (default integer #:where (nonNegative default)))
  #:returns (n integer #:where (nonNegative n))
  (force
   [[[(force (builtin ifThenElse))
      (refined-call #:summary check-some-nonnegative m)]
     (delay (refined-call #:summary from-some-nonnegative m))]
    (delay default)]))

(define/refined check-maybe-integer
  ((m anyV #:where (isMaybeInteger m)))
  #:returns (ok bool #:where (maybeIntegerWhenTrue ok m))
  (case m
    (con bool #t)
    (lam v [(builtin equalsInteger) v v])))

;; This branches on the weaker "isMaybeInteger" condition.  That condition is
;; true for None, so the then branch can call from-some-nonnegative on None and
;; hit the extractor's error branch.
(define/refined maybe-value-or-default-bad-check
  ((m anyV #:where (isMaybeInteger m))
   (default integer #:where (nonNegative default)))
  #:returns (n integer #:where (nonNegative n))
  (force
   [[[(force (builtin ifThenElse))
     (refined-call #:summary check-maybe-integer m)]
     (delay (refined-call #:summary from-some-nonnegative m))]
    (delay default)]))

;;; ---- Union branch: positive integer OR string -----------------------------

(define-upred positiveIntOrString
  ((v anyV))
  (case v
    (lam n [(builtin lessThanInteger) (con integer 0) n])
    (lam s [(builtin equalsString) s s])))

(define-upred intOrString
  ((v anyV))
  (case v
    (lam n [(builtin equalsInteger) n n])
    (lam s [(builtin equalsString) s s])))

(define-upred positiveIntArm
  ((v anyV))
  (case v
    (lam n [(builtin lessThanInteger) (con integer 0) n])
    (lam s (con bool #f))))

(define-upred intArm
  ((v anyV))
  (case v
    (lam n [(builtin equalsInteger) n n])
    (lam s (con bool #f))))

(define-upred positiveIntArmWhenTrue
  ((ok bool) (v anyV))
  (case ok
    (con bool #t)
    (case v
      (lam n [(builtin lessThanInteger) (con integer 0) n])
      (lam s (con bool #f)))))

(define-upred intArmWhenTrue
  ((ok bool) (v anyV))
  (case ok
    (con bool #t)
    (case v
      (lam n [(builtin equalsInteger) n n])
      (lam s (con bool #f)))))

(define/refined check-positive-int-arm
  ((v anyV #:where (positiveIntOrString v)))
  #:returns (ok bool #:where (positiveIntArmWhenTrue ok v))
  (case v
    (lam n [(builtin lessThanInteger) (con integer 0) n])
    (lam s (con bool #f))))

(define/refined check-int-arm
  ((v anyV #:where (intOrString v)))
  #:returns (ok bool #:where (intArmWhenTrue ok v))
  (case v
    (lam n [(builtin equalsInteger) n n])
    (lam s (con bool #f))))

(define/refined unwrap-positive-int-arm
  ((v anyV #:where (positiveIntArm v)))
  #:returns (n integer #:where (positive n))
  (case v
    (lam n n)
    (error)))

(define/refined score-positive-int-or-string
  ((v anyV #:where (positiveIntOrString v)))
  #:returns (score integer #:where (positive score))
  (force
   [[[(force (builtin ifThenElse))
      (refined-call #:summary check-positive-int-arm v)]
     (delay (refined-call #:summary unwrap-positive-int-arm v))]
    (delay (con integer 1))]))

;; The branch is too weak: it only proves "integer arm", not "positive integer
;; arm", so the extractor can return a non-positive integer.
(define/refined score-int-or-string-bad-branch
  ((v anyV #:where (intOrString v)))
  #:returns (score integer #:where (positive score))
  (force
   [[[(force (builtin ifThenElse))
      (refined-call #:summary check-int-arm v)]
     (delay (refined-call #:summary unwrap-positive-int-arm v))]
    (delay (con integer 1))]))

;;; ---- Data union branch: I n where n >= 0 OR B bs where len(bs) > 0 --------

(define-upred nonNegativeIntData
  ((d data))
  (force
   [(force (builtin chooseData))
    d
    (delay (con bool #f))
    (delay (con bool #f))
    (delay (con bool #f))
    (delay
     [(builtin lessThanEqualsInteger)
      (con integer 0)
      [(builtin unIData) d]])
    (delay (con bool #f))]))

(define-upred nonEmptyBytesData
  ((d data))
  (force
   [(force (builtin chooseData))
    d
    (delay (con bool #f))
    (delay (con bool #f))
    (delay (con bool #f))
    (delay (con bool #f))
    (delay
     [(builtin lessThanInteger)
      (con integer 0)
      [(builtin lengthOfByteString) [(builtin unBData) d]]])]))

(define-upred nonNegativeIntDataOrNonEmptyBytesData
  ((d data))
  (force
   [(force (builtin chooseData))
    d
    (delay (con bool #f))
    (delay (con bool #f))
    (delay (con bool #f))
    (delay
     [(builtin lessThanEqualsInteger)
      (con integer 0)
      [(builtin unIData) d]])
    (delay
     [(builtin lessThanInteger)
      (con integer 0)
      [(builtin lengthOfByteString) [(builtin unBData) d]]])]))

(define-upred nonNegativeIntDataWhenTrue
  ((ok bool) (d data))
  (case ok
    (force
     [(force (builtin chooseData))
      d
      (delay (con bool #f))
      (delay (con bool #f))
      (delay (con bool #f))
      (delay (con bool #f))
      (delay
       [(builtin lessThanInteger)
        (con integer 0)
        [(builtin lengthOfByteString) [(builtin unBData) d]]])])
    (force
     [(force (builtin chooseData))
      d
      (delay (con bool #f))
      (delay (con bool #f))
      (delay (con bool #f))
      (delay
       [(builtin lessThanEqualsInteger)
        (con integer 0)
        [(builtin unIData) d]])
      (delay (con bool #f))])))

(define/refined check-nonnegative-int-data
  ((d data #:where (nonNegativeIntDataOrNonEmptyBytesData d)))
  #:returns (ok bool #:where (nonNegativeIntDataWhenTrue ok d))
  (force
   [(force (builtin chooseData))
    d
    (delay (con bool #f))
    (delay (con bool #f))
    (delay (con bool #f))
    (delay
     [(builtin lessThanEqualsInteger)
      (con integer 0)
      [(builtin unIData) d]])
    (delay (con bool #f))]))

(define/refined score-nonnegative-int-data
  ((d data #:where (nonNegativeIntData d)))
  #:returns (score integer #:where (positive score))
  [(builtin addInteger) [(builtin unIData) d] (con integer 1)])

(define/refined score-nonempty-bytes-data
  ((d data #:where (nonEmptyBytesData d)))
  #:returns (score integer #:where (positive score))
  [(builtin lengthOfByteString) [(builtin unBData) d]])

(define/refined score-data-by-branch
  ((d data #:where (nonNegativeIntDataOrNonEmptyBytesData d)))
  #:returns (score integer #:where (positive score))
  (force
   [[[(force (builtin ifThenElse))
      (refined-call #:summary check-nonnegative-int-data d)]
     (delay (refined-call #:summary score-nonnegative-int-data d))]
    (delay (refined-call #:summary score-nonempty-bytes-data d))]))

;;; ---- Test harness ---------------------------------------------------------

(define passes 0)
(define fails 0)

(define (expect title verification want-ok?)
  (let ((got (refinement-verification-ok? verification)))
    (when verbose? (display-refinement-report verification))
    (cond ((eq? got want-ok?)
           (set! passes (+ passes 1))
           (printf "  [ ok ] ~a => ~a\n" title got))
          (else
           (set! fails (+ fails 1))
           (printf "  [FAIL] ~a => got ~a, expected ~a\n" title got want-ok?)
           (display-refinement-report verification)))))

(expect "Maybe branch proves Some non-negative before calling extractor"
        (verify/refine maybe-value-or-default)
        #t)

(expect "weak Maybe branch can call extractor on None"
        (verify/refine maybe-value-or-default-bad-check)
        #f)

(expect "positive integer OR string branch calls positive-int extractor safely"
        (verify/refine score-positive-int-or-string)
        #t)

(expect "integer OR string branch is too weak for positive-int extractor"
        (verify/refine score-int-or-string-bad-branch)
        #f)

(expect "Data union branch calls the matching extractor in each branch"
        (verify/refine score-data-by-branch)
        #t)

(printf "\n~a passed, ~a failed\n" passes fails)
(when (> fails 0) (exit 1))
