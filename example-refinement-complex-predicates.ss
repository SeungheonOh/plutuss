;;; example-refinement-complex-predicates.ss -- richer UPLC predicate examples.
;;;
;;; These focus on predicates that do more than a single comparison: nested
;;; guards, safe inspection, arithmetic inside predicates, constructor-field
;;; refinement, and return predicates that mention earlier inputs.
;;;
;;; Run:  chez --script example-refinement-complex-predicates.ss
;;;       chez --script example-refinement-complex-predicates.ss --verbose

(import (chezscheme))
(library-directories (list "src"))
(import (plutuss refine))

(define verbose? (and (> (length (command-line)) 1)
                      (string=? (cadr (command-line)) "--verbose")))

;;; ---- Small predicates used by the larger ones -----------------------------

(define-upred nonNegative
  ((x integer))
  [(builtin lessThanEqualsInteger) (con integer 0) x])

(define-upred positive
  ((x integer))
  [(builtin lessThanInteger) (con integer 0) x])

(define-upred atMost
  ((x integer) (limit integer))
  [(builtin lessThanEqualsInteger) x limit])

(define-upred byte
  ((x integer))
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanEqualsInteger) (con integer 0) x]]
     (delay [(builtin lessThanEqualsInteger) x (con integer 255)])]
    (delay (con bool #f))]))

(define-upred sameInteger
  ((a integer) (b integer))
  [(builtin equalsInteger) a b])

(define-upred isZero
  ((x integer))
  [(builtin equalsInteger) x (con integer 0)])

(define-upred nonEmptyBytes
  ((bs bytestring))
  [(builtin lessThanInteger)
   (con integer 0)
   [(builtin lengthOfByteString) bs]])

(define-upred isSome
  ((m anyV))
  (case m
    (con bool #f)
    (lam v (con bool #t))))

(define-upred intOrString
  ((v anyV))
  (case v
    (lam n [(builtin equalsInteger) n n])
    (lam s [(builtin equalsString) s s])))

(define-upred positiveIntOrString
  ((v anyV))
  (case v
    (lam n [(builtin lessThanInteger) (con integer 0) n])
    (lam s [(builtin equalsString) s s])))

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

(define-upred intDataOrBytesData
  ((d data))
  (force
   [(force (builtin chooseData))
    d
    (delay (con bool #f))
    (delay (con bool #f))
    (delay (con bool #f))
    (delay (con bool #t))
    (delay (con bool #t))]))

;;; ---- Complex predicate: open time window ----------------------------------

;; start < end && start <= now && now <= end
(define-upred insideOpenWindow
  ((start integer) (now integer) (end integer))
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanInteger) start end]]
     (delay
      (force
       [[[(force (builtin ifThenElse))
          [(builtin lessThanEqualsInteger) start now]]
        (delay [(builtin lessThanEqualsInteger) now end])]
       (delay (con bool #f))]))]
    (delay (con bool #f))]))

(define/refined elapsed-in-window
  ((start integer)
   (now integer #:where (insideOpenWindow start now end))
   (end integer))
  #:returns (elapsed integer #:where (nonNegative elapsed))
  [(builtin subtractInteger) now start])

(define/refined elapsed-without-window
  ((start integer)
   (now integer)
   (end integer))
  #:returns (elapsed integer #:where (nonNegative elapsed))
  [(builtin subtractInteger) now start])

;;; ---- Complex predicate: guarded quotient bound ----------------------------

;; 0 <= x && 0 < y && x / y <= maxQ
;;
;; The divideInteger inside the predicate is protected by y > 0, so the
;; predicate itself is not partial on the true path.
(define-upred boundedQuotient
  ((x integer) (y integer) (maxQ integer))
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanEqualsInteger) (con integer 0) x]]
     (delay
      (force
       [[[(force (builtin ifThenElse))
          [(builtin lessThanInteger) (con integer 0) y]]
        (delay
         [(builtin lessThanEqualsInteger)
          [(builtin divideInteger) x y]
          maxQ])]
       (delay (con bool #f))]))]
    (delay (con bool #f))]))

(define/refined bounded-div
  ((x integer)
   (y integer)
   (maxQ integer #:where (boundedQuotient x y maxQ)))
  #:returns (q integer #:where (atMost q maxQ))
  [(builtin divideInteger) x y])

(define/refined bounded-div-without-quotient-bound
  ((x integer #:where (nonNegative x))
   (y integer #:where (positive y))
   (maxQ integer))
  #:returns (q integer #:where (atMost q maxQ))
  [(builtin divideInteger) x y])

;;; ---- Complex predicate: tagged byte packet --------------------------------

;; 0 <= tag <= 255 && length(packet) > 2 && packet[0] == tag
;;
;; The indexByteString is guarded by the length check.
(define-upred hasTagAndPayload
  ((tag integer) (packet bytestring))
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanEqualsInteger) (con integer 0) tag]]
     (delay
      (force
       [[[(force (builtin ifThenElse))
          [(builtin lessThanEqualsInteger) tag (con integer 255)]]
        (delay
         (force
          [[[(force (builtin ifThenElse))
             [(builtin lessThanInteger)
              (con integer 2)
              [(builtin lengthOfByteString) packet]]]
            (delay
             [(builtin equalsInteger)
              [(builtin indexByteString) packet (con integer 0)]
              tag])]
           (delay (con bool #f))]))]
       (delay (con bool #f))]))]
    (delay (con bool #f))]))

(define/refined read-packet-tag
  ((tag integer)
   (packet bytestring #:where (hasTagAndPayload tag packet)))
  #:returns (actual integer #:where (byte actual) #:where (sameInteger actual tag))
  [(builtin indexByteString) packet (con integer 0)])

(define/refined read-packet-tag-without-matching-tag
  ((tag integer #:where (byte tag))
   (packet bytestring #:where (nonEmptyBytes packet)))
  #:returns (actual integer #:where (byte actual) #:where (sameInteger actual tag))
  [(builtin indexByteString) packet (con integer 0)])

;;; ---- Complex predicate: constructor shape plus field refinement ------------

;; Some positive integer:
;;   None    = constr 0 []
;;   Some v  = constr 1 [v]
(define-upred isSomePositive
  ((m anyV))
  (case m
    (con bool #f)
    (lam v [(builtin lessThanInteger) (con integer 0) v])))

(define/refined unwrap-positive
  ((m anyV #:where (isSomePositive m)))
  #:returns (x integer #:where (positive x))
  (case m
    (error)
    (lam v v)))

(define/refined unwrap-positive-from-any-some
  ((m anyV #:where (isSome m)))
  #:returns (x integer #:where (positive x))
  (case m
    (error)
    (lam v v)))

;;; ---- Union predicate: positive integer OR string --------------------------

;; Encoded as a two-constructor value:
;;   constr 0 [n] = integer arm, and n must be positive
;;   constr 1 [s] = string arm, checked by a string builtin
(define/refined score-positive-int-or-string
  ((v anyV #:where (positiveIntOrString v)))
  #:returns (score integer #:where (positive score))
  (case v
    (lam n n)
    (lam s (con integer 1))))

(define/refined score-int-or-string-without-positivity
  ((v anyV #:where (intOrString v)))
  #:returns (score integer #:where (positive score))
  (case v
    (lam n n)
    (lam s (con integer 1))))

;;; ---- Data union predicate -------------------------------------------------

;; Accept either:
;;   Data integer n, where n >= 0
;;   Data bytes bs, where bs is non-empty
;;
;; The result is positive for either branch.
(define/refined score-data-union
  ((d data #:where (nonNegativeIntDataOrNonEmptyBytesData d)))
  #:returns (score integer #:where (positive score))
  (force
   [(force (builtin chooseData))
    d
    (delay (error))
    (delay (error))
    (delay (error))
    (delay [(builtin addInteger) [(builtin unIData) d] (con integer 1)])
    (delay [(builtin lengthOfByteString) [(builtin unBData) d]])]))

(define/refined score-data-union-without-field-refinements
  ((d data #:where (intDataOrBytesData d)))
  #:returns (score integer #:where (positive score))
  (force
   [(force (builtin chooseData))
    d
    (delay (error))
    (delay (error))
    (delay (error))
    (delay [(builtin addInteger) [(builtin unIData) d] (con integer 1)])
    (delay [(builtin lengthOfByteString) [(builtin unBData) d]])]))

;;; ---- Partiality refinements ----------------------------------------------

;; Errors are allowed, but every successful result still has to have the
;; declared type.  divideInteger may fail when y = 0.
(define/refined divide-may-fail
  ((x integer)
   (y integer))
  #:returns (q integer)
  #:may-fail
  [(builtin divideInteger) x y])

;; Stronger: y = 0 is not merely allowed to fail; it must fail.  Outside the
;; fails-when predicate, the verifier still proves the body does not error.
(define/refined divide-must-fail-on-zero
  ((x integer)
   (y integer))
  #:returns (q integer)
  #:fails-when (isZero y)
  [(builtin divideInteger) x y])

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

(expect "insideOpenWindow proves elapsed time is non-negative"
        (verify/refine elapsed-in-window)
        #t)

(expect "elapsed time without a window can be negative"
        (verify/refine elapsed-without-window)
        #f)

(expect "boundedQuotient proves division is safe and bounded"
        (verify/refine bounded-div)
        #t)

(expect "positive divisor alone does not prove quotient <= maxQ"
        (verify/refine bounded-div-without-quotient-bound)
        #f)

(expect "hasTagAndPayload proves safe tag read and equality to expected tag"
        (verify/refine read-packet-tag)
        #t)

(expect "non-empty packet alone does not prove the tag matches"
        (verify/refine read-packet-tag-without-matching-tag)
        #f)

(expect "isSomePositive proves unwrap returns a positive integer"
        (verify/refine unwrap-positive)
        #t)

(expect "isSome alone does not prove positive integer payload"
        (verify/refine unwrap-positive-from-any-some)
        #f)

(expect "positiveIntOrString proves a positive score for either variant"
        (verify/refine score-positive-int-or-string)
        #t)

(expect "intOrString without positive integer arm is too weak"
        (verify/refine score-int-or-string-without-positivity)
        #f)

(expect "Data union with field refinements proves positive score"
        (verify/refine score-data-union)
        #t)

(expect "Data union without field refinements is too weak"
        (verify/refine score-data-union-without-field-refinements)
        #f)

(expect "may-fail division still checks every successful result type"
        (verify/refine divide-may-fail)
        #t)

(expect "division must fail exactly when denominator is zero"
        (verify/refine divide-must-fail-on-zero)
        #t)

(printf "\n~a passed, ~a failed\n" passes fails)
(when (> fails 0) (exit 1))
