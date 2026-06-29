;;; example-refinement-usecases.ss -- general refinement-type examples.
;;;
;;; These examples avoid domain-specific contract context and focus on common
;;; refinement patterns: bounds, safe indexing, typestates, optional values, and
;;; postconditions over computed results.
;;;
;;; Run:  chez --script example-refinement-usecases.ss
;;;       chez --script example-refinement-usecases.ss --verbose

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

(define-upred atMost
  ((x integer) (limit integer))
  [(builtin lessThanEqualsInteger) x limit])

(define-upred withinInclusive
  ((lo integer) (x integer) (hi integer))
  [[(force (builtin ifThenElse))
    [(builtin lessThanEqualsInteger) lo x]]
   [(builtin lessThanEqualsInteger) x hi]
   (con bool #f)])

(define-upred canIncrement
  ((count integer) (limit integer))
  [[(force (builtin ifThenElse))
    [(builtin lessThanEqualsInteger) (con integer 0) count]]
   [(builtin lessThanInteger) count limit]
   (con bool #f)])

(define-upred byte
  ((x integer))
  [[(force (builtin ifThenElse))
    [(builtin lessThanEqualsInteger) (con integer 0) x]]
   [(builtin lessThanEqualsInteger) x (con integer 255)]
   (con bool #f)])

(define-upred nonEmptyBytes
  ((bs bytestring))
  [(builtin lessThanInteger)
   (con integer 0)
   [(builtin lengthOfByteString) bs]])

(define-upred validIndex3
  ((i integer))
  [[(force (builtin ifThenElse))
    [(builtin lessThanEqualsInteger) (con integer 0) i]]
   [(builtin lessThanInteger) i (con integer 3)]
   (con bool #f)])

(define-upred openState
  ((state integer))
  [(builtin equalsInteger) state (con integer 0)])

(define-upred closedState
  ((state integer))
  [(builtin equalsInteger) state (con integer 1)])

(define-upred isSome
  ((m anyV))
  (case m
    (con bool #f)
    (lam v (con bool #t))))

;;; ---- Bounded counter ------------------------------------------------------

;; If 0 <= count < limit, incrementing preserves 0 <= next <= limit.
(define/refined increment-counter
  ((count integer #:where (canIncrement count limit))
   (limit integer #:where (positive limit)))
  #:returns (next integer #:where (withinInclusive 0 next limit))
  [(builtin addInteger) count (con integer 1)])

(define/refined increment-counter-unbounded
  ((count integer #:where (nonNegative count))
   (limit integer #:where (positive limit)))
  #:returns (next integer #:where (withinInclusive 0 next limit))
  [(builtin addInteger) count (con integer 1)])

;;; ---- Safe bytestring indexing --------------------------------------------

;; indexByteString can error on empty input.  nonEmptyBytes rules that path out.
(define/refined first-byte
  ((payload bytestring #:where (nonEmptyBytes payload)))
  #:returns (b integer #:where (byte b))
  [(builtin indexByteString) payload (con integer 0)])

(define/refined first-byte-unsafe
  ((payload bytestring))
  #:returns (b integer #:where (byte b))
  [(builtin indexByteString) payload (con integer 0)])

;;; ---- Safe static-table lookup ---------------------------------------------

;; A fixed table with a symbolic index.  validIndex3 rules out out-of-bounds
;; access, and the table contents make the return non-negative.
(define/refined lookup-table
  ((i integer #:where (validIndex3 i)))
  #:returns (v integer #:where (nonNegative v))
  [[(force (builtin indexArray))
    [(force (builtin listToArray)) (con (list integer) (5 8 13))]]
   i])

(define/refined lookup-table-unsafe
  ((i integer))
  #:returns (v integer #:where (nonNegative v))
  [[(force (builtin indexArray))
    [(force (builtin listToArray)) (con (list integer) (5 8 13))]]
   i])

;;; ---- Typestate ------------------------------------------------------------

;; Model a tiny state machine: 0 = open, 1 = closed.
(define/refined close-open-state
  ((state integer #:where (openState state)))
  #:returns (next integer #:where (closedState next))
  (con integer 1))

(define/refined close-open-state-bug
  ((state integer #:where (openState state)))
  #:returns (next integer #:where (closedState next))
  (con integer 2))

;;; ---- Balance arithmetic ---------------------------------------------------

;; With amount <= balance, subtracting amount cannot make the remaining balance
;; negative.
(define/refined withdraw
  ((balance integer #:where (nonNegative balance))
   (amount integer #:where (withinInclusive 0 amount balance)))
  #:returns (remaining integer #:where (nonNegative remaining))
  [(builtin subtractInteger) balance amount])

(define/refined withdraw-unsafe
  ((balance integer #:where (nonNegative balance))
   (amount integer #:where (nonNegative amount)))
  #:returns (remaining integer #:where (nonNegative remaining))
  [(builtin subtractInteger) balance amount])

;;; ---- Optional value unwrapping --------------------------------------------

;; isSome is a UPLC predicate over a symbolic constructor value.
(define/refined unwrap-some
  ((m anyV #:where (isSome m)))
  #:returns (v anyV)
  (case m
    (error)
    (lam v v)))

(define/refined unwrap-some-unsafe
  ((m anyV))
  #:returns (v anyV)
  (case m
    (error)
    (lam v v)))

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

(expect "bounded counter increment preserves the upper limit"
        (verify/refine increment-counter)
        #t)

(expect "counter increment without count < limit can overflow the bound"
        (verify/refine increment-counter-unbounded)
        #f)

(expect "first byte is safe and in 0..255 for non-empty bytes"
        (verify/refine first-byte)
        #t)

(expect "first byte without non-empty precondition can error"
        (verify/refine first-byte-unsafe)
        #f)

(expect "static table lookup is safe under index bounds"
        (verify/refine lookup-table)
        #t)

(expect "static table lookup without index bounds can error"
        (verify/refine lookup-table-unsafe)
        #f)

(expect "open state transitions to closed state"
        (verify/refine close-open-state)
        #t)

(expect "buggy transition returns an invalid state"
        (verify/refine close-open-state-bug)
        #f)

(expect "withdraw preserves non-negative balance when amount <= balance"
        (verify/refine withdraw)
        #t)

(expect "withdraw without amount <= balance can go negative"
        (verify/refine withdraw-unsafe)
        #f)

(expect "unwrap-some is safe under isSome"
        (verify/refine unwrap-some)
        #t)

(expect "unwrap-some without isSome can error"
        (verify/refine unwrap-some-unsafe)
        #f)

(printf "\n~a passed, ~a failed\n" passes fails)
(when (> fails 0) (exit 1))
