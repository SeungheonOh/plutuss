;;; Direct refined-function references inside the shared UPLC DSL.
;;;
;;; Run from the repository root:
;;;   chez --script example-refinement-direct-calls.ss

(import (chezscheme))
(library-directories (list "src"))
(import (plutuss refine))

(define-upred nonNegative
  ((x integer))
  [[(builtin lessThanEqualsInteger) (con integer 0)] x])

(define-upred positive
  ((x integer))
  [[(builtin lessThanInteger) (con integer 0)] x])

;; This caller is registered before its callee. Resolution happens when the
;; named AST is linked for verification, not while define/refined expands.
(define/refined forward-caller
  ((x integer #:where (nonNegative x)))
  #:returns (r integer #:where (nonNegative r))
  (forward-identity x))

(define/refined forward-identity
  ((x integer #:where (nonNegative x)))
  #:returns (r integer #:where (nonNegative r))
  x)

;; The contract omits the implementation's x -> x+1 relationship.
(define/refined weak-increment
  ((x integer))
  #:returns (r integer)
  [(builtin addInteger) x (con integer 1)])

(define/refined direct-increment-proof
  ((x integer #:where (nonNegative x)))
  #:returns (r integer #:where (positive r))
  (weak-increment x))

(define/refined summarized-increment-proof
  ((x integer #:where (nonNegative x)))
  #:returns (r integer #:where (positive r))
  (refined-call #:summary weak-increment x))

;; A UPLC lambda binder shadows the registry entry named weak-increment.
(define/refined shadowed-refined-name
  ((x integer))
  #:returns (r integer)
  [(lam weak-increment [weak-increment x]) (lam y y)])

;; Declared inputs also shadow registry names.
(define/refined input-shadows-refined-name
  ((weak-increment integer))
  #:returns (r integer)
  weak-increment)

;; Free refined identifiers can be passed as values and applied later.
(define/refined higher-order-direct-reference
  ((x integer #:where (nonNegative x)))
  #:returns (r integer #:where (nonNegative r))
  [(lam f [f x]) forward-identity])

(define/refined unknown-direct-reference
  ((x integer))
  #:returns (r integer)
  (not-registered x))

(define/refined recursive-direct-reference
  ((x integer))
  #:returns (r integer)
  (recursive-direct-reference x))

(define passes 0)
(define fails 0)

(define (record! title ok?)
  (if ok?
      (begin (set! passes (+ passes 1)) (display "  [ ok ] "))
      (begin (set! fails (+ fails 1)) (display "  [FAIL] ")))
  (display title)
  (newline))

(define (has-dependency? verification)
  (exists (lambda (obligation)
            (eq? (refinement-obligation-kind obligation) 'dependency))
          (refinement-verification-obligations verification)))

(define (expect-verification title function want-ok? want-dependency?)
  (let ((verification (verify-refined-function function)))
    (record! title
             (and (eq? (refinement-verification-ok? verification) want-ok?)
                  (eq? (has-dependency? verification) want-dependency?)))))

(define (expect-error title thunk)
  (guard (condition
          (else (record! title #t)))
    (thunk)
    (record! title #f)))

(expect-verification
 "a direct call resolves a forward reference and inlines it"
 forward-caller #t #f)

(expect-verification
 "direct calls expose implementation details without a callee dependency"
 direct-increment-proof #t #f)

(expect-verification
 "explicit summary calls retain modular dependency behavior"
 summarized-increment-proof #f #t)

(expect-verification
 "a UPLC lambda binder shadows a refined registry name"
 shadowed-refined-name #t #f)

(expect-verification
 "a refined input shadows a refined registry name"
 input-shadows-refined-name #t #f)

(expect-verification
 "a direct refined reference works as a higher-order value"
 higher-order-direct-reference #t #f)

(expect-error
 "an unknown free UPLC identifier is rejected"
 (lambda () (verify-refined-function unknown-direct-reference)))

(expect-error
 "recursive direct inlining reports a cycle"
 (lambda () (verify-refined-function recursive-direct-reference)))

(printf "~n~a passed, ~a failed~n" passes fails)
(when (> fails 0) (exit 1))
