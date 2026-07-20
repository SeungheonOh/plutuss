;;; Compatibility-free, read-only reporting view of verifier-owned results.
;;;
;;; The raw record constructors remain lexically private to the backend.
(library (plutuss refine diagnostics)
  (export refinement-report display-refinement-report)
  (import (chezscheme)
   (rename (only (plutuss refine backend)
                 refinement-report display-refinement-report)
           (refinement-report backend-refinement-report)
           (display-refinement-report backend-display-refinement-report)))

  (define (refinement-report verification)
    (backend-refinement-report verification))

  (define (display-refinement-report verification)
    (backend-display-refinement-report verification)))
