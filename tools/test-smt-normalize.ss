;;; Regression checks for the verified query-boundary Boolean normalizer.
;;;
;;; Run: chez --script tools/test-smt-normalize.ss

(import (chezscheme))
(library-directories (list "src"))
(import (plutuss smt) (plutuss compile))

(define checks 0)

(define (check-equal title got expected)
  (set! checks (+ checks 1))
  (unless (equal? got expected)
    (error 'test-smt-normalize title got expected)))

(define p (s-atom "p"))
(define missing (s-atom "missing"))

(check-equal "construction false and"
             (sAnd (s-bool #f) missing) (s-bool #f))
(check-equal "construction true or"
             (sOr (s-bool #t) missing) (s-bool #t))
(check-equal "left true and"
             (s-simplify-bool (s-app "and" (list (s-bool #t) p))) p)
(check-equal "right true and"
             (s-simplify-bool (s-app "and" (list p (s-bool #t)))) p)
(check-equal "left false or"
             (s-simplify-bool (s-app "or" (list (s-bool #f) p))) p)
(check-equal "right false or"
             (s-simplify-bool (s-app "or" (list p (s-bool #f)))) p)
(check-equal "double negation"
             (s-simplify-bool (s-app "not" (list (s-app "not" (list p))))) p)
(check-equal "identity ite"
             (s-simplify-bool
              (s-app "ite" (list p (s-bool #t) (s-bool #f)))) p)
(check-equal "negation ite"
             (s-simplify-bool
              (s-app "ite" (list p (s-bool #f) (s-bool #t))))
             (s-app "not" (list p)))

;; Under the executable partial semantics, an undefined/non-Boolean operand
;; must not be hidden by an annihilator rewrite.
(check-equal "false and remains strict"
             (s-simplify-bool
              (s-app "and" (list (s-bool #f) missing)))
             (s-app "and" (list (s-bool #f) missing)))
(check-equal "true or remains strict"
             (s-simplify-bool
              (s-app "or" (list (s-bool #t) missing)))
             (s-app "or" (list (s-bool #t) missing)))

(define continuation-called? #f)
(check-equal "false path drops continuation"
             (bind-out
              (list (vector 'ok (s-bool #f) 'unused))
              (lambda (_)
                (set! continuation-called? #t)
                (list (vector 'error (s-bool #t)))))
             '())
(check-equal "false path stays lazy" continuation-called? #f)

(define (contains? text needle)
  (let ((limit (- (string-length text) (string-length needle))))
    (let loop ((i 0))
      (and (<= i limit)
           (or (string=? (substring text i (+ i (string-length needle))) needle)
               (loop (+ i 1)))))))

(define rendered
  (smt-script->smtlib
   (make-smt-script (list (cons "p" 'bool)) '()
                    (list (s-app "and" (list (s-bool #t) p))))))
(set! checks (+ checks 1))
(unless (contains? rendered "(assert p)\n(check-sat)")
  (error 'test-smt-normalize "script boundary did not normalize"))

(define (redundant n e)
  (if (= n 0) e
      (redundant (- n 1)
                 (s-app "and"
                        (list (s-bool #t)
                              (s-app "or"
                                     (list (s-bool #f)
                                           (s-app "not"
                                                  (list (s-app "not" (list e)))))))))))

(define synthetic (redundant 200 p))
(printf "~a checks passed; synthetic query chars ~a -> ~a\n"
        checks
        (string-length (s-render synthetic))
        (string-length (s-render (s-simplify-bool synthetic))))
