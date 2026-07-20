(import (chezscheme)
        (plutuss base)
        (plutuss builtins)
        (plutuss flat)
        (plutuss smt compiler)
        (plutuss smt compiler validation)
        (plutuss smt syntax))

(z3-command
 (if (file-exists? "/usr/bin/taskset")
     "/usr/bin/taskset -c 0-7 z3 -T:30 -smt2 -in"
     "z3 -T:30 -smt2 -in"))

(define checks 0)
(define failures '())
(define (record! name ok)
  (set! checks (+ checks 1))
  (unless ok (set! failures (cons name failures))))
(define (check-equal name actual expected)
  (record! name (equal? actual expected)))
(define (check-true name actual) (record! name (and actual #t)))
(define (check-false name actual) (record! name (not actual)))

(define i1 (list 'I 1))
(define i2 (list 'I 2))
(define raw-cases
  (list
   (list 'integer (cons 'integer 3)
         (exact-const-integer 3) (exact-const-integer 3) #t)
   (list 'list-integer (cons '(list integer) '(1 2))
         (exact-const-list
          (list (exact-const-integer 1) (exact-const-integer 2)))
         (exact-const-list
          (list (exact-const-integer 1) (exact-const-integer 2))) #t)
   (list 'list-data (cons '(list data) (list i1))
         (exact-const-data-list (list i1))
         (exact-const-list (list (exact-const-data i1))) #f)
   (list 'empty-list-data (cons '(list data) '())
         (exact-const-data-list '()) (exact-const-list '()) #f)
   (list 'pair-data-data (cons '(pair data data) (cons i1 i2))
         (exact-const-pair-data i1 i2)
         (exact-const-pair (exact-const-data i1) (exact-const-data i2)) #f)
   (list 'nested-list-data
         (cons '(list (list data)) (list (list i1)))
         (exact-const-list (list (exact-const-data-list (list i1))))
         (exact-const-list
          (list (exact-const-list (list (exact-const-data i1))))) #f)
   (list 'nested-list-pair-data
         (cons '(list (pair data data)) (list (cons i1 i2)))
         (exact-const-list (list (exact-const-pair-data i1 i2)))
         (exact-const-list
          (list (exact-const-pair
                 (exact-const-data i1) (exact-const-data i2)))) #f)
   ;; With no element, the exact values happen to agree even though the raw
   ;; type alone cannot establish which input path was used.
   (list 'empty-nested-list-pair-data
         (cons '(list (pair data data)) '())
         (exact-const-list '()) (exact-const-list '()) #f)
   (list 'pair-containing-list-data
         (cons '(pair (list data) integer) (cons (list i1) 7))
         (exact-const-pair
          (exact-const-data-list (list i1)) (exact-const-integer 7))
         (exact-const-pair
          (exact-const-list (list (exact-const-data i1)))
          (exact-const-integer 7)) #f)
   (list 'array-containing-list-data
         (cons '(array (list data)) (list (list i1)))
         (exact-const-array (list (exact-const-data-list (list i1))))
         (exact-const-array
          (list (exact-const-list (list (exact-const-data i1))))) #f)
   (list 'array-containing-pair-data
         (cons '(array (pair data data)) (list (cons i1 i2)))
         (exact-const-array (list (exact-const-pair-data i1 i2)))
         (exact-const-array
          (list (exact-const-pair
                 (exact-const-data i1) (exact-const-data i2)))) #f)
   (list 'deep-array-list-pair-data
         (cons '(array (list (pair data data)))
               (list (list (cons i1 i2))))
         (exact-const-array
          (list (exact-const-list
                 (list (exact-const-pair-data i1 i2)))))
         (exact-const-array
          (list (exact-const-list
                 (list (exact-const-pair
                        (exact-const-data i1)
                        (exact-const-data i2)))))) #f)))

(for-each
 (lambda (entry)
   (let* ((name (car entry))
          (raw (cadr entry))
          (text-expected (caddr entry))
          (flat-expected (cadddr entry))
          (unambiguous? (car (cddddr entry)))
          (text-term (smt-normalize-text-term (vector 'con raw)))
          (flat-term (smt-normalize-flat-term (vector 'con raw))))
     (check-equal (list name 'text)
                  (and text-term (vector-ref text-term 1)) text-expected)
     (check-equal (list name 'flat)
                  (and flat-term (vector-ref flat-term 1)) flat-expected)
     (check-equal (list name 'boundary)
                  (uplc-constant-origin-unambiguous? raw) unambiguous?)
     (if unambiguous?
         (check-true (list name 'checked-raw)
                     (compile-succeeds 80 '() (vector 'con raw)))
         (check-false (list name 'checked-raw)
                      (compile-succeeds 80 '() (vector 'con raw))))))
 raw-cases)

(define (decode-term hex)
  (let-values (((version term)
                (flat-decode-program (hex->bytevector hex))))
    (unless (equal? version (vector 1 1 0))
      (error 'decode-term "unexpected version" version))
    term))
(define (compiled-status compiled)
  (and compiled
       (let ((result (solve-compiled-query compiled)))
         (and result (z3-result-status result)))))

;; These three programs make nested list specialization observable with
;; ListData after direct use, HeadList, and FstPair respectively.
(define observable-flat-cases
  (list
   (cons 'direct "010100374e97ae1101010001")
   (cons 'nested "010100374e6ae852f5bd70c101010001")
   (cons 'under-pair "010100374e6aae752f7b5eb8830101000701")))
(for-each
 (lambda (entry)
   (let ((name (car entry)) (term (decode-term (cdr entry))))
     (check-equal (list name 'text-success)
                  (compiled-status (smt-compile-succeeds 180 '() term)) 'sat)
     (check-equal (list name 'text-error)
                  (compiled-status (smt-compile-error 180 '() term)) 'unsat)
     (check-equal (list name 'flat-success)
                  (compiled-status
                   (smt-compile-flat-succeeds 180 '() term)) 'unsat)
     (check-equal (list name 'flat-error)
                  (compiled-status
                   (smt-compile-flat-error 180 '() term)) 'sat)))
 observable-flat-cases)

(display "audit-flat-constant-provenance-matrix: ")
(display checks)
(display " checks, ")
(display (length failures))
(display " failures")
(newline)
(unless (null? failures)
  (error 'audit-flat-constant-provenance-matrix (reverse failures)))
