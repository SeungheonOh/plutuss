;;; End-to-end native-recursion demo for the checked UPLC -> SMT compiler.
;;;
;;; This is one ordinary, fully named UPLC AST.  There are no pre-extracted
;;; Scheme functions or hand-written SMT definitions: `smt-compile-bool-true`
;;; closure-converts it, discovers the finite call targets, compiles every UPLC
;;; body once, and emits dependency-ordered `define-fun`/`define-funs-rec`
;;; components automatically.
;;;
;;; Run from the repository root with:
;;;   CHEZSCHEMELIBDIRS=src:vendor/chez-srfi \
;;;     chez --script example-smt-native-recursion.ss

(import (chezscheme)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt syntax)
        (prefix (plutuss smt compiler query) query:)
        (prefix (plutuss smt compiler validation) validation:))

;; Keep the demo bounded when recursive SMT reasoning is inconclusive.  The
;; compilation metrics are printed before the solver is invoked.
(z3-command "z3 -T:30 -smt2 -in")

(define (variable name) (vector 'var name))
(define (lambda-term name body) (vector 'lam name body))
(define (apply-term function argument) (vector 'app function argument))
(define (delay-term term) (vector 'delay term))
(define (force-term term) (vector 'force term))

(define (apply-all function arguments)
  (fold-left apply-term function arguments))

(define (force-n count term)
  (if (= count 0)
      term
      (force-n (- count 1) (force-term term))))

(define (builtin-call name arguments)
  (let ((descriptor (builtin-lookup name)))
    (unless descriptor (error 'builtin-call "unknown builtin" name))
    (apply-all
     (force-n (bdesc-forces descriptor) (vector 'builtin descriptor))
     arguments)))

(define (integer-term value) (vector 'con (cons 'integer value)))
(define (boolean-term value) (vector 'con (cons 'bool value)))

;; Plutarch's pfixHoisted UPLC shape:
;;   \f. (\x. f (\v. x x v)) (\x. f (\v. x x v))
(define pfix-hoisted
  (let ((half
         (lambda ()
           (lambda-term
            "x"
            (apply-term
             (variable "f")
             (lambda-term
              "v"
              (apply-term
               (apply-term (variable "x") (variable "x"))
               (variable "v"))))))))
    (lambda-term "f" (apply-term (half) (half)))))

(define (lazy-if condition yes no)
  (force-term
   (builtin-call
    "ifThenElse"
    (list condition (delay-term yes) (delay-term no)))))

(define (list-null? xs) (builtin-call "nullList" (list xs)))
(define (list-head xs) (builtin-call "headList" (list xs)))
(define (list-tail xs) (builtin-call "tailList" (list xs)))

(define length-functional
  (lambda-term
   "self"
   (lambda-term
    "xs"
    (lazy-if
     (list-null? (variable "xs"))
     (integer-term 0)
     (builtin-call
      "addInteger"
      (list
       (integer-term 1)
       (apply-term
        (variable "self")
        (list-tail (variable "xs")))))))))

(define sorted-functional
  (lambda-term
   "self"
   (lambda-term
    "xs"
    (lazy-if
     (list-null? (variable "xs"))
     (boolean-term #t)
     (lazy-if
      (list-null? (list-tail (variable "xs")))
      (boolean-term #t)
      (lazy-if
       (builtin-call
        "lessThanEqualsInteger"
        (list
         (list-head (variable "xs"))
         (list-head (list-tail (variable "xs")))))
       (apply-term
        (variable "self")
        (list-tail (variable "xs")))
       (boolean-term #f)))))))

;; Bind both recursive functions inside UPLC, then ask for the lazy UPLC
;; equivalent of: sorted n = true /\ length n = 10.
(define symbolic-n (smt-parameter 1))
(define program
  (apply-term
   (lambda-term
    "length"
    (apply-term
     (lambda-term
      "sorted"
      (lazy-if
       (apply-term (variable "sorted") symbolic-n)
       (builtin-call
        "equalsInteger"
        (list
         (apply-term (variable "length") symbolic-n)
         (integer-term 10)))
       (boolean-term #f)))
     (apply-term pfix-hoisted sorted-functional)))
   (apply-term pfix-hoisted length-functional)))

(define compiled
  (smt-compile-bool-true
   500 (list (symbolic-value "n")) program))

(unless compiled
  (let* ((declarations (list (symbolic-value "n")))
         (normalized (smt-normalize-term program))
         (script
          (and normalized
               (query:script-for
                (query:expectation-bool #t) 500 declarations normalized))))
    (printf "validation: commands=~s recdefs=~s assertions=~s output=~s\n"
            (and script
                 (validation:generated-commands-safe? declarations script))
            (and script
                 (validation:generated-recursive-definitions-safe?
                  declarations script))
            (and script
                 (validation:generated-assertions-sort-safe?
                  declarations script))
            (and script
                 (validation:output-accepted? declarations script)))
    (printf "validation detail: solver-control=~s assertion-renderer=~s declaration-renderer=~s declaration-sort=~s declaration-input=~s names=~s\n"
            (and script
                 (validation:generated-solver-control-safe? script))
            (and script
                 (validation:generated-assertions-renderer-safe? script))
            (validation:declarations-renderer-safe? declarations)
            (validation:declarations-sort-safe? declarations)
            (validation:declarations-input-safe? declarations)
            (validation:declaration-names-distinct? declarations))
    (when script
      (let loop ((commands (smt-script-commands script)) (index 0))
        (unless (null? commands)
          (unless (validation:generated-command-safe?
                   declarations (car commands))
            (printf "unsafe command ~a: ~s\n" index (car commands)))
          (loop (cdr commands) (+ index 1))))))
  (error 'native-recursion-demo "checked UPLC compilation failed"))

(let* ((commands
        (smt-script-commands (compiled-query-script-copy compiled)))
       (recursive-groups
        (filter
         (lambda (command)
           (eq? (smt-command-tag command) 'define-funs-rec))
         commands))
       (recursive-function-count
        (apply +
               (map
                (lambda (group)
                  (length (smt-command-recursive-declarations group)))
                recursive-groups)))
       (acyclic-function-count
        (length
         (filter
          (lambda (command)
            (eq? (smt-command-tag command) 'define-fun))
          commands)))
       (smt-bytes (string-length (compiled-query-smtlib compiled))))
  (display "native recursive groups: ")
  (write (length recursive-groups))
  (newline)
  (display "generated recursive functions: ")
  (write recursive-function-count)
  (newline)
  (display "generated acyclic functions: ")
  (write acyclic-function-count)
  (newline)
  (display "SMT-LIB bytes: ")
  (write smt-bytes)
  (newline)
  (let ((result (solve-compiled-query compiled)))
    (display "Z3 status: ")
    (write (and result (z3-result-status result)))
    (newline)))
