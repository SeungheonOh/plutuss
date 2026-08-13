;;; A captured pfixHoisted function: the recursive body closes over `step`.
(import (chezscheme)
        (plutuss builtins)
        (plutuss smt compiler)
        (plutuss smt syntax)
        (prefix (plutuss smt compiler recursion) recursion:)
        (prefix (plutuss smt compiler query) query:)
        (prefix (plutuss smt compiler validation) validation:))

(define (var name) (vector 'var name))
(define (lam name body) (vector 'lam name body))
(define (app f x) (vector 'app f x))
(define (delay x) (vector 'delay x))
(define (force x) (vector 'force x))
(define (apps f xs) (fold-left app f xs))
(define (force-n n x) (if (= n 0) x (force-n (- n 1) (force x))))
(define (builtin-call name xs)
  (let ((builtin (builtin-lookup name)))
    (apps (force-n (bdesc-forces builtin) (vector 'builtin builtin)) xs)))
(define (integer n) (vector 'con (cons 'integer n)))
(define (lazy-if condition yes no)
  (force (builtin-call "ifThenElse"
                       (list condition (delay yes) (delay no)))))

(define pfix-hoisted
  (let ((half
         (lam "x"
              (app (var "f")
                   (lam "v" (app (app (var "x") (var "x"))
                                  (var "v")))))))
    (lam "f" (app half half))))

(define functional
  (lam "self"
       (lam "xs"
            (lazy-if
             (builtin-call "nullList" (list (var "xs")))
             (integer 0)
             (builtin-call
              "addInteger"
              (list (var "step")
                    (app (var "self")
                         (builtin-call "tailList" (list (var "xs"))))))))))

(define program
  (app
   (lam "step"
        (builtin-call
         "equalsInteger"
         (list
          (app (app pfix-hoisted functional) (smt-parameter 2))
          (integer 10))))
   (smt-parameter 1)))

(define compiled
  (smt-compile-bool-true
   400 (list (symbolic-integer "step") (symbolic-value "xs")) program))
(unless compiled
  (let* ((declarations
          (list (symbolic-integer "step") (symbolic-value "xs")))
         (normalized (smt-normalize-term program))
         (plan (and normalized (recursion:native-recursion-discover normalized)))
         (script
          (and normalized
               (query:script-for
                (query:expectation-bool #t) 400 declarations normalized))))
    (printf "normalized: ~s, points: ~s, input: ~s, output: ~s\n"
            (and normalized #t)
            (and plan (length (recursion:native-recursion-plan-bindings plan)))
            (and normalized
                 (validation:input-accepted? declarations normalized))
            (and script
                 (validation:output-accepted? declarations script)))
    (printf "commands=~s recdefs=~s assertions=~s\n"
            (and script
                 (validation:generated-commands-safe? declarations script))
            (and script
                 (validation:generated-recursive-definitions-safe?
                  declarations script))
            (and script
                 (validation:generated-assertions-sort-safe?
                  declarations script))))
  (error 'native-capture-smoke "captured recursion rejected"))
(let* ((commands
        (smt-script-commands (compiled-query-script-copy compiled)))
       (groups
        (filter (lambda (command)
                  (eq? (smt-command-tag command) 'define-funs-rec))
                commands))
       (result (solve-compiled-query compiled)))
  (display "captured native recursive groups: ")
  (write (length groups))
  (newline)
  (display "Z3 status: ")
  (write (and result (z3-result-status result)))
  (newline))
