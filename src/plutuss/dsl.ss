;;; (plutuss dsl) -- UPLC syntax plus the native evaluator facade.
(library (plutuss dsl)
  (export uplc uplc-program uplc-pretty uplc-eval uplc-run hex ->bytes
          define-uplc-syntax
          lam con builtin constr I B List Map Constr
          integer bytestring bool unit data pair)
  (import (chezscheme)
          (plutuss builtins)
          (plutuss frontend)
          (plutuss machine)
          (plutuss output)
          (plutuss dsl core))

  (define (uplc-eval ast) (machine-run (name->debruijn ast)))

  (define (string->sexp s)
    (let ((p (open-input-string s)))
      (read p)))

  (define (uplc-pretty ast) (pretty-print (string->sexp (pretty-term ast))))

  (define (uplc-run ast)
    (pretty-program (vector 1 1 0) (uplc-eval ast)))

  (set-uplc-builtin-resolver!
   (lambda (name)
     (or (builtin-lookup (symbol->string name))
         (error 'uplc "unknown builtin" name)))))
