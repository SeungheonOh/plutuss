#!/usr/bin/env chez --script
(import (chezscheme)
        (plutuss builtins)
        (plutuss dsl)
        (plutuss flat)
        (plutuss frontend)
        (plutuss machine)
        (plutuss refine))

(define checks 0)
(define failures 0)

(define (check name condition)
  (set! checks (+ checks 1))
  (unless condition
    (set! failures (+ failures 1))
    (printf "FAIL: ~a\n" name)))

(define version (vector 1 1 0))

(define (encode-builtin representation)
  (flat-encode-program version (vector 'builtin representation)))

(define (roundtrip bytes)
  (let-values (((decoded-version decoded-term)
                (flat-decode-program bytes)))
    (flat-encode-program decoded-version decoded-term)))

(define (flat-builtin-failure? representation expected-message)
  (guard
   (condition
    ((and (assertion-violation? condition)
          (who-condition? condition)
          (eq? (condition-who condition) 'flat-encode-program)
          (message-condition? condition)
          (string=? (condition-message condition) expected-message)
          (irritants-condition? condition)
          (equal? (condition-irritants condition)
                  (list representation)))
     #t)
    (else #f))
   (encode-builtin representation)
   #f))

(define/refined (plus-one (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:total
  [(builtin addInteger) x (con integer 1)])

(define expected-42 (vector 'con (cons 'integer 42)))
(check "refined application concretely evaluates before serialization"
       (equal?
        (uplc-eval
         (refined-apply plus-one (list (uplc (con integer 41)))))
        expected-42))

(define refined-term (refined-function-term plus-one))
(define snapshot-builtin
  (vector-ref
   (vector-ref
    (vector-ref
     (vector-ref refined-term 2)
     1)
    1)
   1))
(check "refined snapshot stores the immutable builtin symbol"
       (eq? snapshot-builtin 'addInteger))

(define descriptor (builtin-lookup "addInteger"))
(define immutable-name
  (string->immutable-string (string-copy "addInteger")))
(define mutable-name (string-copy "addInteger"))
(define descriptor-bytes (encode-builtin descriptor))
(define symbol-bytes (encode-builtin 'addInteger))
(define immutable-string-bytes (encode-builtin immutable-name))
(define mutable-string-bytes (encode-builtin mutable-name))
(define mutable-input-preserved? (string=? mutable-name "addInteger"))
(check "builtin representations encode to identical bytes"
       (and (bytevector=? descriptor-bytes symbol-bytes)
            (bytevector=? descriptor-bytes immutable-string-bytes)
            (bytevector=? descriptor-bytes mutable-string-bytes)))

(define refined-bytes
  (flat-encode-program
   version
   (name->debruijn (refined-function-term plus-one))))
(define-values (decoded-version decoded-function)
  (flat-decode-program refined-bytes))
(check "decoded refined artifact concretely applies to 41"
       (equal?
        (machine-run
         (vector 'app
                 decoded-function
                 (vector 'con (cons 'integer 41))))
        expected-42))
(check "decoded refined artifact re-encodes byte-identically"
       (bytevector=?
        refined-bytes
        (flat-encode-program decoded-version decoded-function)))

(define mutable-bytes-copy (bytevector-copy mutable-string-bytes))
(string-set! mutable-name 0 #\X)
(check "mutable caller input is preserved and cannot alias artifact bytes"
       (and mutable-input-preserved?
            (bytevector=? mutable-string-bytes mutable-bytes-copy)
            (bytevector=? mutable-bytes-copy
                          (roundtrip mutable-string-bytes))))

(check "unknown builtin names fail atomically in the Flat phase"
       (and
        (flat-builtin-failure?
         'notAPlutusBuiltin
         "unknown builtin in Flat term")
        (flat-builtin-failure?
         (string-copy "notAPlutusBuiltin")
         "unknown builtin in Flat term")))
(check "invalid builtin objects fail atomically in the Flat phase"
       (flat-builtin-failure?
        (vector 'not-a-builtin)
        "invalid builtin representation in Flat term"))

(when (> failures 0)
  (error 'refinement-artifact-parity "checks failed" failures checks))

(printf "refinement-artifact-parity: ~a checks passed\n" checks)
