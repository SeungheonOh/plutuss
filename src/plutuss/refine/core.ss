;;; Immutable core data for the production refinement checker.
;;;
;;; This module deliberately knows nothing about Z3 or the symbolic compiler.
;;; It snapshots ordinary UPLC syntax and stores refinement metadata in sealed
;;; records.  Every stored program is already ordinary UPLC; refinement
;;; metadata never enters the product compiler.
(library (plutuss refine core)
  (export
   current-refinement-fuel
   refinement-kind? normalize-refinement-kind refinement-kinds
   refinement-binding? make-refinement-binding
   refinement-binding-name refinement-binding-kind
   refinement-predicate? make-refinement-predicate
   refinement-predicate-name refinement-predicate-bindings
   refinement-predicate-term refinement-predicate-fuel
   refinement-predicate-fingerprint
   refinement-clause? make-refinement-clause
   refinement-clause-predicate refinement-clause-arguments
   refinement-effect? refinement-effect-total refinement-effect-may-error
   make-refinement-effect-errors-when refinement-effect-tag
   refinement-effect-error-clause
   refinement-contract? make-refinement-contract
   refinement-contract-inputs refinement-contract-requires
   refinement-contract-result refinement-contract-ensures
   refinement-contract-effect
   refined-definition? make-refined-definition
   refined-definition-name refined-definition-contract
   refined-definition-term refined-definition-fuel
   refined-definition-fingerprint
   snapshot-datum snapshot-uplc-term
   uplc-lambda* uplc-apply*
   uplc-term-free-names
   refinement-object-fingerprint)
  (import (chezscheme)
          (plutuss builtins))

  (define current-refinement-fuel (make-parameter 5000))

  ;;; ---- snapshots ------------------------------------------------------

  (define (snapshot-datum value)
    (let ((active (make-eq-hashtable)))
      (define (enter! object who)
        (when (hashtable-ref active object #f)
          (assertion-violation who "cyclic data is not accepted" value))
        (hashtable-set! active object #t))
      (define (leave! object) (hashtable-delete! active object))
      (define (copy current)
        (cond
         ;; The ordinary runtime DSL stores a bdesc whose `name` field is a
         ;; mutable Scheme string.  Canonicalize it to an immutable symbol so
         ;; neither caller aliases nor record access can alter a stored
         ;; refinement program.  Both the CEK machine and SMT normalizer accept
         ;; this ordinary builtin representation.
         ((bdesc? current)
          (string->symbol (bdesc-name current)))
         ((pair? current)
          (enter! current 'snapshot-datum)
          (let ((result (cons (copy (car current)) (copy (cdr current)))))
            (leave! current)
            result))
         ((vector? current)
          (enter! current 'snapshot-datum)
          (let ((result
                 (apply immutable-vector
                        (map copy (vector->list current)))))
            (leave! current)
            result))
         ((bytevector? current)
          (let* ((length (bytevector-length current))
                 (result (make-bytevector length)))
            (bytevector-copy! current 0 result 0 length)
            result))
         ((string? current)
          (substring current 0 (string-length current)))
         (else current)))
      (copy value)))

  (define snapshot-uplc-term snapshot-datum)

  ;;; ---- canonical fingerprints ---------------------------------------

  (define (object->written-string value)
    (let ((port (open-output-string)))
      (write value port)
      (get-output-string port)))

  ;; A content key, not a cryptographic identity.  Collision-resistant cache
  ;; keys additionally compare the canonical payload for equality.
  (define (fnv1a-64 text)
    (let loop ((index 0) (hash #xcbf29ce484222325))
      (if (= index (string-length text))
          (number->string hash 16)
          (loop (+ index 1)
                (bitwise-and
                 #xffffffffffffffff
                 (* (bitwise-xor hash (char->integer (string-ref text index)))
                    #x100000001b3))))))

  (define (refinement-object-fingerprint value)
    (fnv1a-64 (object->written-string value)))

  ;;; ---- names and kinds -----------------------------------------------

  (define private-refinement-kinds
    '(integer bool bytestring string unit data list data-list
      pair-data-list pair pair-data array constructor any))

  (define (fresh-refinement-kinds)
    (map values private-refinement-kinds))

  ;; Chez permits mutation of quoted pairs.  Never expose the private list used
  ;; by validation; each imported identifier reference receives a fresh spine.
  (define-syntax refinement-kinds
    (identifier-syntax (fresh-refinement-kinds)))

  (define (refinement-kind? value)
    (and (symbol? value) (memq value private-refinement-kinds) #t))

  (define (normalize-refinement-kind value)
    (let ((kind value))
      (unless (refinement-kind? kind)
        (assertion-violation 'normalize-refinement-kind
                             "unknown refinement kind" value))
      kind))

  (define (normalize-name value who)
    (let ((name
           (cond ((symbol? value) value)
                 ((string? value) (string->symbol value))
                 (else
                  (assertion-violation who
                                       "expected a symbol or string name"
                                       value)))))
      (when (zero? (string-length (symbol->string name)))
        (assertion-violation who "empty names are not accepted" value))
      name))

  (define (ensure-positive-fuel value who)
    (unless (and (integer? value) (exact? value) (> value 0))
      (assertion-violation who "fuel must be a positive exact integer" value))
    value)

  (define (duplicates values)
    (let loop ((remaining values) (seen '()) (result '()))
      (cond
       ((null? remaining) (reverse result))
       ((memq (car remaining) seen)
        (loop (cdr remaining) seen (cons (car remaining) result)))
       (else
        (loop (cdr remaining) (cons (car remaining) seen) result)))))

  ;;; ---- bindings ------------------------------------------------------

  (define-record-type (refinement-binding %make-refinement-binding
                                          refinement-binding?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable name %refinement-binding-name)
     (immutable kind %refinement-binding-kind)))

  (define (make-refinement-binding name kind)
    (%make-refinement-binding
     (normalize-name name 'make-refinement-binding)
     (normalize-refinement-kind kind)))

  (define (refinement-binding-name binding)
    (%refinement-binding-name binding))
  (define (refinement-binding-kind binding)
    (%refinement-binding-kind binding))

  (define (validate-bindings bindings who)
    (unless (and (list? bindings) (andmap refinement-binding? bindings))
      (assertion-violation who
                           "expected a proper list of refinement bindings"
                           bindings))
    (let ((repeated (duplicates (map refinement-binding-name bindings))))
      (unless (null? repeated)
        (assertion-violation who "duplicate binding names" repeated)))
    bindings)

  ;;; ---- UPLC traversal ------------------------------------------------

  (define (uplc-lambda* names body)
    (fold-right
     (lambda (name inner)
       (immutable-vector 'lam (symbol->string (normalize-name name 'uplc-lambda*))
                         inner))
     (snapshot-uplc-term body)
     names))

  (define (uplc-apply* function arguments)
    (fold-left
     (lambda (current argument)
       (immutable-vector 'app current argument))
     function arguments))

  (define (union-symbols left right)
    (fold-left (lambda (result item)
                 (if (memq item result) result (cons item result)))
               left right))

  (define (remove-symbol value values)
    (filter (lambda (item) (not (eq? value item))) values))

  (define (uplc-term-free-names term)
    (let ((active (make-eq-hashtable)))
      (define (walk current bound)
        (cond
         ((not (vector? current))
          (assertion-violation 'uplc-term-free-names
                               "expected ordinary UPLC syntax"
                               current))
         (else
          (when (hashtable-ref active current #f)
            (assertion-violation 'uplc-term-free-names
                                 "cyclic UPLC term" term))
          (hashtable-set! active current #t)
          (let ((result
                 (case (and (> (vector-length current) 0)
                            (vector-ref current 0))
                   ((var)
                    (unless (= (vector-length current) 2)
                      (assertion-violation 'uplc-term-free-names
                                           "malformed var" current))
                    (let ((name (vector-ref current 1)))
                      (cond
                       ((integer? name)
                        ;; Refinement descriptors are sourced through the
                        ;; existing named `(plutuss dsl)` representation.  Its
                        ;; deployment path (`name->debruijn`) cannot consume a
                        ;; mixed raw index even when that index looks locally
                        ;; bound.  Compiler-owned outer parameters are inserted
                        ;; later as the distinct private `smt-param` node.
                        (assertion-violation
                         'uplc-term-free-names
                         "raw numeric de Bruijn variables are not accepted"
                         current))
                       ((string? name)
                        (let ((symbol (string->symbol name)))
                          (if (memq symbol bound) '() (list symbol))))
                       (else
                        (assertion-violation 'uplc-term-free-names
                                             "malformed variable name"
                                             current)))))
                   ((lam)
                    (unless (= (vector-length current) 3)
                      (assertion-violation 'uplc-term-free-names
                                           "malformed lambda" current))
                    (let ((binder (vector-ref current 1)))
                      (unless (string? binder)
                        (assertion-violation 'uplc-term-free-names
                                             "lambda binder must be a string"
                                             current))
                      (walk (vector-ref current 2)
                            (cons (string->symbol binder) bound))))
                   ((app)
                    (unless (= (vector-length current) 3)
                      (assertion-violation 'uplc-term-free-names
                                           "malformed application" current))
                    (union-symbols (walk (vector-ref current 1) bound)
                                   (walk (vector-ref current 2) bound)))
                   ((delay force)
                    (unless (= (vector-length current) 2)
                      (assertion-violation 'uplc-term-free-names
                                           "malformed unary term" current))
                    (walk (vector-ref current 1) bound))
                   ((con builtin uerror)
                    (case (vector-ref current 0)
                      ((uerror)
                       (unless (= (vector-length current) 1)
                         (assertion-violation 'uplc-term-free-names
                                              "malformed error term" current)))
                      (else
                       (unless (= (vector-length current) 2)
                         (assertion-violation 'uplc-term-free-names
                                              "malformed leaf term" current))))
                    '())
                   ((constr)
                    (unless (and (= (vector-length current) 3)
                                 (integer? (vector-ref current 1))
                                 (>= (vector-ref current 1) 0)
                                 (list? (vector-ref current 2)))
                      (assertion-violation 'uplc-term-free-names
                                           "malformed constructor" current))
                    (fold-left union-symbols '()
                               (map (lambda (field) (walk field bound))
                                    (vector-ref current 2))))
                   ((case)
                    (unless (and (= (vector-length current) 3)
                                 (list? (vector-ref current 2)))
                      (assertion-violation 'uplc-term-free-names
                                           "malformed case" current))
                    (fold-left
                     union-symbols
                     (walk (vector-ref current 1) bound)
                     (map (lambda (branch) (walk branch bound))
                          (vector-ref current 2))))
                   (else
                    (assertion-violation 'uplc-term-free-names
                                         "unsupported UPLC node" current)))))
            (hashtable-delete! active current)
            result))))
      (reverse (walk term '()))))

  (define (ensure-free-names-within term allowed who)
    (let ((outside
           (filter (lambda (name) (not (memq name allowed)))
                   (uplc-term-free-names term))))
      (unless (null? outside)
        (assertion-violation who "free names outside refinement scope" outside))))

  ;;; ---- predicates and clauses ---------------------------------------

  (define-record-type (refinement-predicate %make-refinement-predicate
                                            refinement-predicate?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable name %refinement-predicate-name)
     (immutable bindings %refinement-predicate-bindings)
     (immutable term %refinement-predicate-term)
     (immutable fuel %refinement-predicate-fuel)
     (immutable fingerprint %refinement-predicate-fingerprint)))

  (define (make-refinement-predicate name bindings term . maybe-fuel)
    (when (> (length maybe-fuel) 1)
      (assertion-violation 'make-refinement-predicate
                           "expected at most one fuel argument"
                           maybe-fuel))
    (let* ((normalized-name
            (normalize-name name 'make-refinement-predicate))
           (checked-bindings
            (validate-bindings bindings 'make-refinement-predicate))
           (fuel (ensure-positive-fuel
                  (if (null? maybe-fuel)
                      (current-refinement-fuel)
                      (car maybe-fuel))
                  'make-refinement-predicate))
           ;; Predicate bodies use the same DSL as function bodies and are
           ;; stored as ordinary deployable UPLC.
           (closed (snapshot-uplc-term term)))
      (unless (null? (uplc-term-free-names closed))
        (assertion-violation 'make-refinement-predicate
                             "predicate term must be closed" closed))
      (let ((payload
             (list 'predicate normalized-name
                   (map (lambda (binding)
                          (list (refinement-binding-name binding)
                                (refinement-binding-kind binding)))
                        checked-bindings)
                   closed fuel)))
        (%make-refinement-predicate
         normalized-name (map values checked-bindings) closed fuel
         (refinement-object-fingerprint payload)))))

  (define (refinement-predicate-name predicate)
    (%refinement-predicate-name predicate))
  (define (refinement-predicate-bindings predicate)
    (map values (%refinement-predicate-bindings predicate)))
  (define (refinement-predicate-term predicate)
    (snapshot-uplc-term (%refinement-predicate-term predicate)))
  (define (refinement-predicate-fuel predicate)
    (%refinement-predicate-fuel predicate))
  (define (refinement-predicate-fingerprint predicate)
    (string-copy (%refinement-predicate-fingerprint predicate)))

  (define-record-type (refinement-clause %make-refinement-clause
                                        refinement-clause?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable predicate %refinement-clause-predicate)
     (immutable arguments %refinement-clause-arguments)))

  (define (make-refinement-clause predicate arguments)
    (unless (refinement-predicate? predicate)
      (assertion-violation 'make-refinement-clause
                           "expected a refinement predicate" predicate))
    (unless (list? arguments)
      (assertion-violation 'make-refinement-clause
                           "predicate arguments must be a proper list"
                           arguments))
    (unless (= (length arguments)
               (length (%refinement-predicate-bindings predicate)))
      (assertion-violation 'make-refinement-clause
                           "predicate arity mismatch"
                           (refinement-predicate-name predicate)
                           (length (%refinement-predicate-bindings predicate))
                           (length arguments)))
    ;; Clause arguments are ordinary DSL terms as well.
    (let ((copied (map snapshot-uplc-term arguments)))
      (for-each uplc-term-free-names copied)
      (%make-refinement-clause predicate copied)))

  (define (refinement-clause-predicate clause)
    (%refinement-clause-predicate clause))
  (define (refinement-clause-arguments clause)
    (map snapshot-uplc-term (%refinement-clause-arguments clause)))

  ;;; ---- effects and contracts ----------------------------------------

  (define-record-type (refinement-effect %make-refinement-effect
                                        refinement-effect?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable tag %refinement-effect-tag)
     (immutable error-clause %refinement-effect-error-clause)))

  (define refinement-effect-total
    (%make-refinement-effect 'total #f))
  (define refinement-effect-may-error
    (%make-refinement-effect 'may-error #f))
  (define (make-refinement-effect-errors-when clause)
    (unless (refinement-clause? clause)
      (assertion-violation 'make-refinement-effect-errors-when
                           "expected one refinement clause" clause))
    (%make-refinement-effect 'errors-when clause))
  (define (refinement-effect-tag effect) (%refinement-effect-tag effect))
  (define (refinement-effect-error-clause effect)
    (%refinement-effect-error-clause effect))

  (define-record-type (refinement-contract %make-refinement-contract
                                          refinement-contract?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable inputs %refinement-contract-inputs)
     (immutable requires %refinement-contract-requires)
     (immutable result %refinement-contract-result)
     (immutable ensures %refinement-contract-ensures)
     (immutable effect %refinement-contract-effect)))

  (define (validate-clauses clauses allowed who)
    (unless (and (list? clauses) (andmap refinement-clause? clauses))
      (assertion-violation who "expected a proper clause list" clauses))
    (for-each
     (lambda (clause)
       (for-each
        (lambda (argument) (ensure-free-names-within argument allowed who))
        (%refinement-clause-arguments clause)))
     clauses)
    clauses)

  (define (make-refinement-contract inputs requires result ensures effect)
    (let* ((checked-inputs
            (validate-bindings inputs 'make-refinement-contract))
           (input-names (map refinement-binding-name checked-inputs)))
      (unless (refinement-binding? result)
        (assertion-violation 'make-refinement-contract
                             "expected a result binding" result))
      (when (memq (refinement-binding-name result) input-names)
        (assertion-violation 'make-refinement-contract
                             "result name shadows an input"
                             (refinement-binding-name result)))
      (unless (refinement-effect? effect)
        (assertion-violation 'make-refinement-contract
                             "expected a refinement effect" effect))
      (validate-clauses requires input-names 'make-refinement-contract)
      (validate-clauses ensures
                        (cons (refinement-binding-name result) input-names)
                        'make-refinement-contract)
      (let ((error-clause (%refinement-effect-error-clause effect)))
        (when error-clause
          (validate-clauses (list error-clause) input-names
                            'make-refinement-contract)))
      (%make-refinement-contract
       (map values checked-inputs) (map values requires) result
       (map values ensures) effect)))

  (define (refinement-contract-inputs contract)
    (map values (%refinement-contract-inputs contract)))
  (define (refinement-contract-requires contract)
    (map values (%refinement-contract-requires contract)))
  (define (refinement-contract-result contract)
    (%refinement-contract-result contract))
  (define (refinement-contract-ensures contract)
    (map values (%refinement-contract-ensures contract)))
  (define (refinement-contract-effect contract)
    (%refinement-contract-effect contract))

  ;;; ---- refined definitions ------------------------------------------

  (define-record-type (refined-definition %make-refined-definition
                                         refined-definition?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable name %refined-definition-name)
     (immutable contract %refined-definition-contract)
     (immutable term %refined-definition-term)
     (immutable fuel %refined-definition-fuel)
     (immutable fingerprint %refined-definition-fingerprint)))

  (define (make-refined-definition name contract body-source
                                   . maybe-fuel)
    (when (> (length maybe-fuel) 1)
      (assertion-violation 'make-refined-definition
                           "expected at most one fuel argument"
                           maybe-fuel))
    (unless (refinement-contract? contract)
      (assertion-violation 'make-refined-definition
                           "expected a refinement contract" contract))
    (let* ((normalized-name
            (normalize-name name 'make-refined-definition))
           (fuel (ensure-positive-fuel
                  (if (null? maybe-fuel)
                      (current-refinement-fuel)
                      (car maybe-fuel))
                  'make-refined-definition))
           (body (snapshot-uplc-term body-source))
           (input-names
            (map refinement-binding-name
                 (%refinement-contract-inputs contract))))
      (ensure-free-names-within body input-names 'make-refined-definition)
      (let* ((term (uplc-lambda* input-names body))
             (effect
              (%refinement-contract-effect contract))
             (effect-clause
              (%refinement-effect-error-clause effect))
             (clause-payload
              (lambda (clause)
                (and clause
                     (list
                      (refinement-predicate-fingerprint
                       (%refinement-clause-predicate clause))
                      (%refinement-clause-arguments clause)))))
             (payload
              (list 'definition normalized-name
                    (map (lambda (binding)
                           (list (refinement-binding-name binding)
                                 (refinement-binding-kind binding)))
                         (%refinement-contract-inputs contract))
                    (refinement-binding-name
                     (%refinement-contract-result contract))
                    (refinement-binding-kind
                     (%refinement-contract-result contract))
                    (map (lambda (clause) (clause-payload clause))
                         (%refinement-contract-requires contract))
                    (map (lambda (clause) (clause-payload clause))
                         (%refinement-contract-ensures contract))
                    (%refinement-effect-tag effect)
                    (clause-payload effect-clause)
                    term fuel)))
        (%make-refined-definition
         normalized-name contract term fuel
         (refinement-object-fingerprint payload)))))

  (define (refined-definition-name definition)
    (%refined-definition-name definition))
  (define (refined-definition-contract definition)
    (%refined-definition-contract definition))
  (define (refined-definition-term definition)
    (snapshot-uplc-term (%refined-definition-term definition)))
  (define (refined-definition-fuel definition)
    (%refined-definition-fuel definition))
  (define (refined-definition-fingerprint definition)
    (string-copy (%refined-definition-fingerprint definition))))
