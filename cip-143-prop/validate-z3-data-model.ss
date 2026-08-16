;;; Read a Z3 `(get-model)` response from stdin, recover its sole Data
;;; declaration, and replay that witness with the real CEK evaluator.
;;;
;;; This is intentionally a small experiment helper, not a general SMT model
;;; parser.  It supports only the constructor and sequence terms Z3 emits for
;;; the WSC existential benchmark.
(import (chezscheme)
        (plutuss)
        (cip143 artifact)
        (cip143 predicate)
        (cip143 uplc-script-context))

(define production-script-path
  "cip-143-prop/wsc-poc/generated/scripts/unapplied/prod/programmableLogicGlobal.json")
(define protocol-params-currency (make-bytevector 28 #x10))
(define coerce-invalid-bytes?
  (let ((value (getenv "CIP143_COERCE_INVALID_BYTES")))
    (and value
         (or (string=? value "1")
             (string-ci=? value "true")))))
(define invalid-byte-values '())

(define (byte-list->bytevector values)
  (u8-list->bytevector
   (map
    (lambda (value)
      (if (and (integer? value) (<= 0 value) (<= value 255))
          value
          (begin
            (set! invalid-byte-values (cons value invalid-byte-values))
            (if coerce-invalid-bytes?
                (mod value 256)
                (assertion-violation
                 'validate-z3-data-model
                 "model contains a non-byte ByteString element"
                 value)))))
    values)))

(define (app function argument) (vector 'app function argument))
(define (data-constant datum) (vector 'con (cons 'data datum)))

(define (read-all port)
  (let loop ((result '()))
    (let ((next (read port)))
      (if (eof-object? next)
          (reverse result)
          (loop (cons next result))))))

(define (operator-name expression)
  (and (pair? expression)
       (symbol? (car expression))
       (symbol->string (car expression))))

(define (lookup environment name)
  (let ((entry (assq name environment)))
    (if entry
        (cdr entry)
        (assertion-violation 'validate-z3-data-model
                             "unbound SMT model symbol" name))))

(define (eval-model expression environment)
  (cond
   ((integer? expression) expression)
   ((symbol? expression)
    (case expression
      ((DNil DPNil) '())
      (else (lookup environment expression))))
   ((pair? expression)
    (let ((operator (operator-name expression)))
      (cond
       ((and operator (string=? operator "let"))
        ;; SMT-LIB let bindings are simultaneous.
        (let* ((bindings (cadr expression))
               (values
                (map (lambda (binding)
                       (cons (car binding)
                             (eval-model (cadr binding) environment)))
                     bindings)))
          (eval-model (caddr expression) (append values environment))))
       ((and operator (string=? operator "-"))
        (- (eval-model (cadr expression) environment)))
       ((and operator (string=? operator "DConstr"))
        (list 'Constr
              (eval-model (cadr expression) environment)
              (eval-model (caddr expression) environment)))
       ((and operator (string=? operator "DMap"))
        (list 'Map (eval-model (cadr expression) environment)))
       ((and operator (string=? operator "DList"))
        (list 'List (eval-model (cadr expression) environment)))
       ((and operator (string=? operator "DI"))
        (list 'I (eval-model (cadr expression) environment)))
       ((and operator (string=? operator "DB"))
        (list 'B
              (byte-list->bytevector
               (eval-model (cadr expression) environment))))
       ((and operator (string=? operator "DCons"))
        (cons (eval-model (cadr expression) environment)
              (eval-model (caddr expression) environment)))
       ((and operator (string=? operator "DPCons"))
        (cons (cons (eval-model (cadr expression) environment)
                    (eval-model (caddr expression) environment))
              (eval-model (cadddr expression) environment)))
       ((and operator (string=? operator "seq.unit"))
        (list (eval-model (cadr expression) environment)))
       ((and operator (string=? operator "seq.++"))
        (apply append
               (map (lambda (part) (eval-model part environment))
                    (cdr expression))))
       ((and operator (string=? operator "as")
             (eq? (cadr expression) 'seq.empty))
        '())
       (else
        (assertion-violation 'validate-z3-data-model
                             "unsupported SMT model expression"
                             expression)))))
   (else
    (assertion-violation 'validate-z3-data-model
                         "unsupported SMT model atom" expression))))

(define (data-definition? form)
  (and (list? form)
       (= (length form) 5)
       (eq? (car form) 'define-fun)
       (null? (caddr form))
       (eq? (cadddr form) 'Data)))

(define (nullary-bytes-definition? form)
  (and (list? form)
       (= (length form) 5)
       (eq? (car form) 'define-fun)
       (null? (caddr form))
       (equal? (cadddr form) '(Seq Int))))

(define policy-model-name
  (string->symbol "$u$112_111_108_105_99_121_95_105_100"))
(define token-model-name
  (string->symbol "$u$116_111_107_101_110_95_110_97_109_101"))

(define (model-definition model name predicate)
  (find
   (lambda (form)
     (and (predicate form) (eq? (cadr form) name)))
   model))

(define (data-value-response? form)
  (and (list? form)
       (= (length form) 1)
       (let ((binding (car form)))
         (and (list? binding)
              (= (length binding) 2)
              (symbol? (car binding))))))

(define (data-outer-shape datum)
  (case (car datum)
    ((Constr) (list 'Constr (cadr datum) (length (caddr datum))))
    ((List Map) (list (car datum) (length (cadr datum))))
    ((I) (list 'I))
    ((B) (list 'B (bytevector-length (cadr datum))))
    (else (list 'unknown))))

(define (constructor-fields datum) (caddr datum))
(define (constructor-field datum index)
  (list-ref (constructor-fields datum) index))
(define (data-list-items datum) (cadr datum))
(define (data-integer datum) (cadr datum))

(define (tx-in-resolved tx-in)
  (constructor-field tx-in 1))

(define (tx-out-payment-credential tx-out)
  (constructor-field (constructor-field tx-out 0) 0))

(define (tx-out-inline-datum tx-out)
  (constructor-field (constructor-field tx-out 2) 0))

(define (print-wsc-balance-routing witness)
  (let* ((context-fields (constructor-fields witness))
         (tx-info-fields
          (constructor-fields (list-ref context-fields 0)))
         (redeemer-fields
          (constructor-fields (list-ref context-fields 1)))
         (inputs (data-list-items (list-ref tx-info-fields 0)))
         (reference-inputs
          (data-list-items (list-ref tx-info-fields 1)))
         (outputs (data-list-items (list-ref tx-info-fields 2)))
         (params-index
          (data-integer (list-ref redeemer-fields 4)))
         (params-output
          (tx-in-resolved (list-ref reference-inputs params-index)))
         (params-fields
          (data-list-items (tx-out-inline-datum params-output)))
         (programmable-credential (list-ref params-fields 1)))
    (printf "params reference index: ~a\n" params-index)
    (printf "programmable payment credential: ~s\n"
            programmable-credential)
    (for-each
     (lambda (input index)
       (let* ((resolved (tx-in-resolved input))
              (credential (tx-out-payment-credential resolved)))
         (printf
          "input[~a] payment credential matches programmable credential: ~s; value: ~s\n"
          index (equal? credential programmable-credential)
          (constructor-field resolved 1))))
     inputs (iota (length inputs)))
    (for-each
     (lambda (output index)
       (let ((credential (tx-out-payment-credential output)))
         (printf
          "output[~a] payment credential matches programmable credential: ~s; value: ~s\n"
          index (equal? credential programmable-credential)
          (constructor-field output 1))))
     outputs (iota (length outputs)))
    (printf "mint value: ~s\n" (list-ref tx-info-fields 4))
    (printf "transfer proof indices: ~s\n"
            (map data-integer
                 (data-list-items (list-ref redeemer-fields 0))))
    (printf "mint proof constructor tags: ~s\n"
            (map cadr
                 (data-list-items (list-ref redeemer-fields 3))))))

(let* ((forms (read-all (current-input-port)))
       (status (and (pair? forms) (car forms)))
       (model (and (pair? (cdr forms)) (cadr forms))))
  (unless (eq? status 'sat)
    (assertion-violation 'validate-z3-data-model
                         "expected a satisfiable Z3 response" status))
  (unless (list? model)
    (assertion-violation 'validate-z3-data-model
                         "expected a Z3 model" model))
  (let* ((definition (find data-definition? model))
         (witness-expression
          (cond
           (definition (list-ref definition 4))
           ((data-value-response? model) (cadar model))
           (else #f))))
    (unless witness-expression
      (assertion-violation 'validate-z3-data-model
                           "response has no Data value" model))
    (let* ((policy-definition
            (model-definition
             model policy-model-name nullary-bytes-definition?))
           (token-definition
            (model-definition
             model token-model-name nullary-bytes-definition?))
           (policy-id
            (and policy-definition
                 (byte-list->bytevector
                  (eval-model (list-ref policy-definition 4) '()))))
           (token-name
            (and token-definition
                 (byte-list->bytevector
                  (eval-model (list-ref token-definition 4) '()))))
           (witness (eval-model witness-expression '()))
           (program (cdr (text-envelope-program production-script-path)))
           (configured
            (app program
                 (data-constant (list 'B protocol-params-currency)))))
      (unless (and policy-id token-name)
        (assertion-violation
         'validate-z3-data-model
         "response has no explicit policy/token values"))
      (printf "policy id: ~s\n" policy-id)
      (printf "token name: ~s\n" token-name)
      (when (pair? invalid-byte-values)
        (printf "coerced non-byte SMT elements modulo 256: ~s\n"
                (reverse invalid-byte-values)))
      (printf "recovered context: ~s\n" witness)
      (printf "recovered outer shape: ~s\n" (data-outer-shape witness))
      (when (eq? (car witness) 'Constr)
        (printf "recovered top-level field shapes: ~s\n"
                (map data-outer-shape (caddr witness))))
      (when (and (eq? (car witness) 'Constr)
                 (= (length (caddr witness)) 3)
                 (eq? (caar (caddr witness)) 'Constr))
        (let ((tx-info-fields (caddr (car (caddr witness)))))
          (when (= (length tx-info-fields) 16)
            (printf "recovered TxInfo field shapes: ~s\n"
                    (map data-outer-shape tx-info-fields))
            (guard
             (condition
              (else
               (printf "WSC balance-routing decode failed: ~s\n"
                       condition)))
             (print-wsc-balance-routing witness)))))
      (flush-output-port (current-output-port))
      (let ((shape-result
             (guard
              (condition
               (else
                (list 'rejected-with
                      (if (message-condition? condition)
                          (condition-message condition)
                          condition))))
              (uplc-eval
               (wsc-transfer-script-context-valid?
                (data-constant witness))))))
        (printf "WSC-relevant Plutus-V3 shape result: ~s\n" shape-result))
      (let ((programmable-result
             (guard
              (condition
               (else
                (list 'rejected-with
                      (if (message-condition? condition)
                          (condition-message condition)
                          condition))))
              (uplc-eval
               (programmable-during-execution?
                (data-constant witness)
                (vector 'con (cons 'bytestring policy-id)))))))
        (printf "UPLC programmable-during-execution result: ~s\n"
                programmable-result))
      (let ((shortfall-result
             (guard
              (condition
               (else
                (list 'rejected-with
                      (if (message-condition? condition)
                          (condition-message condition)
                          condition))))
              (uplc-eval
               (programmable-token-explicit-output-shortfall?
                (data-constant witness)
                (vector 'con (cons 'bytestring policy-id))
                (vector 'con (cons 'bytestring token-name)))))))
        (printf "UPLC explicit input+mint>output result: ~s\n"
                shortfall-result))
      (guard
       (condition
        (else
         (printf "production WSC CEK replay raised: ~s\n" condition)
         (exit 2)))
       (let ((validator-result
              (machine-run (app configured (data-constant witness)))))
         (printf "production WSC CEK replay result: ~s\n" validator-result)
         (when (eval-fail? validator-result)
           (exit 2)))))))
