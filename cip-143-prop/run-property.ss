;;; End-to-end CIP-143 programmable-token property experiment.
;;;
;;; Usage (from the Plutuss repository root):
;;;   CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
;;;     chez --script cip-143-prop/run-property.ss no-mint native
;;;   CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
;;;     chez --script cip-143-prop/run-property.ss positive-mint bounded
(import (chezscheme)
        (plutuss)
        (plutuss smt syntax)
        (prefix (plutuss smt compiler recursion) recursion:)
        (cip143 artifact)
        (cip143 context)
        (cip143 predicate))

(z3-command "z3 -T:90 -smt2 -in")

(define production-script-path
  "cip-143-prop/wsc-poc/generated/scripts/unapplied/prod/programmableLogicGlobal.json")
(define protocol-params-currency (make-bytevector 28 #x10))
;; This constant is used only to find the integer leaves that the upstream
;; fixture generator initialized.  The UPLC property never receives it: it
;; obtains the policy from the authenticated linked-list reference datum.
(define fixture-programmable-currency (make-bytevector 28 #x1b))
(define fixture-programmable-token (bytevector #x30 #x63)) ; ASCII "0c"

(define (var name) (vector 'var name))
(define (lam name body) (vector 'lam name body))
(define (app function argument) (vector 'app function argument))
(define (delay term) (vector 'delay term))
(define (force term) (vector 'force term))
(define (data-constant datum) (vector 'con (cons 'data datum)))

(define canonical-hoisted-fix
  (let ((half
         (lam "x"
              (app (var 2)
                   (lam "v" (app (app (var 2) (var 2)) (var 1)))))))
    (lam "f" (app half half))))
(define canonical-pfix-left (lam "r" (app (var 1) (var 1))))

(define (node? term tag length)
  (and (vector? term) (= (vector-length term) length)
       (eq? (vector-ref term 0) tag)))

;; Keep UPLC semantics but hide all three Plutarch fixed-point shapes from the
;; recognizer.  `force (delay f)` is deliberately not simplified by the source
;; normalizer, so this gives an experiment-only old bounded-expansion baseline.
(define (mask-native-recursion root)
  (define (fixed-point-redex? left right)
    (or (term-alpha-eq? left canonical-hoisted-fix)
        (term-alpha-eq? left canonical-pfix-left)
        (and (node? left 'lam 3) (term-alpha-eq? left right))))
  (let walk ((term root))
    (case (vector-ref term 0)
      ((var con builtin uerror) term)
      ((delay) (delay (walk (vector-ref term 1))))
      ((force) (force (walk (vector-ref term 1))))
      ((lam) (lam (vector-ref term 1) (walk (vector-ref term 2))))
      ((app)
       (let ((left (vector-ref term 1)) (right (vector-ref term 2)))
         (app (if (fixed-point-redex? left right)
                  (force (delay (walk left)))
                  (walk left))
              (walk right))))
      ((constr)
       (vector 'constr (vector-ref term 1)
               (map walk (vector-ref term 2))))
      ((case)
       (vector 'case (walk (vector-ref term 1))
               (map walk (vector-ref term 2))))
      (else (error 'mask-native-recursion "unknown UPLC node" term)))))

(define (fixture-path case-name)
  (case case-name
    ((no-mint) "cip-143-prop/fixtures/no-mint-context.cbor.hex")
    ((positive-mint)
     "cip-143-prop/fixtures/positive-mint-context.cbor.hex")
    (else (error 'run-property "unknown case" case-name))))

(define (only-path paths label)
  (unless (= (length paths) 1)
    (error 'run-property "expected exactly one selected-token path"
           label paths))
  (car paths))

(define (paths-for-field paths field-index)
  (filter
   (lambda (path)
     (path-under-context-tx-info-field? path field-index))
   paths))

(define (case-components case-name token-mode)
  (let* ((datum (read-cbor-hex-data (fixture-path case-name)))
         (paths
          (find-asset-quantity-paths
           datum fixture-programmable-currency fixture-programmable-token))
         (input-path (only-path (paths-for-field paths 0) 'input))
         (output-path (only-path (paths-for-field paths 2) 'output))
         (mint-paths (paths-for-field paths 4))
         (expected-mint-paths (if (eq? case-name 'positive-mint) 1 0)))
    (unless (= (length mint-paths) expected-mint-paths)
      (error 'run-property "unexpected selected-token mint paths" mint-paths))
    (unless (= (length paths) (+ 2 expected-mint-paths))
      (error 'run-property "selected token also occurs outside the tested flow"
             paths))
    (let* ((ground-mode?
            (memq token-mode '(ground rebuilt-ground)))
           (quantity-declarations
            (if ground-mode?
                '()
                (append
                 (list (symbolic-integer "input_qty")
                       (symbolic-integer "output_qty"))
                 (if (= expected-mint-paths 1)
                     (list (symbolic-integer "mint_qty"))
                     '()))))
           (declarations
            (case token-mode
              ((symbolic-token)
               (append quantity-declarations
                       (list (symbolic-bytes "token_name"))))
              ((fixture-token) quantity-declarations)
              ((ground rebuilt-ground) '())
              (else (error 'run-property "unknown token mode" token-mode))))
           (replacements
            (case token-mode
              ((ground) '())
              ((rebuilt-ground)
               (map
                (lambda (path)
                  (cons
                   path
                   (vector
                    'con
                    (cons 'integer (cadr (data-ref-path datum path))))))
                (append (list input-path output-path) mint-paths)))
              (else
               (append
                (list (cons input-path (smt-parameter 1))
                      (cons output-path (smt-parameter 2)))
                (if (= expected-mint-paths 1)
                    (list (cons (car mint-paths) (smt-parameter 3)))
                    '())))))
           (context-template (data->uplc-template datum replacements))
           (token-name-parameter
            (case token-mode
              ((symbolic-token) (smt-parameter (length declarations)))
              ((fixture-token)
               (vector 'con
                       (cons 'bytestring fixture-programmable-token)))
              ((ground rebuilt-ground)
               (vector 'con
                       (cons 'bytestring fixture-programmable-token))))))
      (values datum paths declarations context-template
              token-name-parameter))))

(define (query-term context-template token-name scope)
  (let* ((program (cdr (text-envelope-program production-script-path)))
         (params (data-constant (list 'B protocol-params-currency)))
         (context-variable (var "context"))
         (validator-call
          (app (app program params) context-variable))
         (violation
          (programmable-token-violation-predicate
           context-variable token-name)))
    (app
     (lam "context"
          (case scope
            ((combined)
             ;; Call-by-value sequencing: the Boolean violation witness is
             ;; reachable only after the real withdrawal validator succeeds.
             (app (lam "validator_result" violation) validator-call))
            ((validator-only)
             (app (lam "validator_result"
                       (vector 'con (cons 'bool #t)))
                  validator-call))
            ((predicate-only) violation)
            (else (error 'query-term "unknown query scope" scope))))
     context-template)))

(define (native-binding-count normalized)
  (let ((plan (recursion:native-recursion-discover normalized)))
    (if plan
        (length (recursion:native-recursion-plan-bindings plan))
        0)))

(define (native-definition-stats compiled)
  (let ((groups 0) (functions 0))
    (for-each
     (lambda (command)
       (when (eq? (smt-command-tag command) 'define-funs-rec)
         (let ((native
                (filter
                 (lambda (declaration)
                   (let ((name (smt-recursive-declaration-name declaration)))
                     (and (>= (string-length name) 5)
                          (string=? (substring name 0 5) "$rec$"))))
                 (smt-command-recursive-declarations command))))
           (unless (null? native)
             (set! groups (+ groups 1))
             (set! functions (+ functions (length native)))))))
     (smt-script-commands (compiled-query-script-copy compiled)))
    (values groups functions)))

(define (string-index-from text needle start)
  (let ((limit (- (string-length text) (string-length needle))))
    (let loop ((index start))
      (cond ((> index limit) #f)
            ((string=? needle
                       (substring text index (+ index (string-length needle))))
             index)
            (else (loop (+ index 1)))))))

(define (print-model-value model name)
  (let ((index (string-index-from model (string-append "(define-fun " name) 0)))
    (when index
      (let ((end (min (string-length model) (+ index 160))))
        (printf "model ~a: ~a\n" name (substring model index end))))))

(define (run case-name mode token-mode scope)
  (call-with-values
   (lambda () (case-components case-name token-mode))
   (lambda (datum paths declarations context-template token-name)
     (printf "case: ~a\nmode: ~a\ntoken mode: ~a\nscope: ~a\n"
             case-name mode token-mode scope)
     (printf "fixture CBOR bytes: ~a\n"
             (bytevector-length (cbor-encode datum)))
     (printf "linked-list currency extracted by UPLC: ~a\n"
             (pretty-term
              (uplc-eval
               (transfer-directory-currency-symbol
                (data-constant datum)))))
     (for-each
      (lambda (path)
        (printf "selected-token quantity ~a = ~a\n"
                (data-path->string path) (cadr (data-ref-path datum path))))
     paths)
     (flush-output-port (current-output-port))
     (printf "building combined UPLC term...\n")
     (flush-output-port (current-output-port))
     (let* ((source (query-term context-template token-name scope))
            (_built
             (begin
               (printf "combined UPLC term built; normalizing...\n")
               (flush-output-port (current-output-port))))
            (normalize-start (real-time))
            (normalized (smt-normalize-flat-term source))
            (normalize-ms (- (real-time) normalize-start)))
       (unless normalized (error 'run-property "UPLC normalization failed"))
       (let* ((prepared
               (case mode
                 ((native) normalized)
                 ((bounded) (mask-native-recursion normalized))
                 (else (error 'run-property "unknown mode" mode))))
              (recognized (native-binding-count prepared))
              (compile-start (real-time))
              (compiled
               (compile-bool-true 100000 declarations prepared))
              (compile-ms (- (real-time) compile-start)))
         (printf "normalization ms: ~a\n" normalize-ms)
         (printf "recognized native recursion points: ~a\n" recognized)
         (printf "compiler ms: ~a\n" compile-ms)
         (unless compiled
           (printf "compile result: rejected/unresolved\n")
           (exit 2))
         (call-with-values
          (lambda () (native-definition-stats compiled))
          (lambda (groups functions)
            (printf "native UPLC groups/functions: ~a/~a\n" groups functions)))
         (printf "SMT-LIB bytes: ~a\n"
                 (string-length (compiled-query-smtlib compiled)))
         (flush-output-port (current-output-port))
         (let* ((solve-start (real-time))
                (result (solve-compiled-query compiled))
                (solve-ms (- (real-time) solve-start)))
           (printf "solver ms: ~a\n" solve-ms)
           (printf "status: ~a\n" (and result (z3-result-status result)))
           (when (and result (eq? (z3-result-status result) 'sat))
             (let ((model (z3-result-model-output result)))
               (for-each (lambda (name) (print-model-value model name))
                         '("input_qty" "output_qty" "mint_qty"
                           "token_name"))))))))))

(let* ((arguments (cdr (command-line)))
       (case-name
        (and (pair? arguments) (string->symbol (car arguments))))
       (mode
        (and (pair? arguments) (pair? (cdr arguments))
             (string->symbol (cadr arguments))))
       (token-mode
        (if (and (pair? arguments) (pair? (cdr arguments))
                 (pair? (cddr arguments)))
            (string->symbol (caddr arguments))
            'symbolic-token))
       (scope
        (if (and (pair? arguments) (pair? (cdr arguments))
                 (pair? (cddr arguments)) (pair? (cdddr arguments)))
            (string->symbol (cadddr arguments))
            'combined)))
  (unless (and case-name mode)
    (error 'run-property "expected CASE and MODE arguments"))
  (run case-name mode token-mode scope))
