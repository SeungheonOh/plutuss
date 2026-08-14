;;; One-symbol, one-Z3-run existential acceptance benchmark for SellNFT.
;;;
;;; Source artifact:
;;;   input-output-hk/CardanoLedgerApiBlaster
;;;   Tests/Scripts/SellNFT/sell_nft.flat
;;;   inspected at 5dab3c43f042b8735b6d067223baaa8d32ed28a1
;;;
;;; The Plutus V2 artifact has three leading arguments: datum, redeemer, and
;;; ScriptContext. Its redeemer is unused. The sole symbolic value is the raw
;;; ScriptContext Data argument; a minimal fixed sale datum supplies the
;;; artifact's required first argument. No context fixture or ledger shape,
;;; depth, width, collection-length, or byte-range constraint is added.
;;;
;;; Usage:
;;;   CHEZSCHEMELIBDIRS=src chez --script \
;;;     sell-nft-prop/run-exists-input.ss /path/to/sell_nft.flat
(import (chezscheme)
        (plutuss)
        (plutuss smt syntax)
        (plutuss smt solver)
        (prefix (plutuss smt compiler recursion) recursion:))

(define arguments (cdr (command-line)))
(unless (= (length arguments) 1)
  (error 'run-exists-input "expected exactly one sell_nft.flat path"))
(define artifact-path (car arguments))

(define (read-hex-file path)
  (hex->bytevector
   (list->string
    (filter
     (lambda (character) (not (char-whitespace? character)))
     (string->list (call-with-input-file path get-string-all))))))

(define (flat-bytes path)
  ;; The repository stores lower-case hex for one CBOR ByteString containing
  ;; the Flat program.
  (let loop ((bytes (read-hex-file path)))
    (if (and (> (bytevector-length bytes) 0)
             (= (bytevector-u8-ref bytes 0) 1))
        bytes
        (let ((decoded (cbor-decode bytes)))
          (unless (and (pair? decoded) (eq? (car decoded) 'B)
                       (pair? (cdr decoded))
                       (bytevector? (cadr decoded)))
            (error 'run-exists-input "expected CBOR-wrapped Flat bytes" path))
          (loop (cadr decoded))))))

(define (app function argument) (vector 'app function argument))
(define (data-constant datum) (vector 'con (cons 'data datum)))

(define flat (flat-bytes artifact-path))
(define raw-decoded-program
  (call-with-values
   (lambda () (flat-decode-program flat))
   (lambda (_version term) term)))

;; SellDatum { seller = pubkey address 0x11..11, price = 0 }. The address uses
;; the V2 IsData layout Address(PubKeyCredential, None). The ignored redeemer
;; is an arbitrary ground Data constructor.
(define seller-pubkey-hash (make-bytevector 28 #x11))
(define seller-address
  (list
   'Constr 0
   (list
    (list 'Constr 0 (list (list 'B seller-pubkey-hash)))
    (list 'Constr 1 '()))))
(define datum
  (data-constant
   (list 'Constr 0 (list seller-address (list 'I 0)))))
(define redeemer (data-constant (list 'Constr 0 '())))

;; One and only one symbolic declaration: the context argument itself.
(define context (smt-parameter 1))
(define fully-applied
  (app (app (app raw-decoded-program datum) redeemer) context))
(define declarations (list (symbolic-data "sell_nft_context")))

;; Plutuss represents ByteString as (Seq Int), so a checked symbolic Data
;; declaration normally receives one recursive `data_valid` assertion whose
;; only additional semantic restriction is that every byte element is in
;; 0..255. The Data/DataList/DataPairList constructors are already enforced by
;; their SMT datatypes. Drop that one assertion after checked compilation: this
;; deliberately over-approximates ByteString, making UNSAT sound while SAT
;; models require byte-range inspection or concrete CEK replay.
(define (remove-context-byte-range-guard script declaration)
  (let ((guards (symbolic-declaration-assumptions declaration)))
    (unless (= (length guards) 1)
      (assertion-violation
       'remove-context-byte-range-guard
       "expected exactly one symbolic Data validity guard" guards))
    (let ((removed 0)
          (guard (car guards)))
      (let ((commands
             (filter
              (lambda (command)
                (let ((assertion (smt-command-assertion command)))
                  (if (and assertion (equal? assertion guard))
                      (begin (set! removed (+ removed 1)) #f)
                      #t)))
              (smt-script-commands script))))
        (unless (= removed 1)
          (assertion-violation
           'remove-context-byte-range-guard
           "expected exactly one emitted Data validity assertion" removed))
        (make-smt-command-script commands)))))

(define compiler-fuel
  (let ((configured (getenv "SELL_NFT_COMPILER_FUEL")))
    (if configured
        (let ((parsed (string->number configured)))
          (unless (and parsed (integer? parsed) (exact? parsed)
                       (>= parsed 0))
            (error 'run-exists-input
                   "SELL_NFT_COMPILER_FUEL must be a nonnegative integer"))
          parsed)
        1800)))

(z3-command "z3 -T:90 -smt2 -in")

(printf "formula: exists ctx : Data. sellNFT(datum, redeemer, ctx) succeeds\n")
(printf "symbolic declarations: 1 (sell_nft_context)\n")
(printf "solver mode: one complete query in one Z3 process\n")
(printf "context constraints: no fixture, schema, size, or byte-range guard\n")
(printf "Flat bytes: ~a\n" (bytevector-length flat))
(printf "compiler fuel: ~a\n" compiler-fuel)
(flush-output-port (current-output-port))

(let* ((normalize-start (real-time))
       (normalized (smt-normalize-flat-term fully-applied))
       (normalize-ms (- (real-time) normalize-start)))
  (unless normalized
    (error 'run-exists-input "UPLC normalization failed"))
  (let* ((plan (recursion:native-recursion-discover normalized))
         (points
          (if plan
              (length (recursion:native-recursion-plan-bindings plan))
              0))
         (compile-start (real-time))
         (compiled (compile-succeeds compiler-fuel declarations normalized))
         (compile-ms (- (real-time) compile-start)))
    (printf "normalization ms: ~a\n" normalize-ms)
    (printf "recognized native recursion points: ~a\n" points)
    (when plan
      (for-each
       (lambda (binding)
         (printf "  recursion id=~a kind=~a arity=~a captures=~a list-specialized=~a\n"
                 (recursion:native-recursion-binding-id binding)
                 (recursion:native-recursion-binding-kind binding)
                 (recursion:native-recursion-binding-arity binding)
                 (recursion:native-recursion-binding-capture-count binding)
                 (recursion:native-recursion-binding-list-specialized?
                  binding)))
       (recursion:native-recursion-plan-bindings plan)))
    (printf "compiler ms: ~a\n" compile-ms)
    (unless compiled
      (printf "compile result: rejected/unresolved\n")
      (exit 2))
    (let* ((script
            (remove-context-byte-range-guard
             (compiled-query-script-copy compiled) (car declarations)))
           (smtlib (smt-render-script-dag script)))
      (printf "SMT-LIB bytes: ~a\n" (string-length smtlib))
      (let* ((assertions
              (smt-script-assertions script))
             (assertion
              (and (pair? assertions) (car (reverse assertions)))))
        (printf "top-level assertion: ~a~a\n"
                (and assertion (smt-expr-tag assertion))
                (if (and assertion (eq? (smt-expr-tag assertion) 'app))
                    (string-append "/" (vector-ref assertion 1))
                    ""))
        (printf "top-level assertion simplifies to false: ~a\n"
                (and assertion
                     (smt-false? (smt-simplify-bool assertion)))))
      (let ((output-path (getenv "SELL_NFT_SMT_OUT")))
        (when output-path
          (call-with-output-file
           output-path
           (lambda (port) (put-string port smtlib))
           'replace)
          (printf "SMT-LIB written: ~a\n" output-path)))
      (flush-output-port (current-output-port))
      (if (getenv "SELL_NFT_COMPILE_ONLY")
          (printf "solver: skipped\n")
          ;; Deliberately bypass solve-compiled-query: it performs a status run
          ;; and then a model run on SAT. This sends the complete query to
          ;; exactly one Z3 process.
          (let* ((solve-start (real-time))
                 (run (run-z3-raw smtlib))
                 (solve-ms (- (real-time) solve-start)))
            (printf "solver ms: ~a\n" solve-ms)
            (if run
                (begin
                  (printf "Z3 exit status: ~a\n"
                          (z3-run-exit-status run))
                  (printf "Z3 stdout:\n~a" (z3-run-stdout run))
                  (unless (string=? (z3-run-stderr run) "")
                    (printf "Z3 stderr:\n~a" (z3-run-stderr run))))
                (printf "Z3 process result: unavailable\n")))))))
