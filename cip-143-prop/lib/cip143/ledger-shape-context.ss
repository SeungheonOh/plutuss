;;; Fixture-free symbolic Plutus V3 ScriptContext with a typed ledger envelope.
;;;
;;; Inputs, reference inputs, and outputs are independently variable-length SMT
;;; constructor expressions. Their lengths range from zero through 20 and do
;;; not depend on UPLC CEK fuel. Building the Ledger envelope in the symbolic
;;; declaration lets the UPLC compiler see constructor shapes without adding a
;;; UPLC-side context builder. Inline UTxO data are WSC global parameters, WSC
;;; directory nodes, or the unrelated datum `I 42`.
(library (cip143 ledger-shape-context)
  (export ledger-symbolic-script-context-declarations
          ledger-symbolic-script-context-term
          ledger-symbolic-token-name-term
          ledger-partition-script-context-declarations
          ledger-partition-script-context-term
          ledger-partition-token-name-term
          ledger-transaction-list-maximum
          ledger-transaction-data-maximum-depth
          ledger-transaction-data-maximum-width)
  (import (chezscheme)
          (plutuss smt compiler)
          (plutuss smt syntax))

  (define datum-maximum-depth 2)
  (define datum-maximum-width 5)
  (define datum-map-maximum 5)
  (define symbolic-bytes-maximum 64)
  ;; Transaction cardinality is an SMT-domain bound, independent of CEK fuel.
  ;; The depth/width constants remain exported for the legacy schema-query
  ;; diagnostic, but the constructor-specialized path does not use them.
  (define ledger-transaction-list-maximum 20)
  (define ledger-transaction-data-maximum-depth 8)
  (define ledger-transaction-data-maximum-width 5)

  (define (ensure-valid-maximum maximum)
    (unless (and (integer? maximum) (exact? maximum)
                 (>= maximum 0) (<= maximum 20))
      (assertion-violation
       'ledger-symbolic-context
       "maximum must be an exact integer between 0 and 20" maximum)))

  (define (build maximum partition)
    (ensure-valid-maximum maximum)
    (when partition
      (unless (and (list? partition) (= (length partition) 3)
                   (for-all
                    (lambda (length)
                      (and (integer? length) (exact? length)
                           (>= length 0)
                           (<= length ledger-transaction-list-maximum)))
                    partition))
        (assertion-violation
         'ledger-symbolic-context
         "partition lengths must each be between zero and 20" partition)))
    (let ((declarations '())
          (fresh-index 0))
      (define (add! declaration)
        (set! declarations (cons declaration declarations))
        declaration)
      (define (fresh-name stem)
        (let ((name
               (string-append "ledger_" stem "_"
                              (number->string fresh-index))))
          (set! fresh-index (+ fresh-index 1))
          name))
      (define (fresh-bounded-int stem lower upper)
        (let* ((name (fresh-name stem))
               (symbol (smt-sym (smt-sanitize name))))
          (add!
           (symbolic-declaration-with-assumptions
            (symbolic-integer name)
            (list (smt-ge symbol (smt-int lower))
                  (smt-le symbol (smt-int upper)))))
          symbol))
      (define (fresh-bytes stem)
        (let* ((name (fresh-name stem))
               (symbol (smt-sym (smt-sanitize name))))
          (add! (symbolic-bounded-bytes name symbolic-bytes-maximum))
          symbol))
      (define (fresh-nonempty-bytes stem)
        (let* ((name (fresh-name stem))
               (symbol (smt-sym (smt-sanitize name))))
          (add!
           (symbolic-declaration-with-assumptions
            (symbolic-bounded-bytes name symbolic-bytes-maximum)
            (list (smt-gt (smt-seq-length symbol) (smt-int 0)))))
          symbol))
      (define dnil (smt-app "DNil" '()))
      (define dpnil (smt-app "DPNil" '()))
      (define (dcons head tail) (smt-app "DCons" (list head tail)))
      (define (dpcons key value tail)
        (smt-app "DPCons" (list key value tail)))
      (define (dlist values) (fold-right dcons dnil values))
      (define (dmap entries)
        (smt-app
         "DMap"
         (list
          (fold-right
           (lambda (entry tail)
             (dpcons (car entry) (cadr entry) tail))
           dpnil entries))))
      (define (dconstr tag fields)
        (smt-app "DConstr" (list (smt-int tag) (dlist fields))))
      (define (di value) (smt-app "DI" (list value)))
      (define (db value) (smt-app "DB" (list value)))
      (define (d-list value) (smt-app "DList" (list value)))

      (define (symbolic-prefix-map length-symbol entries)
        (let loop ((remaining (reverse entries))
                   (index (- (length entries) 1))
                   (tail dpnil))
          (if (null? remaining)
              tail
              (loop
               (cdr remaining) (- index 1)
               (smt-ite
                (smt-gt length-symbol (smt-int index))
                (dpcons (caar remaining) (cadar remaining) tail)
                dpnil)))))
      (define (symbolic-prefix-list length-symbol items)
        (let loop ((remaining (reverse items))
                   (index (- (length items) 1))
                   (tail dnil))
          (if (null? remaining)
              tail
              (loop
               (cdr remaining) (- index 1)
               (smt-ite
                (smt-gt length-symbol (smt-int index))
                (dcons (car remaining) tail)
                dnil)))))
      (define (make-slots limit make-slot)
        (let loop ((index 0) (result '()))
          (if (= index limit)
              (reverse result)
              (loop (+ index 1) (cons (make-slot index) result)))))

      ;; Ledger API constructor wrappers. This benchmark partitions constructor
      ;; space explicitly: a run has one fixed outer shape while every scalar
      ;; leaf and each transaction-list length remains symbolic.
      (define (script-credential stem)
        (dconstr 1 (list (db (fresh-bytes stem)))))
      (define (pubkey-credential stem)
        (dconstr 0 (list (db (fresh-bytes stem)))))
      (define (script-staked-address stem)
        (dconstr
         0
         (list
          (script-credential (string-append stem "_payment"))
          (dconstr
           0
           (list
            (dconstr
             0
             (list
              (pubkey-credential
               (string-append stem "_staking")))))))))
      (define (pubkey-unstaked-address stem)
        (dconstr
         0
         (list
          (pubkey-credential (string-append stem "_payment"))
          (dconstr 1 '()))))
      (define (tx-out-ref stem)
        (dconstr
         0
         (list
          (db (fresh-bytes (string-append stem "_tx_id")))
          (di
           (fresh-bounded-int
            (string-append stem "_tx_index") 0 20)))))

      ;; Mint has no Ada entry. Non-empty UTxO values have a canonical Ada entry
      ;; followed by one symbolic non-Ada asset.
      (define (asset-entry stem quantity-lower quantity-upper)
        (let ((currency
               (db (fresh-nonempty-bytes (string-append stem "_cs"))))
              (token (db (fresh-bytes (string-append stem "_tn"))))
              (quantity
               (di
                (fresh-bounded-int
                 (string-append stem "_quantity")
                 quantity-lower quantity-upper))))
          (list currency (dmap (list (list token quantity))))))
      (define (mint-value stem quantity-lower quantity-upper)
        (dmap (list (asset-entry stem quantity-lower quantity-upper))))
      (define (nonempty-utxo-value stem)
        (let ((ada-entry
               (list
                (db (smt-seq-empty "Bytes"))
                (dmap
                 (list
                  (list
                   (db (smt-seq-empty "Bytes"))
                   (di
                    (fresh-bounded-int
                     (string-append stem "_lovelace")
                     1 100000000))))))))
          (dmap (list ada-entry (asset-entry stem 1 40)))))

      (define (wsc-global-params stem)
        (d-list
         (dlist
          (list
           (db (fresh-bytes (string-append stem "_directory_cs")))
           (script-credential (string-append stem "_base"))
           (script-credential (string-append stem "_transfer"))
           (script-credential (string-append stem "_issuer"))))))
      (define (wsc-directory-node stem)
        (d-list
         (dlist
          (list
           (db (fresh-bytes (string-append stem "_key")))
           (db (fresh-bytes (string-append stem "_next")))
           (script-credential (string-append stem "_transfer"))
           (script-credential (string-append stem "_issuer"))
           (db (fresh-bytes (string-append stem "_global_state_cs")))))))
      (define (inline-output-datum datum)
        (dconstr 2 (list datum)))
      (define (tx-out stem address value output-datum)
        (dconstr
         0
         (list
          address
          value
          output-datum
          (dconstr 1 '()))))
      (define (ordinary-tx-out stem index)
        (tx-out
         stem
         (if (= index 0)
             (script-staked-address (string-append stem "_address"))
             (pubkey-unstaked-address (string-append stem "_address")))
         (if (= index 0)
             (nonempty-utxo-value (string-append stem "_asset"))
             (dmap '()))
         (if (< index 2)
             (dconstr 0 '())
             (inline-output-datum (di (smt-int 42))))))
      (define (reference-tx-out stem index)
        (tx-out
         stem
         (pubkey-unstaked-address (string-append stem "_address"))
         (nonempty-utxo-value (string-append stem "_asset"))
         (inline-output-datum
          (cond
           ((= index 0)
            (wsc-global-params (string-append stem "_global_params")))
           ((= index 1)
            (wsc-directory-node (string-append stem "_directory_node")))
           (else (di (smt-int 42)))))))
      (define (tx-in-info stem resolved)
        (dconstr
         0
         (list
          (tx-out-ref (string-append stem "_out_ref"))
          resolved)))
      (define (bounded-data-list stem limit make-item fixed-length)
        (if fixed-length
            (dlist (make-slots fixed-length make-item))
            (let* ((length-symbol
                    (fresh-bounded-int
                     (string-append stem "_length") 0 limit))
                   (items (make-slots limit make-item)))
              (symbolic-prefix-list length-symbol items))))

      (define inputs
        (bounded-data-list
         "tx_inputs" ledger-transaction-list-maximum
         (lambda (index)
           (tx-in-info
            (string-append "input_" (number->string index))
            (ordinary-tx-out
             (string-append "input_" (number->string index) "_resolved")
             index)))
         (and partition (car partition))))
      (define reference-inputs
        (bounded-data-list
         "tx_reference_inputs" ledger-transaction-list-maximum
         (lambda (index)
           (tx-in-info
            (string-append "reference_input_" (number->string index))
            (reference-tx-out
             (string-append
              "reference_input_" (number->string index) "_resolved")
             index)))
         (and partition (cadr partition))))
      (define outputs
        (bounded-data-list
         "tx_outputs" ledger-transaction-list-maximum
         (lambda (index)
           (ordinary-tx-out
            (string-append "output_" (number->string index)) index))
         (and partition (caddr partition))))
      (define datums (dmap '()))

      ;; Ledger-shaped fields used by the production transfer path. Unused
      ;; governance collections are represented by their valid empty values.
      (define withdrawals
        (dmap
         (list
          (list (script-credential "withdrawal_global")
                (di (fresh-bounded-int "withdrawal_global_amount" 0 20)))
          (list (script-credential "withdrawal_transfer")
                (di (fresh-bounded-int "withdrawal_transfer_amount" 0 20))))))
      (define validity-range
        ;; Interval (LowerBound NegInf closed) (UpperBound PosInf closed), in
        ;; the constructor layout emitted by the pinned Plutus V3 builder.
        (dconstr
         0
         (list (dconstr 0 (list (dconstr 0 '()) (dconstr 1 '())))
               (dconstr 0 (list (dconstr 2 '()) (dconstr 1 '()))))))
      (define signatories
        (dlist (list (db (fresh-bytes "signatory")))))
      (define mint (mint-value "mint" -20 20))
      (define tx-info
        (dconstr
         0
         (list
          (d-list inputs)
          (d-list reference-inputs)
          (d-list outputs)
          (di (fresh-bounded-int "fee" 0 100000000))
          mint
          (d-list dnil)                 ; certificates
          withdrawals
          validity-range
          (d-list signatories)
          (dmap '())                    ; redeemers
          datums
          (db (fresh-bytes "transaction_id"))
          (dmap '())                    ; votes
          (d-list dnil)                 ; proposal procedures
          (dconstr 1 '())               ; current treasury: Nothing
          (dconstr 1 '()))))            ; treasury donation: Nothing

      ;; The first shape partition mirrors the successful TransferAct family:
      ;; one transfer proof, one transfer withdrawal index, no owner index, and
      ;; one `Member` mint proof. Their integer payloads remain symbolic.
      (define transfer-proofs
        (dlist
         (list
          (di (fresh-bounded-int "transfer_proof_0" 0 20)))))
      (define transfer-withdrawal-indices
        (dlist
         (list
          (di
           (fresh-bounded-int "transfer_withdrawal_index_0" 0 20)))))
      (define owner-withdrawal-indices dnil)
      (define mint-proofs (dlist (list (dconstr 0 '()))))
      (define transfer-redeemer
        (dconstr
         0
         (list
          (d-list transfer-proofs)
          (d-list transfer-withdrawal-indices)
          (d-list owner-withdrawal-indices)
          (d-list mint-proofs)
          (di
           (fresh-bounded-int
            "params_reference_index" 0 20)))))
      (define script-info
        (dconstr 2 (list (script-credential "rewarding_credential"))))
      (define context-expression
        (dconstr 0 (list tx-info transfer-redeemer script-info)))
      (define context-name "ledger_script_context")
      (define token-name "token_name")
      (add! (symbolic-data-composed context-name context-expression))
      (add! (symbolic-bounded-bytes token-name symbolic-bytes-maximum))
      (values (reverse declarations) context-expression)))

  (define (ledger-symbolic-script-context-declarations maximum)
    (call-with-values (lambda () (build maximum #f))
      (lambda (declarations _) declarations)))

  (define (ledger-symbolic-script-context-term maximum)
    (let ((declarations
           (ledger-symbolic-script-context-declarations maximum)))
      (smt-parameter (- (length declarations) 1))))

  (define (ledger-symbolic-token-name-term maximum)
    (let ((declarations
           (ledger-symbolic-script-context-declarations maximum)))
      (smt-parameter (length declarations))))

  (define (ledger-partition-script-context-declarations
           maximum input-length reference-input-length output-length)
    (call-with-values
     (lambda ()
       (build maximum
              (list input-length reference-input-length output-length)))
     (lambda (declarations _) declarations)))

  (define (ledger-partition-script-context-term
           maximum input-length reference-input-length output-length)
    (let ((declarations
           (ledger-partition-script-context-declarations
            maximum input-length reference-input-length output-length)))
      (smt-parameter (- (length declarations) 1))))

  (define (ledger-partition-token-name-term
           maximum input-length reference-input-length output-length)
    (let ((declarations
           (ledger-partition-script-context-declarations
            maximum input-length reference-input-length output-length)))
      (smt-parameter (length declarations))))
)
