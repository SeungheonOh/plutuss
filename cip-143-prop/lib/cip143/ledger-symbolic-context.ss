;;; Fixture-free symbolic Plutus V3 ScriptContext with a typed ledger envelope.
;;;
;;; The four collections relevant to the property have independent symbolic
;;; cardinalities from zero through their effective caps (five by default).
;;; Unlike `(cip143 symbolic-context)`, active
;;; input/reference-input/output elements are constructed as correctly shaped
;;; Ledger API `Data` values rather than unconstrained recursive `Data`.
;;; Datum payloads deliberately remain symbolic Data: their WSC decoding is
;;; still performed by the production UPLC validator.  Only their recursive
;;; envelope is bounded (depth 2, list/map width 5).
(library (cip143 ledger-symbolic-context)
  (export ledger-symbolic-script-context-declarations
          ledger-symbolic-script-context-term
          ledger-symbolic-token-name-term
          ledger-symbolic-collection-limits)
  (import (chezscheme)
          (plutuss smt compiler)
          (plutuss smt syntax))

  (define datum-maximum-depth 2)
  (define datum-maximum-width 5)
  (define input-maximum 5)
  (define output-maximum 5)
  (define reference-input-maximum 5)
  (define datum-map-maximum 5)

  (define (ledger-symbolic-collection-limits maximum)
    (ensure-valid-maximum maximum)
    (list (min maximum input-maximum)
          (min maximum output-maximum)
          (min maximum reference-input-maximum)
          (min maximum datum-map-maximum)))

  (define (ensure-valid-maximum maximum)
    (unless (and (integer? maximum) (exact? maximum)
                 (>= maximum 0) (<= maximum 20))
      (assertion-violation
       'ledger-symbolic-context
       "maximum must be an exact integer between 0 and 20" maximum)))

  (define (build maximum)
    (ensure-valid-maximum maximum)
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
        (let ((name (fresh-name stem)))
          (add! (symbolic-bytes name))
          (smt-sym (smt-sanitize name))))
      (define (fresh-nonempty-bytes stem)
        (let* ((name (fresh-name stem))
               (symbol (smt-sym (smt-sanitize name))))
          (add!
           (symbolic-declaration-with-assumptions
            (symbolic-bytes name)
            (list (smt-gt (smt-seq-length symbol) (smt-int 0)))))
          symbol))
      (define (fresh-data stem)
        (let* ((name (fresh-name stem))
               (symbol (smt-sym (smt-sanitize name))))
          (add!
           (symbolic-declaration-with-assumptions
            (symbolic-data name)
            (list
             (smt-app
              "data_bounded"
              (list symbol
                    (smt-int datum-maximum-depth)
                    (smt-int datum-maximum-width))))))
          symbol))
      (define (fresh-data-list stem)
        (let* ((name (fresh-name stem))
               (symbol (smt-sym (smt-sanitize name))))
          (add!
           (symbolic-declaration-with-assumptions
            (symbolic-data-list name)
            (list
             (smt-app
              "dlist_bounded"
              (list symbol
                    (smt-int datum-maximum-depth)
                    (smt-int datum-maximum-width)
                    (smt-int datum-maximum-width))))))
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

      ;; A prefix list is semantically variable length, not padded: for length
      ;; N it is exactly the first N schema-correct slots.  The nested `ite`s
      ;; let one structural expression cover every cardinality up to MAXIMUM.
      (define (symbolic-prefix-list length-symbol slots)
        (let loop ((remaining (reverse slots))
                   (index (- (length slots) 1))
                   (tail dnil))
          (if (null? remaining)
              tail
              (loop
               (cdr remaining) (- index 1)
               (smt-ite
                (smt-gt length-symbol (smt-int index))
                (dcons (car remaining) tail)
                dnil)))))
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
      (define (make-slots limit make-slot)
        (let loop ((index 0) (result '()))
          (if (= index limit)
              (reverse result)
              (loop (+ index 1) (cons (make-slot index) result)))))

      ;; Ledger API primitive wrappers.
      (define (pubkey-credential stem)
        (dconstr 0 (list (db (fresh-bytes stem)))))
      (define (script-credential stem)
        (dconstr 1 (list (db (fresh-bytes stem)))))
      (define no-staking-credential (dconstr 1 '()))
      (define (staking-hash credential)
        ;; Maybe StakingCredential = Just (StakingHash Credential).
        (dconstr 0 (list (dconstr 0 (list credential)))))
      (define (script-wallet-address stem)
        (dconstr
         0
         (list (script-credential (string-append stem "_payment"))
               (staking-hash
                (pubkey-credential (string-append stem "_stake"))))))
      (define (reference-address stem)
        (dconstr
         0
         (list (pubkey-credential (string-append stem "_payment"))
               no-staking-credential)))
      (define (tx-out-ref stem)
        (dconstr
         0
         (list (db (fresh-bytes (string-append stem "_txid")))
               (di (fresh-bounded-int
                    (string-append stem "_index") 0 20)))))

      ;; A TxOut Value starts with the mandatory Ada entry followed by one
      ;; non-Ada asset.  The production validator deliberately drops that first
      ;; entry before walking programmable policies, so a singleton TxOut Value
      ;; would describe no programmable token at all.  Mint has no Ada entry.
      (define empty-bytes (smt-bytes (make-bytevector 0)))
      (define ada-entry
        (lambda (stem)
          (list
           (db empty-bytes)
           (dmap
            (list
             (list
              (db empty-bytes)
              (di
               (fresh-bounded-int
                (string-append stem "_lovelace") 1 100000000))))))))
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
      (define (tx-out-value stem quantity-lower quantity-upper)
        (dmap
         (list (ada-entry stem)
               (asset-entry stem quantity-lower quantity-upper))))
      (define (mint-value stem quantity-lower quantity-upper)
        (dmap (list (asset-entry stem quantity-lower quantity-upper))))

      (define no-reference-script (dconstr 1 '()))
      (define (inline-output-datum stem)
        (dconstr 2 (list (fresh-data (string-append stem "_datum")))))
      (define (tx-out stem address output-datum quantity-lower quantity-upper)
        (dconstr
         0
         (list address
               (tx-out-value (string-append stem "_value")
                             quantity-lower quantity-upper)
               output-datum
               no-reference-script)))
      (define (tx-in-info stem reference-input?)
        (dconstr
         0
         (list
          (tx-out-ref stem)
          (if reference-input?
              (tx-out
               (string-append stem "_resolved")
               (reference-address (string-append stem "_address"))
               (inline-output-datum stem)
               1 40)
              (tx-out
               (string-append stem "_resolved")
               (script-wallet-address (string-append stem "_address"))
               (inline-output-datum stem)
               1 40)))))
      (define (ordinary-output stem)
        (tx-out stem
                (script-wallet-address (string-append stem "_address"))
                (inline-output-datum stem) 1 40))

      (define collection-limits
        (ledger-symbolic-collection-limits maximum))
      (define input-limit (list-ref collection-limits 0))
      (define output-limit (list-ref collection-limits 1))
      (define reference-input-limit (list-ref collection-limits 2))
      (define datum-limit (list-ref collection-limits 3))
      (define input-length
        (fresh-bounded-int "inputs_length" 0 input-limit))
      (define reference-input-length
        (fresh-bounded-int
         "reference_inputs_length" 0 reference-input-limit))
      (define output-length
        (fresh-bounded-int "outputs_length" 0 output-limit))
      (define datum-length
        (fresh-bounded-int "datums_length" 0 datum-limit))

      (define inputs
        (symbolic-prefix-list
         input-length
         (make-slots
          input-limit
          (lambda (index)
            (tx-in-info
             (string-append "input_" (number->string index)) #f)))))
      (define reference-inputs
        (symbolic-prefix-list
         reference-input-length
         (make-slots
          reference-input-limit
          (lambda (index)
            (tx-in-info
             (string-append "reference_input_" (number->string index))
             #t)))))
      (define outputs
        (symbolic-prefix-list
         output-length
         (make-slots
          output-limit
          (lambda (index)
            (ordinary-output
             (string-append "output_" (number->string index)))))))
      (define datum-entries
        (make-slots
         datum-limit
         (lambda (index)
           (let ((stem (string-append "datum_" (number->string index))))
             (list (db (fresh-bytes (string-append stem "_hash")))
                   (fresh-data (string-append stem "_value")))))))
      (define datums
        (smt-app "DMap"
                 (list (symbolic-prefix-map datum-length datum-entries))))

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

      ;; Preserve the WSC-specific symbolic boundary: the outer TransferAct
      ;; constructor is known, while its proof elements and every protocol
      ;; datum payload remain arbitrary bounded Data decoded by production UPLC.
      (define transfer-redeemer
        (dconstr
         0
         (list
          (d-list (fresh-data-list "transfer_proofs"))
          (d-list (fresh-data-list "transfer_withdrawal_indices"))
          (d-list (fresh-data-list "owner_withdrawal_indices"))
          (d-list (fresh-data-list "mint_proofs"))
          (di
           (fresh-bounded-int
            "params_reference_index" 0
            (max 0 (- reference-input-limit 1)))))))
      (define script-info
        (dconstr 2 (list (script-credential "rewarding_credential"))))
      (define context-expression
        (dconstr 0 (list tx-info transfer-redeemer script-info)))
      (define context-name "ledger_script_context")
      (define token-name "token_name")
      (add! (symbolic-data-shaped context-name context-expression))
      (add! (symbolic-bytes token-name))
      (values (reverse declarations) context-expression)))

  (define (ledger-symbolic-script-context-declarations maximum)
    (call-with-values (lambda () (build maximum))
      (lambda (declarations _) declarations)))

  (define (ledger-symbolic-script-context-term maximum)
    (let ((declarations
           (ledger-symbolic-script-context-declarations maximum)))
      (smt-parameter (- (length declarations) 1))))

  (define (ledger-symbolic-token-name-term maximum)
    (let ((declarations
           (ledger-symbolic-script-context-declarations maximum)))
      (smt-parameter (length declarations))))
)
