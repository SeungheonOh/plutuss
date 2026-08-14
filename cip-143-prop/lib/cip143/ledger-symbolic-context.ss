;;; Fixture-free symbolic Plutus V3 ScriptContext with a typed ledger envelope.
;;;
;;; Inputs, reference inputs, and outputs are symbolic SMT `DataList`s. Native
;;; recursive schema predicates constrain every element to the Ledger API
;;; envelope and impose an experiment-only static ceiling of 20 cells,
;;; independent of UPLC CEK fuel. Every inline UTxO datum is either a WSC
;;; global-parameters record, a WSC directory-node record, or the unrelated
;;; datum `I 42`.
(library (cip143 ledger-symbolic-context)
  (export ledger-symbolic-script-context-declarations
          ledger-symbolic-script-context-term
          ledger-symbolic-token-name-term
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
  ;; These generic declaration bounds let the checked compiler accept the
  ;; three independently symbolic DataLists. The experiment-owned query
  ;; extension replaces their generic guards with the stricter schema guards
  ;; in ledger-smt-schema-forms.ss before sending the script to Z3.
  (define ledger-transaction-list-maximum 20)
  (define ledger-transaction-data-maximum-depth 8)
  (define ledger-transaction-data-maximum-width 5)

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
      (define (fresh-data stem)
        (let* ((name (fresh-name stem))
               (symbol (smt-sym (smt-sanitize name))))
          (add! (symbolic-bounded-data
                 name datum-maximum-depth datum-maximum-width))
          symbol))
      (define (fresh-data-list stem)
        (let* ((name (fresh-name stem))
               (symbol (smt-sym (smt-sanitize name))))
          (add!
           (symbolic-bounded-data-list
            name datum-maximum-depth datum-maximum-width
            datum-maximum-width))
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
      (define (make-slots limit make-slot)
        (let loop ((index 0) (result '()))
          (if (= index limit)
              (reverse result)
              (loop (+ index 1) (cons (make-slot index) result)))))

      ;; Ledger API primitive wrappers.
      (define (script-credential stem)
        (dconstr 1 (list (db (fresh-bytes stem)))))
      ;; Mint has no Ada entry. Inputs and outputs use the matching Ledger Value
      ;; shape in `ledger_v3_value_valid`, applied recursively to their static
      ;; 20-cell list domain below.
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
      (define datum-limit (min maximum datum-map-maximum))
      (define datum-length
        (fresh-bounded-int "datums_length" 0 datum-limit))

      (define inputs
        (let* ((name (fresh-name "tx_inputs"))
               (symbol (smt-sym (smt-sanitize name))))
          (add!
           (symbolic-bounded-data-list
            name ledger-transaction-data-maximum-depth
            ledger-transaction-data-maximum-width
            ledger-transaction-list-maximum))
          symbol))
      (define reference-inputs
        (let* ((name (fresh-name "tx_reference_inputs"))
               (symbol (smt-sym (smt-sanitize name))))
          (add!
           (symbolic-bounded-data-list
            name ledger-transaction-data-maximum-depth
            ledger-transaction-data-maximum-width
            ledger-transaction-list-maximum))
          symbol))
      (define outputs
        (let* ((name (fresh-name "tx_outputs"))
               (symbol (smt-sym (smt-sanitize name))))
          (add!
           (symbolic-bounded-data-list
            name ledger-transaction-data-maximum-depth
            ledger-transaction-data-maximum-width
            ledger-transaction-list-maximum))
          symbol))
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
      ;; constructor is known, while proof elements remain arbitrary bounded
      ;; Data decoded by production UPLC.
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
