;;; Fixture-free symbolic Plutus V3 ScriptContext.
;;;
;;; Only the type-mandated constructor layout is materialized.  Every
;;; recursive collection and every scalar payload is an independent SMT
;;; declaration; list/map lengths and their element Data values are arbitrary.
(library (cip143 symbolic-context)
  (export symbolic-script-context-declarations
          symbolic-script-context-term
          symbolic-token-name-term
          length-bounded-symbolic-script-context-declarations
          length-bounded-symbolic-script-context-term
          length-bounded-symbolic-token-name-term)
  (import (chezscheme)
          (plutuss smt compiler)
          (plutuss smt syntax))

  (define (parameter index) (smt-parameter index))

  (define (symbolic-components)
    (list
     (symbolic-data-list "tx_inputs")                 ; 1
     (symbolic-data-list "tx_reference_inputs")       ; 2
     (symbolic-data-list "tx_outputs")                ; 3
     (symbolic-integer "tx_fee")                      ; 4
     (symbolic-data-pair-list "tx_mint")              ; 5
     (symbolic-data-list "tx_certificates")           ; 6
     (symbolic-data-pair-list "tx_withdrawals")       ; 7
     (symbolic-data "tx_valid_range")                 ; 8
     (symbolic-data-list "tx_signatories")            ; 9
     (symbolic-data-pair-list "tx_redeemers")         ; 10
     (symbolic-data-pair-list "tx_datums")            ; 11
     (symbolic-bytes "tx_id")                         ; 12
     (symbolic-data-pair-list "tx_votes")             ; 13
     (symbolic-data-list "tx_proposal_procedures")    ; 14
     (symbolic-data "tx_current_treasury")            ; 15
     (symbolic-data "tx_treasury_donation")           ; 16
     (symbolic-data-list "transfer_proofs")           ; 17
     (symbolic-data-list "issuer_proofs")             ; 18
     (symbolic-data-list "global_proofs")             ; 19
     (symbolic-data-list "additional_checks")         ; 20
     (symbolic-integer "own_input_index")             ; 21
     (symbolic-bytes "withdrawal_credential")))       ; 22

  (define (symbol name) (smt-sym (smt-sanitize name)))
  (define (dcons head tail) (smt-app "DCons" (list head tail)))
  (define dnil (smt-app "DNil" '()))
  (define (dlist values) (fold-right dcons dnil values))
  (define (dconstr tag fields)
    (smt-app "DConstr" (list (smt-int tag) (dlist fields))))
  (define (d-list name) (smt-app "DList" (list (symbol name))))
  (define (d-map name) (smt-app "DMap" (list (symbol name))))
  (define (d-int name) (smt-app "DI" (list (symbol name))))
  (define (d-bytes name) (smt-app "DB" (list (symbol name))))

  (define (ensure-valid-maximum maximum)
    (unless (and (integer? maximum) (exact? maximum)
                 (>= maximum 0) (<= maximum 100))
      (assertion-violation
       'length-bounded-symbolic-context
       "maximum must be an exact integer between 0 and 100" maximum)))

  (define (length-declaration name collection-name length-function maximum)
    (let ((length-symbol (symbol name)))
      (symbolic-declaration-with-assumptions
       (symbolic-integer name)
       (list
        (smt-ge length-symbol (smt-int 0))
        (smt-le length-symbol (smt-int maximum))
        (smt-eq
         length-symbol
         (smt-app length-function (list (symbol collection-name))))))))

  (define (symbolic-lengths maximum)
    (list
     (length-declaration
      "tx_inputs_length" "tx_inputs" "dlist_length" maximum)
     (length-declaration
      "tx_reference_inputs_length" "tx_reference_inputs"
      "dlist_length" maximum)
     (length-declaration
      "tx_outputs_length" "tx_outputs" "dlist_length" maximum)
     (length-declaration
      "tx_datums_length" "tx_datums" "dplist_length" maximum)))

  (define (symbolic-script-context-expression)
    (let ((tx-info
           (dconstr
            0
            (list
             (d-list "tx_inputs")
             (d-list "tx_reference_inputs")
             (d-list "tx_outputs")
             (d-int "tx_fee")
             (d-map "tx_mint")
             (d-list "tx_certificates")
             (d-map "tx_withdrawals")
             (symbol "tx_valid_range")
             (d-list "tx_signatories")
             (d-map "tx_redeemers")
             (d-map "tx_datums")
             (d-bytes "tx_id")
             (d-map "tx_votes")
             (d-list "tx_proposal_procedures")
             (symbol "tx_current_treasury")
             (symbol "tx_treasury_donation"))))
          (transfer-redeemer
           (dconstr
            0
            (list (d-list "transfer_proofs")
                  (d-list "issuer_proofs")
                  (d-list "global_proofs")
                  (d-list "additional_checks")
                  (d-int "own_input_index"))))
          (script-info
           (dconstr
            2
            (list
             (dconstr
              1 (list (d-bytes "withdrawal_credential")))))))
      (dconstr 0 (list tx-info transfer-redeemer script-info))))

  ;; Declaration order is part of the mixed UPLC/declaration interface.
  ;; The 22 independent context components are followed by a compiler-known
  ;; constructor shell, then the independently symbolic token name.
  (define (symbolic-script-context-declarations)
    (append
     (symbolic-components)
     (list
      (symbolic-data-shaped
       "script_context" (symbolic-script-context-expression)) ; 23
      (symbolic-bytes "token_name"))))                       ; 24

  (define (symbolic-script-context-term) (parameter 23))

  (define (symbolic-token-name-term) (parameter 24))

  ;; Compact bounded-length mode: the recursive collections and every element
  ;; remain arbitrary SMT Data. Four explicit length aliases are equated to
  ;; the recursive datatype lengths and constrained to [0, MAXIMUM].
  (define (length-bounded-symbolic-script-context-declarations maximum)
    (ensure-valid-maximum maximum)
    (append
     (symbolic-components)                         ; 1..22
     (symbolic-lengths maximum)                    ; 23..26
     (list
      (symbolic-data-shaped
       "script_context" (symbolic-script-context-expression)) ; 27
      (symbolic-bytes "token_name"))))                       ; 28

  (define (length-bounded-symbolic-script-context-term)
    (parameter 27))

  (define (length-bounded-symbolic-token-name-term)
    (parameter 28))
)
