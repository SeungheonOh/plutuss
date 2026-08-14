;;; Structural predicates for the fixture-free WSC Ledger API experiment.
;;;
;;; The recursive list predicates consume caller-supplied static fuel and
;;; reject a non-empty tail when it is exhausted. The element predicates
;;; describe the same narrow Plutus V3 Ledger envelope that the experiment
;;; previously constructed slot by slot.
(library (cip143 ledger-smt-schema-forms)
  (export fresh-ledger-wsc-schema-forms)
  (import (chezscheme))

  (define private-ledger-wsc-schema-forms
    '((define-fun ledger_v3_bytes_bounded ((bytes Bytes)) Bool
        (bytes_valid_bounded bytes 64))

      (define-fun ledger_v3_credential_valid ((credential Data)) Bool
        (and
         ((_ is DConstr) credential)
         (or (= (dataConstrTag credential) 0)
             (= (dataConstrTag credential) 1))
         (let ((fields (dataConstrFields credential)))
           (and ((_ is DCons) fields)
                ((_ is DB) (dhead fields))
                (ledger_v3_bytes_bounded (dataBytes (dhead fields)))
                ((_ is DNil) (dtail fields))))))

      (define-fun ledger_v3_credential_tag_valid
        ((credential Data) (tag Int)) Bool
        (and (ledger_v3_credential_valid credential)
             (= (dataConstrTag credential) tag)))

      (define-fun ledger_v3_staking_hash_pubkey_valid
        ((staking-option Data)) Bool
        (and
         ((_ is DConstr) staking-option)
         (= (dataConstrTag staking-option) 0)
         (let ((option-fields (dataConstrFields staking-option)))
           (and
            ((_ is DCons) option-fields)
            ((_ is DNil) (dtail option-fields))
            (let ((staking-credential (dhead option-fields)))
              (and
               ((_ is DConstr) staking-credential)
               (= (dataConstrTag staking-credential) 0)
               (let ((staking-fields
                      (dataConstrFields staking-credential)))
                 (and ((_ is DCons) staking-fields)
                      ((_ is DNil) (dtail staking-fields))
                      (ledger_v3_credential_tag_valid
                       (dhead staking-fields) 0)))))))))

      (define-fun ledger_v3_address_valid
        ((address Data) (reference_address Bool)) Bool
        (and
         ((_ is DConstr) address)
         (= (dataConstrTag address) 0)
         (let ((fields (dataConstrFields address)))
           (and
            ((_ is DCons) fields)
            (let ((staking-fields (dtail fields)))
              (and
               ((_ is DCons) staking-fields)
               ((_ is DNil) (dtail staking-fields))
               (ite
                reference_address
                (and
                 (ledger_v3_credential_tag_valid (dhead fields) 0)
                 ((_ is DConstr) (dhead staking-fields))
                 (= (dataConstrTag (dhead staking-fields)) 1)
                 ((_ is DNil)
                  (dataConstrFields (dhead staking-fields))))
                (and
                 (ledger_v3_credential_tag_valid (dhead fields) 1)
                 (ledger_v3_staking_hash_pubkey_valid
                  (dhead staking-fields))))))))))

      (define-fun ledger_v3_tx_out_ref_valid ((reference Data)) Bool
        (and
         ((_ is DConstr) reference)
         (= (dataConstrTag reference) 0)
         (let ((fields (dataConstrFields reference)))
           (and
            ((_ is DCons) fields)
            ((_ is DB) (dhead fields))
            (ledger_v3_bytes_bounded (dataBytes (dhead fields)))
            (let ((index-fields (dtail fields)))
              (and ((_ is DCons) index-fields)
                   ((_ is DNil) (dtail index-fields))
                   ((_ is DI) (dhead index-fields))
                   (>= (dataInt (dhead index-fields)) 0)
                   (<= (dataInt (dhead index-fields)) 20)))))))

      (define-fun ledger_v3_single_asset_map_valid
        ((token-map Data) (ada Bool)) Bool
        (and
         ((_ is DMap) token-map)
         (let ((entries (dataMapEntries token-map)))
           (and
            ((_ is DPCons) entries)
            ((_ is DPNil) (dpTail entries))
            ((_ is DB) (dpKey entries))
            (ledger_v3_bytes_bounded (dataBytes (dpKey entries)))
            ((_ is DI) (dpValue entries))
            (ite
             ada
             (and
              (= (dataBytes (dpKey entries)) (as seq.empty Bytes))
              (>= (dataInt (dpValue entries)) 1)
              (<= (dataInt (dpValue entries)) 100000000))
             (and
              (>= (dataInt (dpValue entries)) 1)
              (<= (dataInt (dpValue entries)) 40)))))))

      (define-fun ledger_v3_value_valid ((value Data)) Bool
        (and
         ((_ is DMap) value)
         (let ((entries (dataMapEntries value)))
           (and
            ((_ is DPCons) entries)
            ((_ is DB) (dpKey entries))
            (ledger_v3_bytes_bounded (dataBytes (dpKey entries)))
            (= (dataBytes (dpKey entries)) (as seq.empty Bytes))
            (ledger_v3_single_asset_map_valid (dpValue entries) true)
            (let ((asset-entries (dpTail entries)))
              (and
               ((_ is DPCons) asset-entries)
               ((_ is DPNil) (dpTail asset-entries))
               ((_ is DB) (dpKey asset-entries))
               (ledger_v3_bytes_bounded
                (dataBytes (dpKey asset-entries)))
               (> (seq.len (dataBytes (dpKey asset-entries))) 0)
               (ledger_v3_single_asset_map_valid
                (dpValue asset-entries) false)))))))

      ;; ProgrammableLogicGlobalParams is encoded as a four-field Data list:
      ;; directory currency symbol followed by three credentials.
      (define-fun wsc_global_params_datum_valid ((datum Data)) Bool
        (and
         ((_ is DList) datum)
         (let ((field0 (dataListItems datum)))
           (and
            ((_ is DCons) field0)
            ((_ is DB) (dhead field0))
            (ledger_v3_bytes_bounded (dataBytes (dhead field0)))
            (let ((field1 (dtail field0)))
              (and
               ((_ is DCons) field1)
               (ledger_v3_credential_valid (dhead field1))
               (let ((field2 (dtail field1)))
                 (and
                  ((_ is DCons) field2)
                  (ledger_v3_credential_valid (dhead field2))
                  (let ((field3 (dtail field2)))
                    (and ((_ is DCons) field3)
                         (ledger_v3_credential_valid (dhead field3))
                         ((_ is DNil) (dtail field3))))))))))))

      ;; DirectorySetNode is encoded as a five-field Data list:
      ;; key, next, transfer credential, issuer credential, global-state CS.
      (define-fun wsc_directory_node_datum_valid ((datum Data)) Bool
        (and
         ((_ is DList) datum)
         (let ((field0 (dataListItems datum)))
           (and
            ((_ is DCons) field0)
            ((_ is DB) (dhead field0))
            (ledger_v3_bytes_bounded (dataBytes (dhead field0)))
            (let ((field1 (dtail field0)))
              (and
               ((_ is DCons) field1)
               ((_ is DB) (dhead field1))
               (ledger_v3_bytes_bounded (dataBytes (dhead field1)))
               (let ((field2 (dtail field1)))
                 (and
                  ((_ is DCons) field2)
                  (ledger_v3_credential_valid (dhead field2))
                  (let ((field3 (dtail field2)))
                    (and
                     ((_ is DCons) field3)
                     (ledger_v3_credential_valid (dhead field3))
                     (let ((field4 (dtail field3)))
                       (and ((_ is DCons) field4)
                            ((_ is DB) (dhead field4))
                            (ledger_v3_bytes_bounded
                             (dataBytes (dhead field4)))
                            ((_ is DNil) (dtail field4))))))))))))))

      (define-fun wsc_utxo_datum_valid ((datum Data)) Bool
        (or (wsc_global_params_datum_valid datum)
            (wsc_directory_node_datum_valid datum)
            (and ((_ is DI) datum) (= (dataInt datum) 42))))

      (define-fun ledger_v3_output_datum_valid ((output-datum Data)) Bool
        (and
         ((_ is DConstr) output-datum)
         (= (dataConstrTag output-datum) 2)
         (let ((fields (dataConstrFields output-datum)))
           (and ((_ is DCons) fields)
                ((_ is DNil) (dtail fields))
                (wsc_utxo_datum_valid (dhead fields))))))

      (define-fun ledger_v3_tx_out_valid
        ((output Data) (reference_address Bool)) Bool
        (and
         ((_ is DConstr) output)
         (= (dataConstrTag output) 0)
         (let ((field0 (dataConstrFields output)))
           (and
            ((_ is DCons) field0)
            (ledger_v3_address_valid (dhead field0) reference_address)
            (let ((field1 (dtail field0)))
              (and
               ((_ is DCons) field1)
               (ledger_v3_value_valid (dhead field1))
               (let ((field2 (dtail field1)))
                 (and
                  ((_ is DCons) field2)
                  (ledger_v3_output_datum_valid (dhead field2))
                  (let ((field3 (dtail field2)))
                    (and
                     ((_ is DCons) field3)
                     ((_ is DNil) (dtail field3))
                     ((_ is DConstr) (dhead field3))
                     (= (dataConstrTag (dhead field3)) 1)
                     ((_ is DNil)
                      (dataConstrFields (dhead field3)))))))))))))

      (define-fun ledger_v3_tx_in_info_valid
        ((input Data) (reference_input Bool)) Bool
        (and
         ((_ is DConstr) input)
         (= (dataConstrTag input) 0)
         (let ((fields (dataConstrFields input)))
           (and
            ((_ is DCons) fields)
            (ledger_v3_tx_out_ref_valid (dhead fields))
            (let ((resolved-fields (dtail fields)))
              (and ((_ is DCons) resolved-fields)
                   ((_ is DNil) (dtail resolved-fields))
                   (ledger_v3_tx_out_valid
                    (dhead resolved-fields) reference_input)))))))

      (define-fun-rec ledger_v3_tx_in_info_list_valid
        ((inputs DataList) (reference_inputs Bool) (remaining Int)) Bool
        (ite ((_ is DNil) inputs)
             true
             (and (> remaining 0)
                  ((_ is DCons) inputs)
                  (ledger_v3_tx_in_info_valid
                   (dhead inputs) reference_inputs)
                  (ledger_v3_tx_in_info_list_valid
                   (dtail inputs) reference_inputs (- remaining 1)))))

      (define-fun-rec ledger_v3_tx_out_list_valid
        ((outputs DataList) (remaining Int)) Bool
        (ite ((_ is DNil) outputs)
             true
             (and (> remaining 0)
                  ((_ is DCons) outputs)
                  (ledger_v3_tx_out_valid (dhead outputs) false)
                  (ledger_v3_tx_out_list_valid
                   (dtail outputs) (- remaining 1)))))))

  (define (copy-prelude-datum datum)
    (cond
     ((pair? datum)
      (cons (copy-prelude-datum (car datum))
            (copy-prelude-datum (cdr datum))))
     ((vector? datum)
      (list->vector (map copy-prelude-datum (vector->list datum))))
     ((bytevector? datum)
      (let* ((length (bytevector-length datum))
             (copy (make-bytevector length)))
        (bytevector-copy! datum 0 copy 0 length)
        copy))
     ((string? datum) (string-copy datum))
     (else datum)))

  (define (fresh-ledger-wsc-schema-forms)
    (copy-prelude-datum private-ledger-wsc-schema-forms)))
