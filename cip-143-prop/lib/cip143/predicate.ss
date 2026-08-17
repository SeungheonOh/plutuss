;;; UPLC property predicate for the programmable-token experiment.
;;;
;;; The scans below are ordinary UPLC built with `(plutuss dsl)`.  In
;;; particular, quantities are not projected in Scheme: UPLC recursively walks
;;; TxInfo inputs/outputs and each nested Value map at solver time.
(library (cip143 predicate)
  (export programmable-token-explicit-counterexample?)
  (import (chezscheme)
          (plutuss dsl))

  (define-uplc-syntax (lazy-if condition yes no)
    (force
     ((force (builtin ifThenElse))
      condition
      (delay yes)
      (delay no))))

  ;; Chez's hygienic property lookup requires application-head identifiers to
  ;; have a visible binding even though `(uplc ...)` serializes them as UPLC
  ;; variable names.  These values are never evaluated by Scheme.
  (define f #f)
  (define x #f)
  (define v #f)

  (define pfix-hoisted
    (uplc
     (lam f
       ((lam x (f (lam v ((x x) v))))
        (lam x (f (lam v ((x x) v))))))))

  (define (int-term value) (uplc (con integer ,value)))
  (define true-term (uplc (con bool #t)))
  (define false-term (uplc (con bool #f)))
  (define empty-bytes-term
    (vector 'con (cons 'bytestring (make-bytevector 0))))
  (define (variable-term name) (vector 'var name))
  (define (bind-term name value body)
    (vector 'app (vector 'lam name body) value))

  (define (apply-terms function arguments)
    (fold-left
     (lambda (current argument) (vector 'app current argument))
     function arguments))

  (define (lambda-terms names body)
    (fold-right (lambda (name current) (vector 'lam name current))
                body names))

  (define (lazy-if-term condition yes no)
    (uplc (lazy-if ,condition ,yes ,no)))

  (define (builtin1 name argument)
    (case name
      ((unConstrData unMapData unListData unIData unBData
        valueData unValueData)
       (uplc (,(vector 'builtin (symbol->string name)) ,argument)))
      ((headList tailList nullList)
       (uplc ((force ,(vector 'builtin (symbol->string name))) ,argument)))
      (else (error 'builtin1 "unsupported builtin" name))))

  ;; These direct constructors keep dynamic builtin names out of DSL syntax;
  ;; `smt-normalize-flat-term` resolves their symbolic names exactly as it does
  ;; names produced by `(builtin ...)`.
  (define (builtin2 name left right forces)
    (let loop ((count forces)
               (term (vector 'builtin (symbol->string name))))
      (if (= count 0)
          (vector 'app (vector 'app term left) right)
          (loop (- count 1) (vector 'force term)))))

  (define (pair-first pair) (builtin1-pair 'fstPair pair))
  (define (pair-second pair) (builtin1-pair 'sndPair pair))
  (define (builtin1-pair name pair)
    (let ((forced
           (vector 'force
                   (vector 'force
                           (vector 'builtin (symbol->string name))))))
      (vector 'app forced pair)))

  (define (data-fields datum)
    (pair-second (builtin1 'unConstrData datum)))

  (define (data-constructor-tag datum)
    (pair-first (builtin1 'unConstrData datum)))

  (define (uplc-list-head items) (builtin1 'headList items))
  (define (uplc-list-tail items) (builtin1 'tailList items))

  (define (list-nth items index)
    (let loop ((remaining index) (current items))
      (if (= remaining 0)
          (uplc-list-head current)
          (loop (- remaining 1) (uplc-list-tail current)))))

  (define (data-field datum index)
    (list-nth (data-fields datum) index))

  (define (list-at items index)
    (uplc
     ((force (builtin headList))
      ((force (builtin dropList)) ,index ,items))))

  (define (int-add left right)
    (builtin2 'addInteger left right 0))
  (define (int-equal? left right)
    (builtin2 'equalsInteger left right 0))
  (define (int-less? left right)
    (builtin2 'lessThanInteger left right 0))
  (define (bytes-equal? left right)
    (builtin2 'equalsByteString left right 0))
  (define (data-equal? left right)
    (builtin2 'equalsData left right 0))

  (define (lazy-and left right)
    (uplc (lazy-if ,left ,right ,false-term)))

  (define (bool-not value)
    (uplc (lazy-if ,value ,false-term ,true-term)))

  (define (lazy-or left right)
    (uplc (lazy-if ,left ,true-term ,right)))

  (define (value-quantity currency-symbol token-name value-data)
    ;; `lookupCoin` has the same recursive canonical-map semantics as the raw
    ;; UPLC walk. The SMT compiler expands its symbolic map traversal to the
    ;; configured finite Value frontier and reports frontier exhaustion.
    (uplc
     ((builtin lookupCoin)
      ,currency-symbol
      ,token-name
      ((builtin unValueData) ,value-data))))

  (define (decoded-value-quantity currency-symbol token-name value)
    (uplc
     ((builtin lookupCoin)
      ,currency-symbol
      ,token-name
      ,value)))

  (define empty-decoded-value
    (builtin1
     'unValueData
     (uplc (con data (Map)))))

  ;; Follow the same witness that the production validator follows:
  ;; TransferAct.transferProofs[0] is a reference-input index.  Its resolved
  ;; TxOut carries an inline DirectorySetNode datum, encoded as
  ;;   List [key, next, transferLogic, issuerLogic, globalStateCS]
  ;; and `key` is the programmable policy/currency symbol.
  ;;
  ;; The production validator authenticates this node using the directory NFT
  ;; before our property result is sequenced, so the predicate does not trust an
  ;; arbitrary reference-input datum.
  (define (directory-currency-symbol-at-reference-inputs
           reference-inputs proof-index)
    (let* ((directory-reference-input
            (list-at reference-inputs proof-index))
           (directory-output (data-field directory-reference-input 1))
           (inline-output-datum (data-field (data-field directory-output 2) 0))
           (directory-node-fields (builtin1 'unListData inline-output-datum))
           (directory-key (uplc-list-head directory-node-fields)))
      (builtin1 'unBData directory-key)))

  ;; TransferAct carries the protocol-parameter reference-input index in field
  ;; four.  The production validator authenticates the referenced output with
  ;; the configured ProtocolParams state token before using this same datum.
  ;; Field one of ProgrammableLogicGlobalParams is the shared mini-ledger
  ;; payment credential.
  (define (programmable-logic-credential-at-params-reference context)
    (let* ((tx-info (data-field context 0))
           (reference-inputs
            (builtin1 'unListData (data-field tx-info 1)))
           (transfer-redeemer (data-field context 1))
           (params-reference-index
            (builtin1 'unIData (data-field transfer-redeemer 4)))
           (params-reference-input
            (list-at reference-inputs params-reference-index))
           (params-output (data-field params-reference-input 1))
           (params-inline-datum
            (data-field (data-field params-output 2) 0))
           (global-params-fields
            (builtin1 'unListData params-inline-datum)))
      (list-nth global-params-fields 1)))

  ;; Sum one explicit asset only in TxOuts whose payment credential is the
  ;; protocol's programmable-logic base.  This avoids constructing and merging
  ;; whole Values merely to observe one `(policyId, tokenName)` pair.
  (define (sum-tx-out-list-at-credential currency-symbol token-name
                                         credential tx-outs input?)
    (let* ((self-name
            (if input? "explicit_input_sum_self"
                "explicit_output_sum_self"))
           (remaining-name
            (if input? "explicit_input_sum_remaining"
                "explicit_output_sum_remaining"))
           (entry-name
            (if input? "explicit_input_sum_entry"
                "explicit_output_sum_entry"))
           (tx-out-name
            (if input? "explicit_input_sum_tx_out"
                "explicit_output_sum_tx_out"))
           (self-var (variable-term self-name))
           (remaining-var (variable-term remaining-name))
           (entry-var (variable-term entry-name))
           (tx-out-var (variable-term tx-out-name))
           (tx-out
            (if input? (data-field entry-var 1) entry-var))
           (payment-credential
            (data-field (data-field tx-out-var 0) 0))
           (entry-value (data-field tx-out-var 1))
           (functional
            (lambda-terms
             (list self-name remaining-name)
             (lazy-if-term
              (builtin1 'nullList remaining-var)
              (int-term 0)
              (bind-term
               entry-name
               (builtin1 'headList remaining-var)
               (bind-term
                tx-out-name
                tx-out
                (int-add
                 (lazy-if-term
                  (data-equal? payment-credential credential)
                  (value-quantity
                   currency-symbol token-name entry-value)
                  (int-term 0))
                 (apply-terms
                  self-var
                  (list
                   (builtin1 'tailList remaining-var))))))))))
      (apply-terms
       (vector 'app pfix-hoisted functional)
       (list tx-outs))))

  ;; Compute the two independent membership decisions made by the production
  ;; validator's lockstep walks:
  ;;
  ;;   * pair each aggregated non-Ada base-input policy with its transfer proof,
  ;;     and accept only an exact directory-node key match;
  ;;   * pair each minted policy with its mint proof, and accept `Member`.
  ;;
  ;; Merely scanning every transfer-proof index is unsound.  The production
  ;; transfer walk stops when its input-policy list ends, so an ignored trailing
  ;; proof could otherwise point at an unrelated reference datum whose first
  ;; field happens to equal the queried policy.  The production validator,
  ;; asserted independently in the query, authenticates every proof that this
  ;; paired walk can actually reach.
  (define (programmable-policy-production-memberships
           reference-inputs transfer-proofs mint-proofs
           aggregated-input-entries mint-entries
           programmable-currency-symbol)
    (let* ((transfer-self-name "explicit_programmable_transfer_self")
           (transfer-proofs-name
            "explicit_programmable_transfer_proofs")
           (input-entries-name
            "explicit_programmable_input_entries")
           (input-entry-name "explicit_programmable_input_entry")
           (input-policy-name "explicit_programmable_input_policy")
           (transfer-proof-name "explicit_programmable_transfer_proof")
           (directory-policy-name
            "explicit_programmable_directory_policy")
           (transfer-self-var (variable-term transfer-self-name))
           (transfer-proofs-var (variable-term transfer-proofs-name))
           (input-entries-var (variable-term input-entries-name))
           (input-entry-var (variable-term input-entry-name))
           (input-policy-var (variable-term input-policy-name))
           (transfer-proof-var (variable-term transfer-proof-name))
           (directory-policy-var (variable-term directory-policy-name))
           (transfer-functional
            (lambda-terms
             (list transfer-self-name transfer-proofs-name input-entries-name)
             (lazy-if-term
              (builtin1 'nullList input-entries-var)
              false-term
              (bind-term
               input-entry-name
               (builtin1 'headList input-entries-var)
               (bind-term
                input-policy-name
                (builtin1 'unBData (pair-first input-entry-var))
                (lazy-if-term
                 ;; `pvalueFromCred` strips Ada before pairing policies with
                 ;; proofs.  The aggregate used here retains it, so skip it
                 ;; without consuming a proof.
                 (bytes-equal? input-policy-var empty-bytes-term)
                 (apply-terms
                  transfer-self-var
                  (list transfer-proofs-var
                        (builtin1 'tailList input-entries-var)))
                 (bind-term
                  transfer-proof-name
                  (builtin1 'headList transfer-proofs-var)
                  (bind-term
                   directory-policy-name
                   (directory-currency-symbol-at-reference-inputs
                    reference-inputs
                    (builtin1 'unIData transfer-proof-var))
                   (lazy-if-term
                    (bytes-equal?
                     input-policy-var programmable-currency-symbol)
                    (bytes-equal? input-policy-var directory-policy-var)
                    (apply-terms
                     transfer-self-var
                     (list
                      (builtin1 'tailList transfer-proofs-var)
                      (builtin1 'tailList input-entries-var))))))))))))
           (mint-self-name "explicit_programmable_mint_self")
           (mint-proofs-name "explicit_programmable_mint_proofs")
           (mint-entries-name "explicit_programmable_mint_entries")
           (mint-proof-name "explicit_programmable_mint_proof")
           (mint-entry-name "explicit_programmable_mint_entry")
           (mint-policy-name "explicit_programmable_mint_policy")
           (mint-self-var (variable-term mint-self-name))
           (mint-proofs-var (variable-term mint-proofs-name))
           (mint-entries-var (variable-term mint-entries-name))
           (mint-proof-var (variable-term mint-proof-name))
           (mint-entry-var (variable-term mint-entry-name))
           (mint-policy-var (variable-term mint-policy-name))
           (mint-functional
            (lambda-terms
             (list mint-self-name mint-proofs-name mint-entries-name)
             (lazy-if-term
              (builtin1 'nullList mint-entries-var)
              false-term
              (bind-term
               mint-proof-name
               (builtin1 'headList mint-proofs-var)
               (bind-term
                mint-entry-name
                (builtin1 'headList mint-entries-var)
                (bind-term
                 mint-policy-name
                 (builtin1 'unBData (pair-first mint-entry-var))
                 (lazy-if-term
                  (bytes-equal?
                   mint-policy-var programmable-currency-symbol)
                  (int-equal?
                   (data-constructor-tag mint-proof-var) (int-term 0))
                  (apply-terms
                   mint-self-var
                   (list
                    (builtin1 'tailList mint-proofs-var)
                    (builtin1 'tailList mint-entries-var)))))))))))
      (values
       (apply-terms
        (vector 'app pfix-hoisted transfer-functional)
        (list transfer-proofs aggregated-input-entries))
       (apply-terms
        (vector 'app pfix-hoisted mint-functional)
        (list mint-proofs mint-entries)))))

  (define (policy-present-in-entries? entries currency-symbol label)
    (let* ((self-name (string-append label "_presence_self"))
           (remaining-name (string-append label "_presence_remaining"))
           (entry-name (string-append label "_presence_entry"))
           (self-var (variable-term self-name))
           (remaining-var (variable-term remaining-name))
           (entry-var (variable-term entry-name))
           (functional
            (lambda-terms
             (list self-name remaining-name)
             (lazy-if-term
              (builtin1 'nullList remaining-var)
              false-term
              (bind-term
               entry-name
               (builtin1 'headList remaining-var)
               (lazy-if-term
                (bytes-equal?
                 (builtin1 'unBData (pair-first entry-var))
                 currency-symbol)
                true-term
                (apply-terms
                 self-var
                 (list (builtin1 'tailList remaining-var)))))))))
      (apply-terms
       (vector 'app pfix-hoisted functional)
       (list entries))))

  ;; In a reachable directory state, a policy cannot be classified as a member
  ;; by one production walk and a non-member by the other.  Require that
  ;; coherence explicitly: every occurrence of the selected policy in the
  ;; base-input aggregate or mint map must be retained by its corresponding
  ;; production walk.  This rules out structurally well-formed but unreachable
  ;; reference-input sets containing contradictory linked-list intervals.
  (define (programmable-policy-in-production-walks?
           reference-inputs transfer-proofs mint-proofs
           aggregated-input-entries mint-entries
           programmable-currency-symbol)
    (call-with-values
     (lambda ()
       (programmable-policy-production-memberships
        reference-inputs transfer-proofs mint-proofs
        aggregated-input-entries mint-entries
        programmable-currency-symbol))
     (lambda (transfer-member? mint-member?)
       (let* ((input-present?
               (policy-present-in-entries?
                aggregated-input-entries programmable-currency-symbol
                "explicit_programmable_input"))
              (mint-present?
               (policy-present-in-entries?
                mint-entries programmable-currency-symbol
                "explicit_programmable_mint"))
              (input-present-name
               "explicit_programmable_input_present")
              (mint-present-name
               "explicit_programmable_mint_present")
              (transfer-member-name
               "explicit_programmable_transfer_member")
              (mint-member-name
               "explicit_programmable_mint_member")
              (input-present-var (variable-term input-present-name))
              (mint-present-var (variable-term mint-present-name))
              (transfer-member-var (variable-term transfer-member-name))
              (mint-member-var (variable-term mint-member-name)))
         (bind-term
          input-present-name input-present?
          (bind-term
           mint-present-name mint-present?
           (bind-term
            transfer-member-name transfer-member?
            (bind-term
             mint-member-name mint-member?
             (lazy-and
              (lazy-or input-present-var mint-present-var)
              (lazy-and
               (lazy-or (bool-not input-present-var) transfer-member-var)
               (lazy-or
                (bool-not mint-present-var) mint-member-var)))))))))))

  ;; Fuse the production-aligned membership witness and the explicit-asset
  ;; shortfall observation.  The aggregate of Values at the programmable base
  ;; is built once, then reused both to align transfer proofs with input
  ;; policies and to project the selected input quantity.  Outputs remain a
  ;; direct selected-asset scan, matching the production validator's
  ;; single-asset output path without constructing an output Value aggregate.
  (define (programmable-token-explicit-counterexample?
           context programmable-currency-symbol token-name)
    (let* ((tx-info (data-field context 0))
           (inputs (builtin1 'unListData (data-field tx-info 0)))
           (reference-inputs
            (builtin1 'unListData (data-field tx-info 1)))
           (outputs (builtin1 'unListData (data-field tx-info 2)))
           (mint-data (data-field tx-info 4))
           (transfer-redeemer (data-field context 1))
           (transfer-proofs
            (builtin1 'unListData (data-field transfer-redeemer 0)))
           (mint-proofs
            (builtin1 'unListData (data-field transfer-redeemer 3)))
           (base-name "explicit_counterexample_base_credential")
           (aggregate-name "explicit_counterexample_aggregated_inputs")
           (input-name "explicit_counterexample_input_quantity")
           (output-name "explicit_counterexample_output_quantity")
           (mint-name "explicit_counterexample_mint_quantity")
           (base-var (variable-term base-name))
           (aggregate-var (variable-term aggregate-name))
           (input-var (variable-term input-name))
           (output-var (variable-term output-name))
           (mint-var (variable-term mint-name)))
      (bind-term
       base-name
       (programmable-logic-credential-at-params-reference context)
       (bind-term
        aggregate-name
        (aggregate-tx-out-values-at-credential base-var inputs #t)
        (lazy-if-term
         (programmable-policy-in-production-walks?
          reference-inputs transfer-proofs mint-proofs
          (builtin1 'unMapData (builtin1 'valueData aggregate-var))
          (builtin1 'unMapData mint-data)
          programmable-currency-symbol)
         (bind-term
          input-name
          (decoded-value-quantity
           programmable-currency-symbol token-name aggregate-var)
          (bind-term
           output-name
           (sum-tx-out-list-at-credential
            programmable-currency-symbol token-name
            base-var outputs #f)
           (bind-term
            mint-name
            (value-quantity
             programmable-currency-symbol token-name mint-data)
            (int-less? output-var (int-add input-var mint-var)))))
         false-term)))))

  ;; Aggregate base Values with the same unionValue operation used by the
  ;; production validator. The selected input quantity and transfer-proof walk
  ;; share this one aggregate.
  (define (aggregate-tx-out-values-at-credential credential tx-outs input?)
    (let* ((self-name
            (if input? "explicit_aggregate_input_self"
                "explicit_aggregate_output_self"))
           (accumulator-name
            (if input? "explicit_aggregate_input_accumulator"
                "explicit_aggregate_output_accumulator"))
           (remaining-name
            (if input? "explicit_aggregate_input_remaining"
                "explicit_aggregate_output_remaining"))
           (entry-name
            (if input? "explicit_aggregate_input_entry"
                "explicit_aggregate_output_entry"))
           (tx-out-name
            (if input? "explicit_aggregate_input_tx_out"
                "explicit_aggregate_output_tx_out"))
           (self-var (variable-term self-name))
           (accumulator-var (variable-term accumulator-name))
           (remaining-var (variable-term remaining-name))
           (entry-var (variable-term entry-name))
           (tx-out-var (variable-term tx-out-name))
           (tx-out (if input? (data-field entry-var 1) entry-var))
           (payment-credential
            (data-field (data-field tx-out-var 0) 0))
           (entry-value (data-field tx-out-var 1))
           (functional
            (lambda-terms
             (list self-name accumulator-name remaining-name)
             (lazy-if-term
              (builtin1 'nullList remaining-var)
              accumulator-var
              (bind-term
               entry-name
               (builtin1 'headList remaining-var)
               (bind-term
                tx-out-name
                tx-out
                (apply-terms
                 self-var
                 (list
                  (lazy-if-term
                   (data-equal? payment-credential credential)
                  (builtin2
                    'unionValue accumulator-var
                    (builtin1 'unValueData entry-value) 0)
                   accumulator-var)
                  (builtin1 'tailList remaining-var)))))))))
      (apply-terms
       (vector 'app pfix-hoisted functional)
       (list empty-decoded-value tx-outs))))

)
