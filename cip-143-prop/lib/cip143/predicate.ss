;;; UPLC property predicate for the programmable-token experiment.
;;;
;;; The scans below are ordinary UPLC built with `(plutuss dsl)`.  In
;;; particular, quantities are not projected in Scheme: UPLC recursively walks
;;; TxInfo inputs/outputs and each nested Value map at solver time.
(library (cip143 predicate)
  (export programmable-token-violation-predicate
          programmable-token-violation-predicate/observed
          programmable-token-input-covers-output?
          programmable-token-quantities
          programmable-token-quantities-for-policy
          programmable-token-quantities-at-base
          programmable-during-execution?
          programmable-token-explicit-counterexample?
          programmable-token-explicit-output-shortfall?
          programmable-token-explicit-output-shortfall/aggregated?
          programmable-token-property-holds?
          programmable-token-property-violation?
          programmable-token-output-shortfall?
          transfer-directory-currency-symbol
          script-context-list-counts)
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
  (define self #f)
  (define entries #f)
  (define entry #f)
  (define proofs #f)
  (define outputs #f)
  (define outer-entries #f)
  (define token-entries #f)
  (define proof-entry #f)
  (define output-entry #f)
  (define policy-entry #f)
  (define token-entry #f)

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
  (define (int-less-equal? left right)
    (builtin2 'lessThanEqualsInteger left right 0))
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

  (define (and-all predicates)
    (fold-right lazy-and true-term predicates))

  (define (value-quantity currency-symbol token-name value-data)
    ;; `lookupCoin` has the same recursive canonical-map semantics as the raw
    ;; UPLC walk, and the SMT compiler lowers it to the prelude's recursive
    ;; `value_outer_lookup`/`value_token_lookup` definitions.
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

  (define (sum-tx-out-list currency-symbol token-name tx-outs input?)
    (let* ((entry-value
            (if input?
                ;; TxInInfo { outRef, resolved }; TxOut { address, value, ... }
                (lambda (entry) (data-field (data-field entry 1) 1))
                (lambda (entry) (data-field entry 1))))
           (functional
            (uplc
             (lam self
               (lam entries
                 (lazy-if
                  ((force (builtin nullList)) entries)
                  (con integer 0)
                  ((lam entry
                     ((builtin addInteger)
                      ,(value-quantity
                        currency-symbol token-name
                        (entry-value (uplc entry)))
                      (self ((force (builtin tailList)) entries))))
                   ((force (builtin headList)) entries))))))))
      (uplc ((,pfix-hoisted ,functional) ,tx-outs))))

  (define (uplc-list-length items)
    (let ((functional
           (uplc
            (lam self
              (lam entries
                (lazy-if
                 ((force (builtin nullList)) entries)
                 (con integer 0)
                 ((builtin addInteger)
                  (con integer 1)
                  (self ((force (builtin tailList)) entries)))))))))
      (uplc ((,pfix-hoisted ,functional) ,items))))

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

  (define (directory-currency-symbol-at-proof context proof-index)
    (let* ((tx-info (data-field context 0))
           (reference-inputs
            (builtin1 'unListData (data-field tx-info 1))))
      (directory-currency-symbol-at-reference-inputs
       reference-inputs proof-index)))

  (define (transfer-directory-currency-symbol context)
    (let* ((transfer-redeemer (data-field context 1))
           (transfer-proof-indices
            (builtin1 'unListData (data-field transfer-redeemer 0)))
           (directory-reference-index
            (builtin1 'unIData (uplc-list-head transfer-proof-indices))))
      (directory-currency-symbol-at-proof
       context directory-reference-index)))

  (define (programmable-token-quantities-for-policy
           context programmable-currency-symbol token-name)
    (let* ((tx-info (data-field context 0))
           (inputs (builtin1 'unListData (data-field tx-info 0)))
           (outputs (builtin1 'unListData (data-field tx-info 2)))
           (mint (data-field tx-info 4)))
      (values
       (sum-tx-out-list
        programmable-currency-symbol token-name inputs #t)
       (sum-tx-out-list
        programmable-currency-symbol token-name outputs #f)
       (value-quantity
        programmable-currency-symbol token-name mint))))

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

  (define (programmable-token-quantities-at-base
           context programmable-currency-symbol token-name)
    (let* ((tx-info (data-field context 0))
           (inputs (builtin1 'unListData (data-field tx-info 0)))
           (outputs (builtin1 'unListData (data-field tx-info 2)))
           (mint (data-field tx-info 4))
           (base-credential
            (programmable-logic-credential-at-params-reference context)))
      (values
       (sum-tx-out-list-at-credential
        programmable-currency-symbol token-name
        base-credential inputs #t)
       (sum-tx-out-list-at-credential
        programmable-currency-symbol token-name
        base-credential outputs #f)
       ;; Mint quantities are signed: positive is minting, negative is burning.
       (value-quantity
        programmable-currency-symbol token-name mint))))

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

  (define (programmable-during-execution?
           context programmable-currency-symbol)
    (let* ((tx-info (data-field context 0))
           (inputs
            (builtin1 'unListData (data-field tx-info 0)))
           (reference-inputs
            (builtin1 'unListData (data-field tx-info 1)))
           (mint (data-field tx-info 4))
           (transfer-redeemer (data-field context 1))
           (transfer-proofs
            (builtin1 'unListData (data-field transfer-redeemer 0)))
           (mint-proofs
            (builtin1 'unListData (data-field transfer-redeemer 3)))
           (base-credential
            (programmable-logic-credential-at-params-reference context))
           (aggregated-inputs
            (aggregate-tx-out-values-at-credential
             base-credential inputs #t)))
      (programmable-policy-in-production-walks?
       reference-inputs transfer-proofs mint-proofs
       (builtin1 'unMapData (builtin1 'valueData aggregated-inputs))
       (builtin1 'unMapData mint)
       programmable-currency-symbol)))

  ;; The explicit negative-space predicate requested by the experiment:
  ;;
  ;;   input-at-base(policy, token) + signed-mint(policy, token)
  ;;     > output-at-base(policy, token)
  ;;
  ;; POLICY and TOKEN are UPLC ByteString arguments backed by independent SMT
  ;; symbols; no candidate discovery scan is performed.
  (define (programmable-token-explicit-output-shortfall?
           context programmable-currency-symbol token-name)
    (call-with-values
     (lambda ()
       (programmable-token-quantities-at-base
        context programmable-currency-symbol token-name))
     (lambda (input-quantity output-quantity mint-quantity)
       (let ((input-name "explicit_input_quantity")
             (output-name "explicit_output_quantity")
             (mint-name "explicit_mint_quantity"))
         (bind-term
          input-name input-quantity
          (bind-term
           output-name output-quantity
           (bind-term
            mint-name mint-quantity
            (int-less?
             (variable-term output-name)
             (int-add (variable-term input-name)
                      (variable-term mint-name))))))))))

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

  ;; A second encoding of the same explicit-asset relation that mirrors the
  ;; production validator: aggregate complete base Values with unionValue, then
  ;; perform one lookupCoin per aggregate.  This is useful for comparing solver
  ;; behavior against the direct per-UTxO quantity sum above.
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

  (define (programmable-token-explicit-output-shortfall/aggregated?
           context programmable-currency-symbol token-name)
    (let* ((tx-info (data-field context 0))
           (inputs (builtin1 'unListData (data-field tx-info 0)))
           (outputs (builtin1 'unListData (data-field tx-info 2)))
           (mint (builtin1 'unValueData (data-field tx-info 4)))
           (base-credential
            (programmable-logic-credential-at-params-reference context))
           (aggregated-inputs
            (aggregate-tx-out-values-at-credential
             base-credential inputs #t))
           (aggregated-outputs
            (aggregate-tx-out-values-at-credential
             base-credential outputs #f))
           (input-name "explicit_aggregated_input_quantity")
           (output-name "explicit_aggregated_output_quantity")
           (mint-name "explicit_aggregated_mint_quantity"))
      (bind-term
       input-name
       (decoded-value-quantity
        programmable-currency-symbol token-name aggregated-inputs)
       (bind-term
        output-name
        (decoded-value-quantity
         programmable-currency-symbol token-name aggregated-outputs)
        (bind-term
         mint-name
         (decoded-value-quantity programmable-currency-symbol token-name mint)
         (int-less?
          (variable-term output-name)
          (int-add (variable-term input-name)
                   (variable-term mint-name))))))))

  (define (programmable-token-quantities context token-name)
    (let ((programmable-currency-symbol
            (transfer-directory-currency-symbol context)))
      (programmable-token-quantities-for-policy
       context programmable-currency-symbol token-name)))

  ;; Search for a violation without introducing a second SMT variable for a
  ;; token name.  TransferAct carries one authenticated directory-node index
  ;; per programmable input policy.  For every policy reached through that
  ;; proof list, walk every output Value and use each token-name entry under the
  ;; policy as a candidate.  Output Values are checked as positive canonical
  ;; Ledger Values by `(cip143 uplc-script-context)`, so any violation with a
  ;; positive output quantity necessarily appears in this walk.
  (define (programmable-token-property-violation? context)
    (let* ((tx-info (data-field context 0))
           (inputs-list (builtin1 'unListData (data-field tx-info 0)))
           (reference-inputs-list
            (builtin1 'unListData (data-field tx-info 1)))
           (outputs-list (builtin1 'unListData (data-field tx-info 2)))
           (mint-value (data-field tx-info 4))
           (transfer-redeemer (data-field context 1))
           (proof-list
            (builtin1 'unListData (data-field transfer-redeemer 0)))
           (inputs-name "property_inputs")
           (reference-inputs-name "property_reference_inputs")
           (outputs-name "property_outputs")
           (mint-name "property_mint")
           (proofs-name "property_proofs")
           (sum-inputs-name "property_sum_inputs")
           (sum-outputs-name "property_sum_outputs")
           (scan-tokens-name "property_scan_tokens")
           (scan-policies-name "property_scan_policies")
           (scan-outputs-name "property_scan_outputs")
           (scan-proofs-name "property_scan_proofs"))
      (define (fixed functional)
        (vector 'app pfix-hoisted functional))
      (define (sum-functional input?)
        (let* ((self-name
                (if input? "property_sum_input_self"
                    "property_sum_output_self"))
               (policy-name
                (if input? "property_sum_input_policy"
                    "property_sum_output_policy"))
               (token-name
                (if input? "property_sum_input_token"
                    "property_sum_output_token"))
               (remaining-name
                (if input? "property_sum_input_remaining"
                    "property_sum_output_remaining"))
               (entry-name
                (if input? "property_sum_input_entry"
                    "property_sum_output_entry"))
               (self-var (variable-term self-name))
               (policy-var (variable-term policy-name))
               (token-var (variable-term token-name))
               (remaining-var (variable-term remaining-name))
               (entry-var (variable-term entry-name))
               (entry-value
                (if input?
                    (data-field (data-field entry-var 1) 1)
                    (data-field entry-var 1))))
          (lambda-terms
           (list self-name policy-name token-name remaining-name)
           (lazy-if-term
            (builtin1 'nullList remaining-var)
            (int-term 0)
            (bind-term
             entry-name (builtin1 'headList remaining-var)
             (int-add
              (value-quantity policy-var token-var entry-value)
              (apply-terms
               self-var
               (list policy-var token-var
                     (builtin1 'tailList remaining-var)))))))))
      (define (token-scan-functional)
        (let* ((self-name "property_token_self")
               (policy-name "property_token_policy")
               (remaining-name "property_token_remaining")
               (entry-name "property_token_entry")
               (token-name "property_candidate_token")
               (self-var (variable-term self-name))
               (policy-var (variable-term policy-name))
               (remaining-var (variable-term remaining-name))
               (entry-var (variable-term entry-name))
               (token-var (variable-term token-name))
               (input-quantity
                (apply-terms
                 (variable-term sum-inputs-name)
                 (list policy-var token-var
                       (variable-term inputs-name))))
               (output-quantity
                (apply-terms
                 (variable-term sum-outputs-name)
                 (list policy-var token-var
                       (variable-term outputs-name))))
               (mint-quantity
                (value-quantity
                 policy-var token-var (variable-term mint-name))))
          (lambda-terms
           (list self-name policy-name remaining-name)
           (lazy-if-term
            (builtin1 'nullList remaining-var)
            false-term
            (bind-term
             entry-name (builtin1 'headList remaining-var)
             (bind-term
              token-name
              (builtin1 'unBData (pair-first entry-var))
              (lazy-if-term
               ;; Negation of the requested property:
               ;;   input + mint >= output
               (int-less?
                (int-add input-quantity mint-quantity)
                output-quantity)
               true-term
               (apply-terms
                self-var
                (list policy-var
                      (builtin1 'tailList remaining-var))))))))))
      (define (policy-scan-functional)
        (let* ((self-name "property_policy_self")
               (policy-name "property_policy_target")
               (remaining-name "property_policy_remaining")
               (entry-name "property_policy_entry")
               (self-var (variable-term self-name))
               (policy-var (variable-term policy-name))
               (remaining-var (variable-term remaining-name))
               (entry-var (variable-term entry-name)))
          (lambda-terms
           (list self-name policy-name remaining-name)
           (lazy-if-term
            (builtin1 'nullList remaining-var)
            false-term
            (bind-term
             entry-name (builtin1 'headList remaining-var)
             (lazy-if-term
              (bytes-equal?
               policy-var
               (builtin1 'unBData (pair-first entry-var)))
              (apply-terms
               (variable-term scan-tokens-name)
               (list policy-var
                     (builtin1 'unMapData (pair-second entry-var))))
              (apply-terms
               self-var
               (list policy-var
                     (builtin1 'tailList remaining-var)))))))))
      (define (output-scan-functional)
        (let* ((self-name "property_output_self")
               (policy-name "property_output_policy")
               (remaining-name "property_output_remaining")
               (entry-name "property_output_entry")
               (self-var (variable-term self-name))
               (policy-var (variable-term policy-name))
               (remaining-var (variable-term remaining-name))
               (entry-var (variable-term entry-name)))
          (lambda-terms
           (list self-name policy-name remaining-name)
           (lazy-if-term
            (builtin1 'nullList remaining-var)
            false-term
            (bind-term
             entry-name (builtin1 'headList remaining-var)
             (lazy-if-term
              (apply-terms
               (variable-term scan-policies-name)
               (list policy-var
                     (builtin1 'unMapData (data-field entry-var 1))))
              true-term
              (apply-terms
               self-var
               (list policy-var
                     (builtin1 'tailList remaining-var)))))))))
      (define (proof-scan-functional)
        (let* ((self-name "property_proof_self")
               (remaining-name "property_proof_remaining")
               (entry-name "property_proof_entry")
               (policy-name "property_candidate_policy")
               (self-var (variable-term self-name))
               (remaining-var (variable-term remaining-name))
               (entry-var (variable-term entry-name))
               (policy-var (variable-term policy-name)))
          (lambda-terms
           (list self-name remaining-name)
           (lazy-if-term
            (builtin1 'nullList remaining-var)
            false-term
            (bind-term
             entry-name (builtin1 'headList remaining-var)
             (bind-term
              policy-name
              (directory-currency-symbol-at-reference-inputs
               (variable-term reference-inputs-name)
               (builtin1 'unIData entry-var))
              (lazy-if-term
               (apply-terms
                (variable-term scan-outputs-name)
                (list policy-var (variable-term outputs-name)))
               true-term
               (apply-terms
                self-var
                (list (builtin1 'tailList remaining-var))))))))))
      ;; Every fixed point is bound outside every other recursive body.  This
      ;; is the recognizer-friendly UPLC equivalent of local mutually nested
      ;; helpers: recursive bodies call previously bound functions but never
      ;; construct another fixed point during a recursive step.
      (bind-term
       inputs-name inputs-list
       (bind-term
        reference-inputs-name reference-inputs-list
        (bind-term
         outputs-name outputs-list
         (bind-term
          mint-name mint-value
          (bind-term
           proofs-name proof-list
           (bind-term
            sum-inputs-name (fixed (sum-functional #t))
            (bind-term
             sum-outputs-name (fixed (sum-functional #f))
             (bind-term
              scan-tokens-name (fixed (token-scan-functional))
              (bind-term
               scan-policies-name (fixed (policy-scan-functional))
               (bind-term
                scan-outputs-name (fixed (output-scan-functional))
                (bind-term
                 scan-proofs-name (fixed (proof-scan-functional))
                 (apply-terms
                  (variable-term scan-proofs-name)
                  (list (variable-term proofs-name))))))))))))))))

  (define (programmable-token-property-holds? context)
    (bool-not (programmable-token-property-violation? context)))

  ;; Negation of:
  ;;
  ;;   input programmable quantity + minted programmable quantity
  ;;     <= output programmable quantity
  ;;
  ;; Unlike `programmable-token-property-violation?`, a violating token need
  ;; not occur in an output at all.  Candidate token names therefore come from
  ;; two complete positive-availability sources:
  ;;
  ;;   * policies reached by TransferAct.transferProofs, scanning input Values;
  ;;   * `Member` entries in the mint/proof lockstep walk, scanning mint Value.
  ;;
  ;; Each candidate is then totaled independently across every input and
  ;; output and looked up in mint under the identical (policy, token-name).
  (define (programmable-token-output-shortfall? context)
    (let* ((tx-info (data-field context 0))
           (inputs-list (builtin1 'unListData (data-field tx-info 0)))
           (reference-inputs-list
            (builtin1 'unListData (data-field tx-info 1)))
           (outputs-list (builtin1 'unListData (data-field tx-info 2)))
           (mint-value (data-field tx-info 4))
           (mint-entries (builtin1 'unMapData mint-value))
           (decoded-mint (builtin1 'unValueData mint-value))
           (transfer-redeemer (data-field context 1))
           (transfer-proof-list
            (builtin1 'unListData (data-field transfer-redeemer 0)))
           (mint-proof-list
            (builtin1 'unListData (data-field transfer-redeemer 3)))
           (params-reference-index
            (builtin1 'unIData (data-field transfer-redeemer 4)))
           (params-reference-input
            (list-at reference-inputs-list params-reference-index))
           (params-output (data-field params-reference-input 1))
           (params-inline-datum
            (data-field (data-field params-output 2) 0))
           (global-params-fields
            (builtin1 'unListData params-inline-datum))
           (programmable-logic-credential
            (list-nth global-params-fields 1))
           (inputs-name "shortfall_inputs")
           (reference-inputs-name "shortfall_reference_inputs")
           (outputs-name "shortfall_outputs")
           (programmable-logic-credential-name
            "shortfall_programmable_logic_credential")
           (mint-name "shortfall_mint")
           (decoded-mint-name "shortfall_decoded_mint")
           (mint-entries-name "shortfall_mint_entries")
           (transfer-proofs-name "shortfall_transfer_proofs")
           (mint-proofs-name "shortfall_mint_proofs")
           (aggregate-name "shortfall_aggregate")
           (aggregated-inputs-name "shortfall_aggregated_inputs")
           (aggregated-outputs-name "shortfall_aggregated_outputs")
           (aggregated-input-entries-name
            "shortfall_aggregated_input_entries")
           (scan-tokens-name "shortfall_scan_tokens")
           (scan-policies-name "shortfall_scan_policies")
           (scan-transfer-proofs-name "shortfall_scan_transfer_proofs")
           (scan-mint-proofs-name "shortfall_scan_mint_proofs"))
      (define (fixed functional)
        (vector 'app pfix-hoisted functional))
      ;; Aggregate each UTxO list exactly once.  The previous prototype
      ;; re-scanned both lists for every candidate token, multiplying the
      ;; symbolic lookup relation by candidates x inputs x outputs.
      (define (aggregate-functional)
        (let* ((self-name "shortfall_aggregate_self")
               (accumulator-name "shortfall_aggregate_accumulator")
               (remaining-name "shortfall_aggregate_remaining")
               (input-mode-name "shortfall_aggregate_input_mode")
               (entry-name "shortfall_aggregate_entry")
               (tx-out-name "shortfall_aggregate_tx_out")
               (self-var (variable-term self-name))
               (accumulator-var (variable-term accumulator-name))
               (remaining-var (variable-term remaining-name))
               (input-mode-var (variable-term input-mode-name))
               (entry-var (variable-term entry-name))
               (tx-out-var (variable-term tx-out-name))
               (tx-out
                (lazy-if-term
                 input-mode-var
                 (data-field entry-var 1)
                 entry-var))
               (entry-value (data-field tx-out-var 1))
               (payment-credential
                (data-field (data-field tx-out-var 0) 0)))
          (lambda-terms
           (list self-name accumulator-name remaining-name input-mode-name)
           (lazy-if-term
            (builtin1 'nullList remaining-var)
            accumulator-var
            (bind-term
             entry-name (builtin1 'headList remaining-var)
             (bind-term
              tx-out-name tx-out
              (lazy-if-term
               (data-equal?
                payment-credential
                (variable-term programmable-logic-credential-name))
               (apply-terms
                self-var
                (list
                 (builtin2
                  'unionValue
                  accumulator-var
                  (builtin1 'unValueData entry-value)
                  0)
                 (builtin1 'tailList remaining-var)
                 input-mode-var))
               (apply-terms
                self-var
                (list accumulator-var
                      (builtin1 'tailList remaining-var)
                      input-mode-var)))))))))
      (define (token-scan-functional)
        (let* ((self-name "shortfall_token_self")
               (policy-name "shortfall_token_policy")
               (remaining-name "shortfall_token_remaining")
               (entry-name "shortfall_token_entry")
               (token-name "shortfall_candidate_token")
               (self-var (variable-term self-name))
               (policy-var (variable-term policy-name))
               (remaining-var (variable-term remaining-name))
               (entry-var (variable-term entry-name))
               (token-var (variable-term token-name))
               (input-quantity
                (decoded-value-quantity
                 policy-var token-var
                 (variable-term aggregated-inputs-name)))
               (output-quantity
                (decoded-value-quantity
                 policy-var token-var
                 (variable-term aggregated-outputs-name)))
               (mint-quantity
                (decoded-value-quantity
                 policy-var token-var
                 (variable-term decoded-mint-name))))
          (lambda-terms
           (list self-name policy-name remaining-name)
           (lazy-if-term
            (builtin1 'nullList remaining-var)
            false-term
            (bind-term
             entry-name (builtin1 'headList remaining-var)
             (bind-term
              token-name
              (builtin1 'unBData (pair-first entry-var))
              (lazy-if-term
               ;; Counterexample to input + mint <= output.
               (int-less?
                output-quantity
                (int-add input-quantity mint-quantity))
               true-term
               (apply-terms
                self-var
                (list policy-var
                      (builtin1 'tailList remaining-var))))))))))
      (define (policy-scan-functional)
        (let* ((self-name "shortfall_policy_self")
               (policy-name "shortfall_policy_target")
               (remaining-name "shortfall_policy_remaining")
               (entry-name "shortfall_policy_entry")
               (self-var (variable-term self-name))
               (policy-var (variable-term policy-name))
               (remaining-var (variable-term remaining-name))
               (entry-var (variable-term entry-name)))
          (lambda-terms
           (list self-name policy-name remaining-name)
           (lazy-if-term
            (builtin1 'nullList remaining-var)
            false-term
            (bind-term
             entry-name (builtin1 'headList remaining-var)
             (lazy-if-term
              (bytes-equal?
               policy-var
               (builtin1 'unBData (pair-first entry-var)))
              (apply-terms
               (variable-term scan-tokens-name)
               (list policy-var
                     (builtin1 'unMapData (pair-second entry-var))))
              (apply-terms
               self-var
               (list policy-var
                     (builtin1 'tailList remaining-var)))))))))
      (define (transfer-proof-scan-functional)
        (let* ((self-name "shortfall_transfer_proof_self")
               (proofs-name "shortfall_transfer_proof_remaining_proofs")
               (entries-name "shortfall_transfer_proof_remaining_entries")
               (proof-name "shortfall_transfer_proof")
               (policy-entry-name "shortfall_transfer_policy_entry")
               (policy-name "shortfall_transfer_policy")
               (directory-policy-name "shortfall_transfer_directory_policy")
               (self-var (variable-term self-name))
               (proofs-var (variable-term proofs-name))
               (entries-var (variable-term entries-name))
               (proof-var (variable-term proof-name))
               (policy-entry-var (variable-term policy-entry-name))
               (policy-var (variable-term policy-name))
               (directory-policy-var
                (variable-term directory-policy-name)))
          (lambda-terms
           (list self-name proofs-name entries-name)
           (lazy-if-term
            (builtin1 'nullList entries-var)
            false-term
            (bind-term
             policy-entry-name (builtin1 'headList entries-var)
             (bind-term
              policy-name
              (builtin1 'unBData (pair-first policy-entry-var))
              (lazy-if-term
               ;; `pvalueFromCred` strips Ada before transfer proofs are
               ;; consumed, so the empty currency-symbol entry takes no proof.
               (bytes-equal? policy-var empty-bytes-term)
               (apply-terms
                self-var
                (list proofs-var
                      (builtin1 'tailList entries-var)))
               (bind-term
                proof-name (builtin1 'headList proofs-var)
                (bind-term
                 directory-policy-name
                 (directory-currency-symbol-at-reference-inputs
                  (variable-term reference-inputs-name)
                  (builtin1 'unIData proof-var))
                 (lazy-if-term
                  (bytes-equal? policy-var directory-policy-var)
                  (lazy-if-term
                   (apply-terms
                    (variable-term scan-tokens-name)
                    (list
                     policy-var
                     (builtin1 'unMapData
                               (pair-second policy-entry-var))))
                   true-term
                   (lazy-if-term
                    (apply-terms
                     (variable-term scan-policies-name)
                     (list policy-var
                           (variable-term mint-entries-name)))
                    true-term
                    (apply-terms
                     self-var
                     (list (builtin1 'tailList proofs-var)
                           (builtin1 'tailList entries-var)))))
                  false-term))))))))))
      (define (mint-proof-scan-functional)
        (let* ((self-name "shortfall_mint_proof_self")
               (proofs-name "shortfall_mint_proof_remaining_proofs")
               (entries-name "shortfall_mint_proof_remaining_entries")
               (proof-name "shortfall_mint_proof")
               (policy-entry-name "shortfall_mint_policy_entry")
               (policy-name "shortfall_mint_policy")
               (self-var (variable-term self-name))
               (proofs-var (variable-term proofs-name))
               (entries-var (variable-term entries-name))
               (proof-var (variable-term proof-name))
               (policy-entry-var (variable-term policy-entry-name))
               (policy-var (variable-term policy-name)))
          (lambda-terms
           (list self-name proofs-name entries-name)
           (lazy-if-term
            (builtin1 'nullList entries-var)
            false-term
            (bind-term
             proof-name (builtin1 'headList proofs-var)
             (bind-term
              policy-entry-name (builtin1 'headList entries-var)
              (bind-term
               policy-name
               (builtin1 'unBData (pair-first policy-entry-var))
               (lazy-if-term
                ;; Ada is the empty currency symbol and is never a
                ;; programmable token.  A ledger-produced mint Value cannot
                ;; contain it, but the raw-Data domain deliberately permits
                ;; malformed ledger values, so ignore it explicitly here.
                (bytes-equal? policy-var empty-bytes-term)
                (apply-terms
                 self-var
                 (list (builtin1 'tailList proofs-var)
                       (builtin1 'tailList entries-var)))
                (lazy-if-term
                 (lazy-and
                  (int-equal?
                   (data-constructor-tag proof-var) (int-term 0))
                  (apply-terms
                   (variable-term scan-tokens-name)
                   (list
                    policy-var
                    (builtin1 'unMapData
                              (pair-second policy-entry-var)))))
                 true-term
                 (apply-terms
                  self-var
                  (list (builtin1 'tailList proofs-var)
                        (builtin1 'tailList entries-var))))))))))))
      (bind-term
       inputs-name inputs-list
       (bind-term
        reference-inputs-name reference-inputs-list
        (bind-term
         outputs-name outputs-list
         (bind-term
          programmable-logic-credential-name programmable-logic-credential
          (bind-term
           mint-name mint-value
           (bind-term
           decoded-mint-name decoded-mint
           (bind-term
            mint-entries-name mint-entries
            (bind-term
             transfer-proofs-name transfer-proof-list
             (bind-term
              mint-proofs-name mint-proof-list
              (bind-term
               aggregate-name (fixed (aggregate-functional))
               (bind-term
                aggregated-inputs-name
                (apply-terms
                 (variable-term aggregate-name)
                 (list empty-decoded-value
                       (variable-term inputs-name)
                       true-term))
                (bind-term
                 aggregated-outputs-name
                 (apply-terms
                  (variable-term aggregate-name)
                  (list empty-decoded-value
                        (variable-term outputs-name)
                        false-term))
                 (bind-term
                  aggregated-input-entries-name
                  (builtin1
                   'unMapData
                   (builtin1
                    'valueData
                    (variable-term aggregated-inputs-name)))
                  (bind-term
                   scan-tokens-name (fixed (token-scan-functional))
                   (bind-term
                    scan-policies-name (fixed (policy-scan-functional))
                    (bind-term
                     scan-transfer-proofs-name
                     (fixed (transfer-proof-scan-functional))
                     (bind-term
                      scan-mint-proofs-name
                      (fixed (mint-proof-scan-functional))
                      (lazy-if-term
                       (apply-terms
                        (variable-term scan-transfer-proofs-name)
                        (list
                         (variable-term transfer-proofs-name)
                         (variable-term aggregated-input-entries-name)))
                       true-term
                       (apply-terms
                        (variable-term scan-mint-proofs-name)
                        (list (variable-term mint-proofs-name)
                              (variable-term mint-entries-name)))))))))))))))))))))))

  (define (programmable-token-input-covers-output? context token-name)
    (call-with-values
     (lambda () (programmable-token-quantities context token-name))
     (lambda (programmable-input-quantity
              programmable-output-quantity
              programmable-mint-quantity)
       ;; Mint is returned for the loose ledger-validity condition. The
       ;; requested withdrawal property itself compares UTxO input and output
       ;; quantities, so it is exactly output <= input.
       (int-less-equal?
        programmable-output-quantity programmable-input-quantity))))

  (define (script-context-list-counts context)
    (let* ((tx-info (data-field context 0))
           (inputs (builtin1 'unListData (data-field tx-info 0)))
           (reference-inputs (builtin1 'unListData (data-field tx-info 1)))
           (outputs (builtin1 'unListData (data-field tx-info 2))))
      (values (uplc-list-length inputs)
              (uplc-list-length outputs)
              (uplc-list-length reference-inputs))))

  (define (collection-bound-constraints context collection-limits)
    (if collection-limits
        (call-with-values
         (lambda () (script-context-list-counts context))
         (lambda (input-count output-count reference-input-count)
           (list
            (int-less-equal?
             input-count (int-term (car collection-limits)))
            (int-less-equal?
             output-count (int-term (cadr collection-limits)))
            (int-less-equal?
             reference-input-count (int-term (caddr collection-limits))))))
        '()))

  (define (normalize-collection-limits collection-limits)
    (cond
     ((not collection-limits) #f)
     ((list? collection-limits) collection-limits)
     (else
      (list collection-limits collection-limits collection-limits))))

  (define (programmable-token-violation-predicate* context token-name
                                                    observations
                                                    collection-limits)
    (let ((collection-constraints
           (collection-bound-constraints context collection-limits)))
      (call-with-values
       (lambda () (programmable-token-quantities context token-name))
       (lambda (programmable-input-quantity
                programmable-output-quantity
                programmable-mint-quantity)
         ;; Bind the three UPLC scan results once.  Repeating their syntax at
         ;; every constraint would create distinct native recursive functions
         ;; for semantically identical calls and hide Boolean complements from
         ;; the expression-sharing pass.
         (let* ((input-name "property_input_quantity")
                (output-name "property_output_quantity")
                (mint-name "property_mint_quantity")
                (input-quantity (variable-term input-name))
                (output-quantity (variable-term output-name))
                (mint-quantity (variable-term mint-name))
                (available-quantity
                 (int-add input-quantity mint-quantity))
                (conservation
                 (int-equal? available-quantity
                             output-quantity))
                ;; Negation of the requested quantity relation:
                ;;   input UTxO quantity >= output UTxO quantity
                (violation
                 (bool-not
                  (int-less-equal?
                   output-quantity input-quantity)))
                (body
                 (and-all
                  (append
                   (list
                    (int-less? (int-term 0) input-quantity)
                    (int-less-equal? input-quantity (int-term 20))
                    (int-less-equal? (int-term 0) mint-quantity)
                    (int-less-equal? mint-quantity (int-term 20))
                    (int-less-equal? (int-term 0) output-quantity)
                    (int-less-equal? output-quantity (int-term 40))
                    violation)
                   collection-constraints
                   (if observations
                       (list
                        (int-equal? input-quantity (car observations))
                        (int-equal? output-quantity (cadr observations))
                        (int-equal? mint-quantity (caddr observations)))
                       '())
                   (list conservation)))))
           ;; This is intentionally a loose validity domain. The context
           ;; skeleton supplies ledger-shaped owners, proofs, withdrawals and
           ;; reference inputs. Optional collection bounds are retained only
           ;; for the legacy arbitrary-context experiment; the Ledger-shaped
           ;; query supplies none. Every balance expression is the amount
           ;; returned by lookupCoin for the linked-list policy and TOKEN-NAME.
           (bind-term
            input-name programmable-input-quantity
            (bind-term
             output-name programmable-output-quantity
             (bind-term
              mint-name programmable-mint-quantity body))))))))

  (define programmable-token-violation-predicate
    (case-lambda
     ((context token-name)
      (programmable-token-violation-predicate*
       context token-name #f #f))
     ((context token-name collection-limits)
      (programmable-token-violation-predicate*
       context token-name #f
       (normalize-collection-limits collection-limits)))))

  ;; Diagnostic form used by the fixture-free runner. The extra integers do
  ;; not restrict the query: they are existential model aliases for the three
  ;; quantities computed by the UPLC scans and lookupCoin calls.
  (define programmable-token-violation-predicate/observed
    (case-lambda
     ((context token-name input-quantity output-quantity mint-quantity)
      (programmable-token-violation-predicate*
       context token-name
       (list input-quantity output-quantity mint-quantity)
       #f))
     ((context token-name input-quantity output-quantity mint-quantity
               collection-limits)
      (programmable-token-violation-predicate*
       context token-name
       (list input-quantity output-quantity mint-quantity)
       (normalize-collection-limits collection-limits)))))
)
