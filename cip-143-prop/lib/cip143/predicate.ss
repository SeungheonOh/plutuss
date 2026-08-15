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
          programmable-token-property-holds?
          programmable-token-property-violation?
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
      ((unConstrData unMapData unListData unIData unBData)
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
