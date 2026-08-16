;;; UPLC-side structural domain for the fixture-free WSC query.
;;;
;;; This module deliberately builds an ordinary UPLC Boolean term.  It does
;;; not add SMT assertions or construct a ScriptContext outside the program.
;;; Malformed data is rejected before the production validator and property
;;; predicate are evaluated.
(library (cip143 uplc-script-context)
  (export ledger-v3-transfer-script-context-valid?
          reachable-wsc-pre-state?
          wsc-transfer-script-context-valid?
          wsc-transfer-script-context-valid?/bounded)
  (import (chezscheme)
          (plutuss builtins))

  (define (var name) (vector 'var name))
  (define (lam name body) (vector 'lam name body))
  (define (app function argument) (vector 'app function argument))
  (define (delay-term term) (vector 'delay term))
  (define (force-term term) (vector 'force term))
  (define (constant type value) (vector 'con (cons type value)))
  (define true-term (constant 'bool #t))
  (define false-term (constant 'bool #f))
  (define unit-term (constant 'unit '()))
  (define zero-term (constant 'integer 0))
  (define empty-bytes-term
    (constant 'bytestring (make-bytevector 0)))
  (define (integer-term value) (constant 'integer value))

  (define (apply-all function arguments)
    (fold-left app function arguments))

  (define (force-n count term)
    (if (= count 0)
        term
        (force-n (- count 1) (force-term term))))

  (define (builtin-call name arguments)
    (let ((descriptor (builtin-lookup name)))
      (unless descriptor
        (assertion-violation 'uplc-script-context
                             "unknown UPLC builtin" name))
      (apply-all
       (force-n (bdesc-forces descriptor) (vector 'builtin descriptor))
       arguments)))

  (define (bind name value body)
    (app (lam name body) value))

  (define (lazy-if condition yes no)
    (force-term
     (builtin-call
      "ifThenElse"
      (list condition (delay-term yes) (delay-term no)))))

  (define (lazy-and left right)
    (lazy-if left right false-term))

  (define (lazy-or left right)
    (lazy-if left true-term right))

  (define (bool-not value)
    (lazy-if value false-term true-term))

  (define (and-all predicates)
    (fold-right lazy-and true-term predicates))

  (define (or-all predicates)
    (fold-right lazy-or false-term predicates))

  (define (int-equal? left right)
    (builtin-call "equalsInteger" (list left right)))

  (define (int-less-equal? left right)
    (builtin-call "lessThanEqualsInteger" (list left right)))

  (define (int-less? left right)
    (builtin-call "lessThanInteger" (list left right)))

  (define (bytes-equal? left right)
    (builtin-call "equalsByteString" (list left right)))

  (define (data-equal? left right)
    (builtin-call "equalsData" (list left right)))

  (define (null-list? items)
    (builtin-call "nullList" (list items)))

  (define (uplc-list-head items)
    (builtin-call "headList" (list items)))

  (define (uplc-list-tail items)
    (builtin-call "tailList" (list items)))

  (define (uplc-list-at items index)
    (if (= index 0)
        (uplc-list-head items)
        (uplc-list-at (uplc-list-tail items) (- index 1))))

  (define (pair-first pair)
    (builtin-call "fstPair" (list pair)))

  (define (pair-second pair)
    (builtin-call "sndPair" (list pair)))

  (define canonical-pfix
    (let ((half
           (lam "x"
                (app
                 (var "f")
                 (lam "v"
                      (app (app (var "x") (var "x")) (var "v")))))))
      (lam "f" (app half half))))

  ;; chooseData is strict in its six arguments.  Supplying delayed branches
  ;; and forcing only the selected one makes the projections below safe for an
  ;; arbitrary SMT Data constructor.
  (define (data-case datum constr-case map-case list-case int-case bytes-case)
    (force-term
     (builtin-call
      "chooseData"
      (list datum
            (delay-term constr-case)
            (delay-term map-case)
            (delay-term list-case)
            (delay-term int-case)
            (delay-term bytes-case)))))

  (define (data-constr? datum)
    (data-case datum true-term false-term false-term false-term false-term))

  (define (data-map? datum)
    (data-case datum false-term true-term false-term false-term false-term))

  (define (data-list? datum)
    (data-case datum false-term false-term true-term false-term false-term))

  (define (data-int? datum)
    (data-case datum false-term false-term false-term true-term false-term))

  (define (data-bytes? datum)
    (data-case datum false-term false-term false-term false-term true-term))

  (define (unconstr datum)
    (builtin-call "unConstrData" (list datum)))

  (define (unlist datum)
    (builtin-call "unListData" (list datum)))

  (define (unmap datum)
    (builtin-call "unMapData" (list datum)))

  (define (unint datum)
    (builtin-call "unIData" (list datum)))

  (define (validate-exact-list items validators)
    (if (null? validators)
        (null-list? items)
        (lazy-if
         (null-list? items)
         false-term
         (lazy-and
          ((car validators) (uplc-list-head items))
          (validate-exact-list (uplc-list-tail items) (cdr validators))))))

  (define (constructor-valid? datum tag validators)
    (lazy-if
     (data-constr? datum)
     (bind
      "constructor_pair" (unconstr datum)
      (lazy-and
       (int-equal? (pair-first (var "constructor_pair"))
                   (integer-term tag))
       (validate-exact-list
        (pair-second (var "constructor_pair")) validators)))
     false-term))

  (define (list-data-valid? datum items-valid?)
    (lazy-if (data-list? datum)
             (items-valid? (unlist datum))
             false-term))

  (define (map-data-valid? datum entries-valid?)
    (lazy-if (data-map? datum)
             (entries-valid? (unmap datum))
             false-term))

  (define (all-list-elements? items element-valid?)
    (let* ((self (var "list_self"))
           (remaining (var "list_remaining"))
           (item (var "list_item"))
           (functional
            (lam
             "list_self"
             (lam
              "list_remaining"
              (lazy-if
               (null-list? remaining)
               true-term
               (bind
                "list_item" (uplc-list-head remaining)
                (lazy-and
                 (element-valid? item)
                 (app self (uplc-list-tail remaining)))))))))
      (app (app canonical-pfix functional) items)))

  ;; Build a finite UPLC decision tree for `length(items) <= maximum`.
  ;; This is deliberately host-unrolled rather than expressed with pfix: the
  ;; cardinality bound is part of the symbolic input domain and must not move
  ;; when CEK recursion fuel changes.
  (define (list-length-at-most? items maximum)
    (unless (and (integer? maximum) (exact? maximum) (>= maximum 0))
      (assertion-violation
       'uplc-script-context
       "collection maximum must be a nonnegative exact integer"
       maximum))
    (let build ((remaining items) (slots maximum))
      (if (= slots 0)
          (null-list? remaining)
          (lazy-if
           (null-list? remaining)
           true-term
           (build (uplc-list-tail remaining) (- slots 1))))))

  (define (data-list-length-at-most? datum maximum)
    (lazy-if
     (data-list? datum)
     (list-length-at-most? (unlist datum) maximum)
     false-term))

  (define (data-map-length-at-most? datum maximum)
    (lazy-if
     (data-map? datum)
     (list-length-at-most? (unmap datum) maximum)
     false-term))

  ;; A fused finite traversal both validates every element and rejects a
  ;; nonempty tail at the cardinality ceiling.  Unlike `all-list-elements?`,
  ;; the generated UPLC contains no fixpoint.
  (define (all-list-elements-at-most? items maximum element-valid?)
    (unless (and (integer? maximum) (exact? maximum) (>= maximum 0))
      (assertion-violation
       'uplc-script-context
       "collection maximum must be a nonnegative exact integer"
       maximum))
    (let build ((remaining items) (slots maximum))
      (if (= slots 0)
          (null-list? remaining)
          (lazy-if
           (null-list? remaining)
           true-term
           (bind
            "bounded_list_item" (uplc-list-head remaining)
            (lazy-and
             (element-valid? (var "bounded_list_item"))
             (build (uplc-list-tail remaining) (- slots 1))))))))

  (define (all-map-entries-at-most? entries maximum entry-valid?)
    (all-list-elements-at-most?
     entries maximum
     (lambda (entry)
       (entry-valid? (pair-first entry) (pair-second entry)))))

  (define (all-map-entries? entries entry-valid?)
    (let* ((self (var "map_self"))
           (remaining (var "map_remaining"))
           (entry (var "map_entry"))
           (functional
            (lam
             "map_self"
             (lam
              "map_remaining"
              (lazy-if
               (null-list? remaining)
               true-term
               (bind
                "map_entry" (uplc-list-head remaining)
                (lazy-and
                 (entry-valid? (pair-first entry) (pair-second entry))
                 (app self (uplc-list-tail remaining)))))))))
      (app (app canonical-pfix functional) entries)))

  (define (map-contains-data-entry? entries target-key target-value)
    (let* ((self (var "entry_search_self"))
           (remaining (var "entry_search_remaining"))
           (entry (var "entry_search_entry"))
           (functional
            (lam
             "entry_search_self"
             (lam
              "entry_search_remaining"
              (lazy-if
               (null-list? remaining)
               false-term
               (bind
                "entry_search_entry" (uplc-list-head remaining)
                (lazy-if
                 (lazy-and
                  (data-equal? (pair-first entry) target-key)
                  (data-equal? (pair-second entry) target-value))
                 true-term
                 (app self (uplc-list-tail remaining)))))))))
      (app (app canonical-pfix functional) entries)))

  (define (map-contains-data-entry-at-most?
           entries maximum target-key target-value)
    (unless (and (integer? maximum) (exact? maximum) (>= maximum 0))
      (assertion-violation
       'uplc-script-context
       "collection maximum must be a nonnegative exact integer"
       maximum))
    (let build ((remaining entries) (slots maximum))
      (if (= slots 0)
          false-term
          (lazy-if
           (null-list? remaining)
           false-term
           (bind
            "bounded_entry_search_entry" (uplc-list-head remaining)
            (lazy-if
             (lazy-and
              (data-equal?
               (pair-first (var "bounded_entry_search_entry")) target-key)
              (data-equal?
               (pair-second (var "bounded_entry_search_entry")) target-value))
             true-term
             (build (uplc-list-tail remaining) (- slots 1))))))))

  (define (nonnegative-integer-data? datum)
    (lazy-if
     (data-int? datum)
     (int-less-equal? zero-term (unint datum))
     false-term))

  (define (integer-42-data? datum)
    (lazy-if
     (data-int? datum)
     (int-equal? (unint datum) (integer-term 42))
     false-term))

  (define (credential-valid? datum)
    (lazy-or
     (constructor-valid? datum 0 (list data-bytes?))
     (constructor-valid? datum 1 (list data-bytes?))))

  (define (staking-credential-valid? datum)
    (lazy-or
     (constructor-valid? datum 0 (list credential-valid?))
     (constructor-valid?
      datum 1 (list data-int? data-int? data-int?))))

  (define (maybe-staking-credential-valid? datum)
    (lazy-or
     (constructor-valid? datum 0 (list staking-credential-valid?))
     (constructor-valid? datum 1 '())))

  (define (address-valid? datum)
    (constructor-valid?
     datum 0 (list credential-valid? maybe-staking-credential-valid?)))

  (define (tx-out-ref-valid? datum)
    (constructor-valid?
     datum 0 (list data-bytes? nonnegative-integer-data?)))

  (define (wsc-global-params-datum-valid? datum)
    (list-data-valid?
     datum
     (lambda (items)
       (validate-exact-list
        items
        (list data-bytes?
              credential-valid?
              credential-valid?
              credential-valid?)))))

  (define (wsc-directory-node-datum-valid? datum)
    (list-data-valid?
     datum
     (lambda (items)
       (validate-exact-list
        items
        (list data-bytes?
              data-bytes?
              credential-valid?
              credential-valid?
              data-bytes?)))))

  (define (wsc-utxo-datum-valid? datum)
    (or-all
     (list (wsc-global-params-datum-valid? datum)
           (wsc-directory-node-datum-valid? datum)
           (integer-42-data? datum))))

  (define (wsc-output-datum-valid? datum)
    (or-all
     (list
      (constructor-valid? datum 0 '())
      (constructor-valid? datum 1 (list data-bytes?))
      (constructor-valid? datum 2 (list wsc-utxo-datum-valid?)))))

  ;; An inline datum is an arbitrary Plutus Data value at the Ledger API
  ;; boundary.  Protocol-specific restrictions belong to
  ;; `reachable-wsc-pre-state?`, not to Ledger decoding.
  (define (ledger-output-datum-valid? datum)
    (or-all
     (list
      (constructor-valid? datum 0 '())
      (constructor-valid? datum 1 (list data-bytes?))
      (constructor-valid? datum 2 (list (lambda (ignored) true-term))))))

  (define (maybe-script-hash-valid? datum)
    (lazy-or
     (constructor-valid? datum 0 (list data-bytes?))
     (constructor-valid? datum 1 '())))

  (define empty-value
    (builtin-call
     "unValueData"
     (list
      (builtin-call
       "mapData"
       (list (builtin-call "mkNilPairData" (list unit-term)))))))

  ;; Ledger-produced TxOut Values always carry positive lovelace as their
  ;; first canonical entry: empty currency symbol, empty token name. WSC's
  ;; `pstripAdaH` relies on this invariant and removes that first entry without
  ;; re-checking its key.
  (define (ada-headed-ledger-value? datum)
    (lazy-if
     (data-map? datum)
     (bind
      "ada_outer_entries" (unmap datum)
      (lazy-if
       (null-list? (var "ada_outer_entries"))
       false-term
       (bind
        "ada_outer_entry" (uplc-list-head (var "ada_outer_entries"))
        (lazy-and
         (data-bytes? (pair-first (var "ada_outer_entry")))
         (lazy-and
          (bytes-equal?
           (builtin-call
            "unBData" (list (pair-first (var "ada_outer_entry"))))
           empty-bytes-term)
          (lazy-and
           (data-map? (pair-second (var "ada_outer_entry")))
           (bind
            "ada_token_entries"
            (unmap (pair-second (var "ada_outer_entry")))
            (lazy-if
             (null-list? (var "ada_token_entries"))
             false-term
             (bind
              "ada_token_entry"
              (uplc-list-head (var "ada_token_entries"))
              (and-all
               (list
                (data-bytes? (pair-first (var "ada_token_entry")))
                (bytes-equal?
                 (builtin-call
                  "unBData"
                  (list (pair-first (var "ada_token_entry"))))
                 empty-bytes-term)
                (data-int? (pair-second (var "ada_token_entry")))
                (int-less?
                 zero-term
                 (builtin-call
                  "unIData"
                  (list (pair-second (var "ada_token_entry")))))
                (null-list?
                 (uplc-list-tail
                  (var "ada_token_entries"))))))))))))))
     false-term))

  ;; A ledger TxInfo mint Value can be empty or contain non-Ada policies, but
  ;; it can never mint/burn lovelace. Canonical ordering makes checking only
  ;; the first policy sufficient to exclude the empty currency symbol.
  (define (mint-excludes-ada? datum)
    (lazy-if
     (data-map? datum)
     (bind
      "mint_outer_entries" (unmap datum)
      (lazy-if
       (null-list? (var "mint_outer_entries"))
       true-term
       (bind
        "mint_outer_entry" (uplc-list-head (var "mint_outer_entries"))
        (lazy-and
         (data-bytes? (pair-first (var "mint_outer_entry")))
         (bool-not
          (bytes-equal?
           (builtin-call
            "unBData" (list (pair-first (var "mint_outer_entry"))))
           empty-bytes-term))))))
     false-term))

  (define (canonical-value-valid? datum nonnegative?)
    (lazy-if
     (data-map? datum)
     (bind
      "decoded_value" (builtin-call "unValueData" (list datum))
      (lazy-and
       ;; This round trip states canonical CIP-153 Value encoding entirely in
       ;; UPLC.  Invalid ordering, key types, key sizes, zero quantities, or
       ;; signed-128 overflow makes unValueData fail instead of satisfying the
       ;; query.
       (data-equal?
        datum
        (builtin-call "valueData" (list (var "decoded_value"))))
       (if nonnegative?
           ;; valueContains rejects a negative quantity in either operand.  An
           ;; empty target then turns it into a cheap non-negativity check.
           (builtin-call
            "valueContains" (list (var "decoded_value") empty-value))
           true-term)))
     false-term))

  ;; Match the finite frontiers used by the compiler's UPLC Value builtins.
  ;; The outer map contains currency policies and every value is an inner
  ;; token-name map.  This predicate constrains only those cardinalities; the
  ;; canonical encoding and quantity rules are still checked by
  ;; `canonical-value-valid?` through the real UPLC builtins.
  (define (value-cardinality-bounded?
           datum policy-maximum token-maximum)
    (lazy-if
     (data-map? datum)
     (all-map-entries-at-most?
      (unmap datum) policy-maximum
      (lambda (ignored-policy token-map)
        (lazy-if
         (data-map? token-map)
         (list-length-at-most? (unmap token-map) token-maximum)
         false-term)))
     false-term))

  (define (tx-out-valid-with-datum? datum output-datum-validator)
    (constructor-valid?
     datum 0
     (list address-valid?
           (lambda (value)
             (lazy-and
              (canonical-value-valid? value #t)
              (ada-headed-ledger-value? value)))
           output-datum-validator
           maybe-script-hash-valid?)))

  (define (tx-out-valid? datum)
    (tx-out-valid-with-datum? datum wsc-output-datum-valid?))

  (define (tx-out-valid?/bounded
           datum policy-maximum token-maximum)
    (constructor-valid?
     datum 0
     (list address-valid?
           (lambda (value)
             (lazy-and
              (value-cardinality-bounded?
               value policy-maximum token-maximum)
              (lazy-and
               (canonical-value-valid? value #t)
               (ada-headed-ledger-value? value))))
           wsc-output-datum-valid?
           maybe-script-hash-valid?)))

  (define (ledger-tx-out-valid? datum)
    ;; This is intentionally the Ledger *envelope* used for the proof
    ;; over-approximation.  Real ledger Values are a subset of Map Data; the
    ;; production validator and explicit quantity predicate still execute
    ;; unValueData on every Value relevant to the counterexample.  Repeating a
    ;; full canonical-Value traversal over every unrelated UTxO made the domain
    ;; checker dominate the query without being needed for an UNSAT proof over
    ;; the larger domain.
    (constructor-valid?
     datum 0
     (list address-valid?
           data-map?
           ledger-output-datum-valid?
           maybe-script-hash-valid?)))

  (define (tx-in-info-valid-with-output? datum output-validator)
    (constructor-valid?
     datum 0 (list tx-out-ref-valid? output-validator)))

  (define (tx-in-info-valid? datum)
    (tx-in-info-valid-with-output? datum tx-out-valid?))

  (define (ledger-tx-in-info-valid? datum)
    (tx-in-info-valid-with-output? datum ledger-tx-out-valid?))

  (define (tx-input-list-valid-with-output? datum input-validator)
    (list-data-valid?
     datum
     (lambda (items) (all-list-elements? items input-validator))))

  (define (tx-input-list-valid? datum)
    (tx-input-list-valid-with-output? datum tx-in-info-valid?))

  (define (tx-input-list-valid?/bounded
           datum maximum policy-maximum token-maximum)
    (list-data-valid?
     datum
     (lambda (items)
       (all-list-elements-at-most?
        items maximum
        (lambda (tx-in)
          (tx-in-info-valid-with-output?
           tx-in
           (lambda (tx-out)
             (tx-out-valid?/bounded
              tx-out policy-maximum token-maximum))))))))

  (define (ledger-tx-input-list-valid? datum)
    (tx-input-list-valid-with-output? datum ledger-tx-in-info-valid?))

  (define (tx-output-list-valid-with-output? datum output-validator)
    (list-data-valid?
     datum
     (lambda (items) (all-list-elements? items output-validator))))

  (define (tx-output-list-valid? datum)
    (tx-output-list-valid-with-output? datum tx-out-valid?))

  (define (tx-output-list-valid?/bounded
           datum maximum policy-maximum token-maximum)
    (list-data-valid?
     datum
     (lambda (items)
       (all-list-elements-at-most?
        items maximum
        (lambda (tx-out)
          (tx-out-valid?/bounded
           tx-out policy-maximum token-maximum))))))

  (define (ledger-tx-output-list-valid? datum)
    (tx-output-list-valid-with-output? datum ledger-tx-out-valid?))

  (define (withdrawals-valid? datum)
    (map-data-valid?
     datum
     (lambda (entries)
       (all-map-entries?
        entries
        (lambda (credential amount)
          (lazy-and (credential-valid? credential)
                    (nonnegative-integer-data? amount)))))))

  (define (withdrawals-valid?/bounded datum maximum)
    (map-data-valid?
     datum
     (lambda (entries)
       (all-map-entries-at-most?
        entries maximum
        (lambda (credential amount)
          (lazy-and (credential-valid? credential)
                    (nonnegative-integer-data? amount)))))))

  (define (signatories-valid? datum)
    (list-data-valid?
     datum
     (lambda (items) (all-list-elements? items data-bytes?))))

  (define (signatories-valid?/bounded datum maximum)
    (list-data-valid?
     datum
     (lambda (items)
       (all-list-elements-at-most? items maximum data-bytes?))))

  (define (integer-list-valid? datum nonempty?)
    (list-data-valid?
     datum
     (lambda (items)
       (lazy-and
        (if nonempty? (lazy-if (null-list? items) false-term true-term)
            true-term)
        (all-list-elements? items nonnegative-integer-data?)))))

  (define (mint-proof-valid? datum)
    (lazy-or
     (constructor-valid? datum 0 '())
     (constructor-valid? datum 1 (list nonnegative-integer-data?))))

  (define (mint-proof-list-valid? datum)
    (list-data-valid?
     datum
     (lambda (items) (all-list-elements? items mint-proof-valid?))))

  (define (mint-proof-list-valid?/bounded datum maximum)
    (list-data-valid?
     datum
     (lambda (items)
       (all-list-elements-at-most? items maximum mint-proof-valid?))))

  (define (transfer-redeemer-valid? datum)
    (constructor-valid?
      datum 0
     (list
      (lambda (proofs) (integer-list-valid? proofs #f))
      (lambda (indices) (integer-list-valid? indices #f))
      (lambda (indices) (integer-list-valid? indices #f))
      mint-proof-list-valid?
      nonnegative-integer-data?)))

  (define (integer-list-valid?/bounded datum maximum)
    (list-data-valid?
     datum
     (lambda (items)
       (all-list-elements-at-most?
        items maximum nonnegative-integer-data?))))

  (define (transfer-redeemer-valid?/bounded datum maximum)
    (constructor-valid?
     datum 0
     (list
      (lambda (proofs) (integer-list-valid?/bounded proofs maximum))
      (lambda (indices) (integer-list-valid?/bounded indices maximum))
      (lambda (indices) (integer-list-valid?/bounded indices maximum))
      (lambda (proofs) (mint-proof-list-valid?/bounded proofs maximum))
      nonnegative-integer-data?)))

  (define (rewarding-script-info-valid? datum)
    (constructor-valid? datum 2 (list credential-valid?)))

  (define (outer-list-valid? datum) (data-list? datum))
  (define (outer-map-valid? datum) (data-map? datum))
  (define (outer-constructor-valid? datum) (data-constr? datum))

  ;; PlutusLedgerApi.V3.Interval POSIXTime uses the ordinary derived-Data
  ;; encoding:
  ;;   Interval      = Constr 0 [LowerBound, UpperBound]
  ;;   Lower/Upper   = Constr 0 [Extended POSIXTime, Bool]
  ;;   Extended time = NegInf | Finite Integer | PosInf
  ;; Keeping this exact matters even though WSC itself does not inspect the
  ;; validity range: a ledger-supplied ScriptContext must still decode it.
  (define (data-bool-valid? datum)
    (lazy-or
     (constructor-valid? datum 0 '())
     (constructor-valid? datum 1 '())))

  (define (extended-time-valid? datum)
    (or-all
     (list
      (constructor-valid? datum 0 '())
      (constructor-valid? datum 1 (list data-int?))
      (constructor-valid? datum 2 '()))))

  (define (interval-bound-valid? datum)
    (constructor-valid?
     datum 0 (list extended-time-valid? data-bool-valid?)))

  (define (validity-range-valid? datum)
    (constructor-valid?
     datum 0 (list interval-bound-valid? interval-bound-valid?)))

  (define (maybe-integer-valid? datum)
    (lazy-or
     (constructor-valid? datum 0 (list data-int?))
     (constructor-valid? datum 1 '())))

  (define (tx-info-valid-with-collections? datum input-list-validator
                                           output-list-validator
                                           mint-validator)
    (constructor-valid?
     datum 0
     (list
      input-list-validator                 ; inputs
      input-list-validator                 ; reference inputs
      output-list-validator                ; outputs
      data-int?                            ; fee
      mint-validator
      outer-list-valid?                    ; certificates (unused by WSC)
      withdrawals-valid?
      validity-range-valid?                ; POSIX validity range
      signatories-valid?
      outer-map-valid?                     ; redeemers
      outer-map-valid?                     ; datums
      data-bytes?                          ; transaction id
      outer-map-valid?                     ; votes
      outer-list-valid?                    ; proposal procedures
      maybe-integer-valid?                 ; current treasury
      maybe-integer-valid?)))              ; treasury donation

  (define (tx-info-valid? datum)
    (tx-info-valid-with-collections?
     datum tx-input-list-valid? tx-output-list-valid?
     (lambda (mint)
       (lazy-and
        (canonical-value-valid? mint #f)
        (mint-excludes-ada? mint)))))

  (define (tx-info-valid?/bounded
           datum input-maximum reference-input-maximum output-maximum
           auxiliary-maximum policy-maximum token-maximum)
    (constructor-valid?
     datum 0
     (list
      (lambda (inputs)
        (tx-input-list-valid?/bounded
         inputs input-maximum policy-maximum token-maximum))
      (lambda (reference-inputs)
        (tx-input-list-valid?/bounded
         reference-inputs reference-input-maximum
         policy-maximum token-maximum))
      (lambda (outputs)
        (tx-output-list-valid?/bounded
         outputs output-maximum policy-maximum token-maximum))
      data-int?                            ; fee
      (lambda (mint)
        (lazy-and
         (value-cardinality-bounded?
          mint policy-maximum token-maximum)
         (lazy-and
          (canonical-value-valid? mint #f)
          (mint-excludes-ada? mint))))
      (lambda (certificates)
        (data-list-length-at-most? certificates auxiliary-maximum))
      (lambda (withdrawals)
        (withdrawals-valid?/bounded withdrawals auxiliary-maximum))
      validity-range-valid?
      (lambda (signatories)
        (signatories-valid?/bounded signatories auxiliary-maximum))
      (lambda (redeemers)
        (data-map-length-at-most? redeemers auxiliary-maximum))
      (lambda (datums)
        (data-map-length-at-most? datums auxiliary-maximum))
      data-bytes?                          ; transaction id
      (lambda (votes)
        (data-map-length-at-most? votes auxiliary-maximum))
      (lambda (proposals)
        (data-list-length-at-most? proposals auxiliary-maximum))
      maybe-integer-valid?
      maybe-integer-valid?)))

  (define (ledger-tx-info-valid? datum)
    (tx-info-valid-with-collections?
     datum ledger-tx-input-list-valid? ledger-tx-output-list-valid?
     (lambda (mint)
       (lazy-and (data-map? mint) (mint-excludes-ada? mint)))))

  ;; A shallow over-approximation of a V3 TxInfo.  Recursive element decoding
  ;; is deliberately left to the production validator and the explicit
  ;; property, both of which consume every input/output/proof relevant to a
  ;; successful counterexample.  This avoids performing a second full UTxO
  ;; traversal solely to restate a premise already guaranteed by the Cardano
  ;; ledger.  Every real Ledger TxInfo satisfies this envelope.
  (define (ledger-tx-info-envelope-valid? datum)
    (constructor-valid?
     datum 0
     (list
      data-list?                         ; inputs
      data-list?                         ; reference inputs
      data-list?                         ; outputs
      data-int?                          ; fee
      data-map?                          ; mint
      data-list?                         ; certificates
      data-map?                          ; withdrawals
      data-constr?                       ; validity range
      data-list?                         ; signatories
      data-map?                          ; redeemers
      data-map?                          ; datums
      data-bytes?                        ; transaction id
      data-map?                          ; votes
      data-list?                         ; proposal procedures
      maybe-integer-valid?               ; current treasury
      maybe-integer-valid?)))            ; treasury donation

  (define (transfer-redeemer-envelope-valid? datum)
    (constructor-valid?
     datum 0
     (list data-list? data-list? data-list? data-list? data-int?)))

  ;; This is the Ledger API envelope relevant to the production global
  ;; TransferAct validator.  It is intentionally an over-approximation, not a
  ;; reimplementation of Cardano phase-1 validation (which is not recoverable
  ;; from ScriptContext alone).  UNSAT over this larger domain is sufficient
  ;; for the requested Ledger-valid subset; SAT requires Ledger replay.
  (define (ledger-v3-transfer-script-context-valid? context)
    (constructor-valid?
     context 0
     (list ledger-tx-info-envelope-valid?
           transfer-redeemer-envelope-valid?
           rewarding-script-info-valid?)))

  ;; A ledger-produced context includes the redeemer for the script currently
  ;; executing in TxInfo.redeemers. For a rewarding V3 ScriptInfo, the
  ;; ScriptPurpose key has the same constructor/tag payload, so exact Data
  ;; equality is sufficient. This is a Ledger-origin invariant, not a WSC
  ;; transaction-size restriction.
  (define (current-redeemer-present? context)
    (let* ((context-fields (pair-second (unconstr context)))
           (tx-info (uplc-list-at context-fields 0))
           (redeemer (uplc-list-at context-fields 1))
           (script-info (uplc-list-at context-fields 2))
           (tx-info-fields (pair-second (unconstr tx-info)))
           (redeemer-entries
            (unmap (uplc-list-at tx-info-fields 9))))
      (map-contains-data-entry?
       redeemer-entries script-info redeemer)))

  (define (current-redeemer-present?/bounded context maximum)
    (let* ((context-fields (pair-second (unconstr context)))
           (tx-info (uplc-list-at context-fields 0))
           (redeemer (uplc-list-at context-fields 1))
           (script-info (uplc-list-at context-fields 2))
           (tx-info-fields (pair-second (unconstr tx-info)))
           (redeemer-entries
            (unmap (uplc-list-at tx-info-fields 9))))
      (map-contains-data-entry-at-most?
       redeemer-entries maximum script-info redeemer)))

  ;; The experiment's reachable WSC pre-state domain keeps arbitrary inline
  ;; datums only in the one deliberately unrelated form `I 42`; protocol
  ;; datums must use one of WSC's two runtime layouts.  Ledger structure and
  ;; Value validity are checked separately above, so this pass only projects
  ;; TxOut datum fields and does not repeat the expensive Value checks.
  (define (reachable-wsc-pre-state? context)
    (let* ((context-fields (pair-second (unconstr context)))
           (tx-info (uplc-list-head context-fields))
           (tx-info-fields (pair-second (unconstr tx-info)))
           (inputs (unlist (uplc-list-head tx-info-fields)))
           (reference-inputs
            (unlist (uplc-list-head (uplc-list-tail tx-info-fields))))
           (outputs
            (unlist
             (uplc-list-head
              (uplc-list-tail (uplc-list-tail tx-info-fields))))))
      (define (tx-out-datum-valid? tx-out)
        (let* ((tx-out-fields (pair-second (unconstr tx-out)))
               (datum-field
                (uplc-list-head
                 (uplc-list-tail (uplc-list-tail tx-out-fields)))))
          (wsc-output-datum-valid? datum-field)))
      (define (tx-in-datum-valid? tx-in)
        (let* ((tx-in-fields (pair-second (unconstr tx-in)))
               (resolved
                (uplc-list-head (uplc-list-tail tx-in-fields))))
          (tx-out-datum-valid? resolved)))
      (and-all
       (list
        (all-list-elements? inputs tx-in-datum-valid?)
        (all-list-elements? reference-inputs tx-in-datum-valid?)
        (all-list-elements? outputs tx-out-datum-valid?)))))

  (define (wsc-transfer-script-context-valid? context)
    (lazy-and
     (constructor-valid?
      context 0
      (list tx-info-valid?
            transfer-redeemer-valid?
            rewarding-script-info-valid?))
     (current-redeemer-present? context)))

  (define (wsc-transfer-script-context-valid?/bounded
           context input-maximum reference-input-maximum output-maximum
           auxiliary-maximum policy-maximum token-maximum)
    (lazy-and
     (constructor-valid?
      context 0
      (list
       (lambda (tx-info)
         (tx-info-valid?/bounded
          tx-info input-maximum reference-input-maximum output-maximum
          auxiliary-maximum policy-maximum token-maximum))
       (lambda (redeemer)
         (transfer-redeemer-valid?/bounded redeemer auxiliary-maximum))
       rewarding-script-info-valid?))
     (current-redeemer-present?/bounded context auxiliary-maximum)))
)
