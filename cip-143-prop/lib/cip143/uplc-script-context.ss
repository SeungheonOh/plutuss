;;; UPLC-side structural domain for the fixture-free WSC query.
;;;
;;; This module deliberately builds an ordinary UPLC Boolean term.  It does
;;; not add SMT assertions or construct a ScriptContext outside the program.
;;; Malformed data is rejected before the production validator and property
;;; predicate are evaluated.
(library (cip143 uplc-script-context)
  (export wsc-transfer-script-context-valid?)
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

  (define (and-all predicates)
    (fold-right lazy-and true-term predicates))

  (define (or-all predicates)
    (fold-right lazy-or false-term predicates))

  (define (int-equal? left right)
    (builtin-call "equalsInteger" (list left right)))

  (define (int-less-equal? left right)
    (builtin-call "lessThanEqualsInteger" (list left right)))

  (define (data-equal? left right)
    (builtin-call "equalsData" (list left right)))

  (define (null-list? items)
    (builtin-call "nullList" (list items)))

  (define (uplc-list-head items)
    (builtin-call "headList" (list items)))

  (define (uplc-list-tail items)
    (builtin-call "tailList" (list items)))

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

  (define (output-datum-valid? datum)
    (or-all
     (list
      (constructor-valid? datum 0 '())
      (constructor-valid? datum 1 (list data-bytes?))
      (constructor-valid? datum 2 (list wsc-utxo-datum-valid?)))))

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

  (define (tx-out-valid? datum)
    (constructor-valid?
     datum 0
     (list address-valid?
           (lambda (value) (canonical-value-valid? value #t))
           output-datum-valid?
           maybe-script-hash-valid?)))

  (define (tx-in-info-valid? datum)
    (constructor-valid?
     datum 0 (list tx-out-ref-valid? tx-out-valid?)))

  (define (tx-input-list-valid? datum)
    (list-data-valid?
     datum
     (lambda (items) (all-list-elements? items tx-in-info-valid?))))

  (define (tx-output-list-valid? datum)
    (list-data-valid?
     datum
     (lambda (items) (all-list-elements? items tx-out-valid?))))

  (define (withdrawals-valid? datum)
    (map-data-valid?
     datum
     (lambda (entries)
       (all-map-entries?
        entries
        (lambda (credential amount)
          (lazy-and (credential-valid? credential)
                    (nonnegative-integer-data? amount)))))))

  (define (signatories-valid? datum)
    (list-data-valid?
     datum
     (lambda (items) (all-list-elements? items data-bytes?))))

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

  (define (transfer-redeemer-valid? datum)
    (constructor-valid?
      datum 0
     (list
      (lambda (proofs) (integer-list-valid? proofs #f))
      (lambda (indices) (integer-list-valid? indices #f))
      (lambda (indices) (integer-list-valid? indices #f))
      mint-proof-list-valid?
      nonnegative-integer-data?)))

  (define (rewarding-script-info-valid? datum)
    (constructor-valid? datum 2 (list credential-valid?)))

  (define (outer-list-valid? datum) (data-list? datum))
  (define (outer-map-valid? datum) (data-map? datum))
  (define (outer-constructor-valid? datum) (data-constr? datum))

  (define (maybe-integer-valid? datum)
    (lazy-or
     (constructor-valid? datum 0 (list data-int?))
     (constructor-valid? datum 1 '())))

  (define (tx-info-valid? datum)
    (constructor-valid?
     datum 0
     (list
      tx-input-list-valid?                 ; inputs
      tx-input-list-valid?                 ; reference inputs
      tx-output-list-valid?                ; outputs
      data-int?                            ; fee
      (lambda (mint) (canonical-value-valid? mint #f))
      outer-list-valid?                    ; certificates (unused by WSC)
      withdrawals-valid?
      outer-constructor-valid?             ; validity range (unused by WSC)
      signatories-valid?
      outer-map-valid?                     ; redeemers
      outer-map-valid?                     ; datums
      data-bytes?                          ; transaction id
      outer-map-valid?                     ; votes
      outer-list-valid?                    ; proposal procedures
      maybe-integer-valid?                 ; current treasury
      maybe-integer-valid?)))              ; treasury donation

  (define (wsc-transfer-script-context-valid? context)
    (constructor-valid?
     context 0
     (list tx-info-valid?
           transfer-redeemer-valid?
           rewarding-script-info-valid?)))
)
