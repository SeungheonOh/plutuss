;;; Whole-program closure conversion for compact symbolic UPLC evaluation.
;;;
;;; This backend assigns code IDs to every lambda and delay, represents the
;;; resulting closures with compiler-reserved negative VConstr tags, and emits
;;; every code body exactly once in dependency-ordered recursive SMT groups.
;;; UPLC constructors are required to have nonnegative tags, while the existing
;;; compiler-private CIP-153 Value representation uses only tag -2, so the
;;; ranges below are disjoint from every source-level value.
;;;
;;; Whole-program call-target analysis assigns every dynamic application a
;;; finite target set.  Equal target sets share one generated dispatcher, so a
;;; large dispatch tree is emitted once rather than copied into every call
;;; site.  Proven pfix applications are additionally specialized into direct
;;; recursive closure states: this avoids context-insensitive coupling through
;;; a shared hoisted fixpoint combinator without making recognition a semantic
;;; requirement.  The generated call graph is then partitioned into recursive
;;; SCCs.
(library (plutuss smt compiler closure)
  (export symbolic-evaluate/closure-converted)
  (import (chezscheme)
          (plutuss builtins)
          (plutuss smt syntax)
          (plutuss smt compiler value)
          (plutuss smt compiler evaluation)
          (plutuss smt compiler recursion))

  (define closure-tag-base -100000000)
  (define delay-tag-base -200000000)
  (define builtin-tag-base -300000000)
  (define recursive-tag-base -400000000)

  (define-record-type
    (code-entry make-code-entry code-entry?)
    (fields
     (immutable kind code-entry-kind)
     (immutable node code-entry-node)
     (immutable function-id code-entry-function-id)
     (immutable captures code-entry-captures)
     (immutable tag code-entry-tag)))

  (define-record-type
    (builtin-entry make-builtin-entry builtin-entry?)
    (fields
     (immutable descriptor builtin-entry-descriptor)
     (immutable function-id builtin-entry-function-id)
     (immutable states builtin-entry-states)))

  (define-record-type
    (dispatch-entry make-dispatch-entry dispatch-entry?)
    (fields
     (immutable kind dispatch-entry-kind)
     (immutable function-id dispatch-entry-function-id)
     (immutable targets dispatch-entry-targets)))

  ;; A discovered fixed point is a curried runtime closure.  Each applied
  ;; argument advances to a distinct state tag; the final state calls one
  ;; direct SMT definition.  Redex-style pfix/pfixInline additionally use a
  ;; seed state for the source-level `r r` operation.
  (define-record-type
    (recursive-entry make-recursive-entry recursive-entry?)
    (fields
     (immutable binding recursive-entry-binding)
     (immutable function-id recursive-entry-function-id)
     (mutable states recursive-entry-states set-recursive-entry-states!)
     (mutable seed recursive-entry-seed set-recursive-entry-seed!)))

  (define-record-type
    (recursive-state make-recursive-state recursive-state?)
    (fields
     (immutable entry recursive-state-entry)
     ;; STEP is the number of arguments already stored in the closure.
     ;; The symbol `seed` is reserved for pfix's self-application value.
     (immutable step recursive-state-step)
     (immutable tag recursive-state-tag)))

  ;; Abstract container values used only by the finite call-target analysis.
  ;; Mutable summary cells keep token identity stable across fixed-point
  ;; passes while their contained closure sets monotonically grow.
  (define-record-type
    (abstract-constructor make-abstract-constructor abstract-constructor?)
    (fields
     (immutable tag abstract-constructor-tag)
     (immutable fields abstract-constructor-fields)))

  (define-record-type
    (abstract-sequence make-abstract-sequence abstract-sequence?)
    (fields
     (immutable kind abstract-sequence-kind)
     (immutable elements abstract-sequence-elements)))

  (define-record-type
    (abstract-pair make-abstract-pair abstract-pair?)
    (fields
     (immutable first abstract-pair-first)
     (immutable second abstract-pair-second)))

  ;; A state is #(state step tag).  STEP is an index into the descriptor's
  ;; force/value expectation sequence; fields hold value arguments newest
  ;; first, exactly like the existing symbolic builtin evaluator.
  (define (make-builtin-state step tag)
    (immutable-vector 'state step tag))
  (define (builtin-state-step state) (vector-ref state 1))
  (define (builtin-state-tag state) (vector-ref state 2))

  (define (recursive-entry-arity entry)
    (let ((binding (recursive-entry-binding entry)))
      (+ (native-recursion-binding-capture-count binding)
         (native-recursion-binding-arity binding))))

  (define (recursive-entry-state-at entry step)
    (and (integer? step)
         (>= step 0)
         (< step (length (recursive-entry-states entry)))
         (list-ref (recursive-entry-states entry) step)))

  (define-record-type
    (closure-context make-closure-context closure-context?)
    (fields
     (immutable prefix closure-context-prefix)
     (immutable lambdas closure-context-lambdas)
     (immutable delays closure-context-delays)
     (immutable builtins closure-context-builtins)
     (immutable recursive-entries closure-context-recursive-entries)
     (immutable recursive-table closure-context-recursive-table)
     (immutable lambda-table closure-context-lambda-table)
     (immutable delay-table closure-context-delay-table)
     (mutable call-targets closure-context-call-targets
              set-closure-context-call-targets!)
     (mutable force-targets closure-context-force-targets
              set-closure-context-force-targets!)
     (mutable value-targets closure-context-value-targets
              set-closure-context-value-targets!)
     (immutable dispatch-table closure-context-dispatch-table)
     (mutable dispatchers closure-context-dispatchers
              set-closure-context-dispatchers!)
     (mutable next-dispatch-id closure-context-next-dispatch-id
              set-closure-context-next-dispatch-id!)
     (mutable local-counter closure-context-local-counter
              set-closure-context-local-counter!)))

  (define (exact-nonnegative-integer? value)
    (and (integer? value) (exact? value) (>= value 0)))

  (define (node? term tag length)
    (and (vector? term) (= (vector-length term) length)
         (eq? (vector-ref term 0) tag)))

  (define (self-application-lambda-entry? entry)
    (and
     (code-entry? entry)
     (eq? (code-entry-kind entry) 'lambda)
     (let ((body (vector-ref (code-entry-node entry) 2)))
       (and
        (node? body 'app 3)
        (node? (vector-ref body 1) 'var 2)
        (node? (vector-ref body 2) 'var 2)
        (= (vector-ref (vector-ref body 1) 1) 1)
        (= (vector-ref (vector-ref body 2) 1) 1)))))

  (define (function-name context id)
    (string-append "$rec$" (closure-context-prefix context) "$"
                   (number->string id) "$run"))

  (define (dispatch-name context id)
    (string-append "$rec$" (closure-context-prefix context) "$"
                   (number->string id) "$dispatch"))

  (define (vlist-function-name context id)
    (string-append "$rec$" (closure-context-prefix context) "$"
                   (number->string id) "$vlist"))

  (define (scc-function-name context id)
    (string-append "$rec$" (closure-context-prefix context) "$"
                   (number->string id) "$scc"))

  ;; These binders intentionally use the existing checked compiler namespace.
  (define (binder-name context id index)
    (string-append "$u$9_" (closure-context-prefix context) "_"
                   (number->string id) "_8_" (number->string index)))

  (define (fresh-local-name context owner)
    (let ((index (closure-context-local-counter context)))
      (set-closure-context-local-counter! context (+ index 1))
      (string-append "$u$9_" (closure-context-prefix context) "_"
                     (number->string owner) "_9_"
                     (number->string index))))

  (define native-error (smt-app "NativeError" '()))
  (define native-timeout (smt-app "NativeTimeout" '()))
  (define (native-ok value) (smt-app "NativeOk" (list value)))

  (define (native-result-constructor expression)
    (and (smt-expr? expression)
         (eq? (smt-expr-tag expression) 'app)
         (let ((name (vector-ref expression 1)))
           (and (member name '("NativeOk" "NativeError" "NativeTimeout"))
                name))))

  ;; Inside an emitted code body, fuel depth is compiler metadata.  One
  ;; conservative guard is attached to the function entry after its maximum
  ;; CEK depth is known.  Recursive/dynamic calls receive the exact remaining
  ;; integer expression at their call site.  This is the same compact fuel
  ;; discipline used by the established native-recursion backend.
  (define-record-type
    (closure-fuel make-closure-fuel closure-fuel?)
    (fields
     (immutable base closure-fuel-base)
     (immutable depth closure-fuel-depth)))
  (define current-depth-observer (make-parameter (lambda (depth) (void))))

  (define (fuel-expression fuel)
    (cond
     ((integer? fuel) (smt-int fuel))
     ((closure-fuel? fuel)
      (if (= (closure-fuel-depth fuel) 0)
          (closure-fuel-base fuel)
          (smt-sub (closure-fuel-base fuel)
                   (smt-int (closure-fuel-depth fuel)))))
     (else fuel)))

  ;; Bind a NativeRecResult once and propagate errors/timeouts without
  ;; duplicating the producing expression.
  (define (bind-native context owner expression continuation)
    (let ((constructor (native-result-constructor expression)))
      (cond
       ((and constructor (string=? constructor "NativeOk"))
        (continuation (car (vector-ref expression 2))))
       ((and constructor (string=? constructor "NativeError")) native-error)
       ((and constructor (string=? constructor "NativeTimeout")) native-timeout)
       (else
        (let* ((name (fresh-local-name context owner))
               (value (smt-sym name)))
          (smt-let
           name expression
           (smt-smart-ite
            (smt-is-ctor "NativeOk" value)
            (continuation (smt-app "nativeValue" (list value)))
            (smt-smart-ite
             (smt-is-ctor "NativeError" value)
             native-error native-timeout))))))))

  (define (fuel-step fuel continuation)
    (cond
     ((integer? fuel)
      (if (= fuel 0)
            native-timeout
            (continuation (- fuel 1))))
     ((closure-fuel? fuel)
      (let ((depth (+ (closure-fuel-depth fuel) 1)))
        ((current-depth-observer) depth)
        (continuation (make-closure-fuel
                       (closure-fuel-base fuel) depth))))
     (else
        (smt-smart-ite
         (smt-gt fuel (smt-int 0))
         (continuation (smt-sub fuel (smt-int 1)))
         native-timeout))))

  (define (val-list values)
    (fold-right
     (lambda (value rest) (smt-app "VCons" (list value rest)))
     (smt-app "VNil" '()) values))

  (define (wrapped-val-list values)
    (smt-app "VList" (list (val-list values))))

  (define (list-field fields index)
    (let loop ((remaining fields) (left index))
      (if (= left 0)
          (smt-app "vhead" (list remaining))
          (loop (smt-app "vtail" (list remaining)) (- left 1)))))

  (define (code-value tag captures)
    (smt-app "VConstr" (list (smt-int tag) (val-list captures))))

  (define (code-test value tag)
    (smt-smart-and
     (smt-is-ctor "VConstr" value)
     (smt-eq (smt-app "vConstrTag" (list value)) (smt-int tag))))

  (define (state-fields value)
    (smt-app "vConstrFields" (list value)))

  (define (environment-ref environment index)
    (let ((entry (assv index environment)))
      (and entry (cdr entry))))

  (define (capture-values entry environment)
    (map
     (lambda (index)
       (or (environment-ref environment index)
           (assertion-violation
            'symbolic-evaluate/closure-converted
            "closure conversion missed a free variable" index)))
     (code-entry-captures entry)))

  ;; Return the sorted, distinct outer de Bruijn positions used by BODY.
  ;; DEPTH is one for a lambda body and zero for a delay body.
  (define (free-outer-indices body depth)
    (let ((seen (make-eqv-hashtable)))
      (define (walk term nested)
        (case (vector-ref term 0)
          ((var)
           (let ((index (vector-ref term 1)))
             (when (> index nested)
               (hashtable-set! seen (- index nested) #t))))
          ((lam) (walk (vector-ref term 2) (+ nested 1)))
          ((delay force) (walk (vector-ref term 1) nested))
          ((app)
           (walk (vector-ref term 1) nested)
           (walk (vector-ref term 2) nested))
          ((constr)
           (for-each (lambda (field) (walk field nested))
                     (vector-ref term 2)))
          ((case)
           (walk (vector-ref term 1) nested)
           (for-each (lambda (alternative) (walk alternative nested))
                     (vector-ref term 2)))
          ((con builtin uerror rec-ref) (void))
          (else
           (assertion-violation
            'symbolic-evaluate/closure-converted
            "unknown UPLC term during capture analysis" term))))
      (walk body depth)
      (list-sort < (vector->list (hashtable-keys seen)))))

  ;; Collect every code-bearing node and every builtin used by the finite
  ;; program.  IDs are stable preorder numbers within one compilation.
  (define (discover-program prefix term recursive-bindings)
    (let ((next-id 0)
          (next-builtin-state 0)
          (lambdas '())
          (delays '())
          ;; Final UPLC generators frequently duplicate identical code trees
          ;; instead of preserving host-language sharing.  Closure captures
          ;; remain explicit runtime fields, so structurally equal normalized
          ;; code can safely share one emitted function ID.
          (lambda-table (make-hashtable equal-hash equal?))
          (delay-table (make-hashtable equal-hash equal?))
          (builtin-table (make-hashtable string-hash string=?))
          (builtin-order '())
          (next-recursive-state 0))
      (define (fresh-id)
        (let ((id next-id)) (set! next-id (+ next-id 1)) id))
      (define (register-builtin descriptor)
        (let* ((resolved
                (if (bdesc? descriptor)
                    descriptor
                    (builtin-lookup (compiler-builtin-name descriptor))))
               (name (compiler-builtin-name descriptor))
               (known (hashtable-ref builtin-table name #f)))
          (unless resolved
            (assertion-violation
             'symbolic-evaluate/closure-converted
             "unknown UPLC builtin" name))
          (unless known
            ;; Allocate the builtin function now; allocate state tags after
            ;; traversal so their order is independent of AST sharing.
            (let ((entry
                   (make-builtin-entry resolved (fresh-id) '())))
              (hashtable-set! builtin-table name entry)
              (set! builtin-order (cons entry builtin-order))))))
      (define (walk current)
        (case (vector-ref current 0)
          ((lam)
           (unless (hashtable-ref lambda-table current #f)
             (let* ((id (fresh-id))
                    (entry
                     (make-code-entry
                      'lambda current id
                      (free-outer-indices (vector-ref current 2) 1)
                      (- closure-tag-base id))))
               (hashtable-set! lambda-table current entry)
               (set! lambdas (cons entry lambdas))
               (walk (vector-ref current 2)))))
          ((delay)
           (unless (hashtable-ref delay-table current #f)
             (let* ((id (fresh-id))
                    (entry
                     (make-code-entry
                      'delay current id
                      (free-outer-indices (vector-ref current 1) 0)
                      (- delay-tag-base id))))
               (hashtable-set! delay-table current entry)
               (set! delays (cons entry delays))
               (walk (vector-ref current 1)))))
          ((force) (walk (vector-ref current 1)))
          ((app)
           (walk (vector-ref current 1))
           (walk (vector-ref current 2)))
          ((builtin) (register-builtin (vector-ref current 1)))
          ((constr) (for-each walk (vector-ref current 2)))
          ((case)
           (walk (vector-ref current 1))
           (for-each walk (vector-ref current 2)))
          ((var con uerror rec-ref) (void))
          (else
           (assertion-violation
            'symbolic-evaluate/closure-converted
            "unknown UPLC term during code discovery" current))))
      (walk term)
      ;; Binding bodies are ordinary normalized UPLC with private rec-ref
      ;; leaves.  Discover all nested lambdas/delays/builtins before assigning
      ;; the direct recursive function IDs.
      (for-each
       (lambda (binding) (walk (native-recursion-binding-body binding)))
       recursive-bindings)
      (let* ((ordered-lambdas (reverse lambdas))
             (ordered-builtins (reverse builtin-order))
             (builtins
              (map
               (lambda (entry)
                 (let* ((expected
                         (compiler-expected-arguments
                          (builtin-entry-descriptor entry)))
                        (states
                         (let loop ((step 0) (remaining expected)
                                    (result '()))
                           (if (null? remaining)
                               (reverse result)
                               (let ((tag (- builtin-tag-base
                                             next-builtin-state)))
                                 (set! next-builtin-state
                                       (+ next-builtin-state 1))
                                 (loop (+ step 1) (cdr remaining)
                                       (cons
                                        (make-builtin-state step tag)
                                        result)))))))
                   (make-builtin-entry
                    (builtin-entry-descriptor entry)
                    (builtin-entry-function-id entry)
                    states)))
               ordered-builtins))
             (recursive-table (make-eqv-hashtable))
             (recursive-entries
              (map
               (lambda (binding)
                 (let* ((entry
                         (make-recursive-entry binding (fresh-id) '() #f))
                        (arity
                         (+ (native-recursion-binding-capture-count binding)
                            (native-recursion-binding-arity binding)))
                        (states
                         (let loop ((step 0) (result '()))
                           (if (= step arity)
                               (reverse result)
                               (let ((state
                                      (make-recursive-state
                                       entry step
                                       (- recursive-tag-base
                                          next-recursive-state))))
                                 (set! next-recursive-state
                                       (+ next-recursive-state 1))
                                 (loop (+ step 1) (cons state result))))))
                        (seed
                         (and
                          (eq? (native-recursion-binding-self-style binding)
                               'redex)
                          (let ((state
                                 (make-recursive-state
                                  entry 'seed
                                  (- recursive-tag-base
                                     next-recursive-state))))
                            (set! next-recursive-state
                                  (+ next-recursive-state 1))
                            state))))
                   (set-recursive-entry-states! entry states)
                   (set-recursive-entry-seed! entry seed)
                   (hashtable-set!
                    recursive-table
                    (native-recursion-binding-id binding)
                    entry)
                   entry))
               recursive-bindings))
             (next-generated-id next-id))
        (make-closure-context
         (number->string prefix)
         ordered-lambdas (reverse delays) builtins
         recursive-entries recursive-table
         lambda-table delay-table
         #f #f #f
         (make-hashtable equal-hash equal?) '() next-generated-id 0))))

  (define (builtin-entry-by-name context name)
    (find
     (lambda (entry)
       (string=?
        (compiler-builtin-name (builtin-entry-descriptor entry)) name))
     (closure-context-builtins context)))

  (define (builtin-state-at entry step)
    (find (lambda (state) (= (builtin-state-step state) step))
          (builtin-entry-states entry)))

  ;;; ---- Conservative whole-program call-target analysis ---------------

  (define abstract-first-order 'first-order)
  (define abstract-vint 'shape-vint)
  (define abstract-vbytes 'shape-vbytes)
  (define abstract-vstring 'shape-vstring)
  (define abstract-vbool 'shape-vbool)
  (define abstract-vunit 'shape-vunit)
  (define abstract-vlist 'shape-vlist)
  (define abstract-vdata-list 'shape-vdata-list)
  (define abstract-vpair-data-list 'shape-vpair-data-list)
  (define abstract-vpair 'shape-vpair)
  (define abstract-vpair-data 'shape-vpair-data)
  (define abstract-vdata 'shape-vdata)
  (define abstract-varray 'shape-varray)
  (define abstract-vg1 'shape-vg1)
  (define abstract-vg2 'shape-vg2)
  (define abstract-vml 'shape-vml)
  (define abstract-vconstr 'shape-vconstr)
  (define abstract-vvalue 'shape-vvalue)

  (define (adjoinq value values)
    (if (memq value values) values (cons value values)))

  (define (unionq left right)
    (fold-left (lambda (result value) (adjoinq value result))
               left right))

  (define (same-setq? left right)
    (and (= (length left) (length right))
         (for-all (lambda (value) (memq value right)) left)))

  (define (constant-shape tag)
    (case tag
      ((integer) abstract-vint)
      ((bytes bytestring) abstract-vbytes)
      ((string) abstract-vstring)
      ((bool) abstract-vbool)
      ((unit) abstract-vunit)
      ((constant-list const-list) abstract-vlist)
      ((data-list) abstract-vdata-list)
      ((pair-data-list) abstract-vpair-data-list)
      ((pair) abstract-vpair)
      ((pair-data) abstract-vpair-data)
      ((data) abstract-vdata)
      ((array) abstract-varray)
      ((g1) abstract-vg1)
      ((g2) abstract-vg2)
      ((ml) abstract-vml)
      ((value) abstract-vvalue)
      (else abstract-first-order)))

  (define (term-constant-shapes constant)
    (list
     (if (exact-const? constant)
         (constant-shape (exact-const-tag constant))
         (if (and (pair? constant) (symbol? (car constant)))
             (constant-shape (car constant))
             abstract-first-order))))

  (define (symbolic-input-shapes value)
    (case (sym-value-tag value)
      ((constant)
       (list (constant-shape
              (sym-constant-tag (vector-ref value 1)))))
      ((pair) (list abstract-vpair))
      ((constructor) (list abstract-vconstr))
      ((dynamic runtime) (list abstract-first-order))
      (else (all-runtime-targets-placeholder))))

  ;; Higher-order declarations are rejected by the checked input boundary;
  ;; this placeholder keeps the helper total without granting them a target.
  (define (all-runtime-targets-placeholder)
    (list abstract-first-order))

  (define (root-owner context)
    ;; Owners are analysis namespaces.  Keep the root disjoint from all
    ;; dynamically allocated body/dispatcher IDs while retaining the checked
    ;; `$u$...` positive-name grammar.
    1000000000)

  (define (site-target-table site-targets owner)
    (or (hashtable-ref site-targets owner #f)
        (let ((table (make-hashtable equal-hash equal?)))
          (hashtable-set! site-targets owner table)
          table)))

  (define (analyzed-call-targets context owner function-term)
    (let* ((sites (closure-context-call-targets context))
           (owner-sites (and sites (hashtable-ref sites owner #f))))
      (and owner-sites
           (hashtable-ref owner-sites function-term #f))))

  ;; Case alternatives are curried functions.  Keep the target set before
  ;; each statically known field application separate: merging every stage is
  ;; sound but creates large artificial cycles between unrelated lambdas.
  ;; The `dynamic` stage is reserved for genuinely unknown constructor field
  ;; lists, whose recursive apply-list dispatcher still needs the union.
  (define (case-target-key alternative stage)
    (immutable-vector 'case-target alternative stage))

  (define (analyzed-case-targets context owner alternative stage)
    (analyzed-call-targets
     context owner (case-target-key alternative stage)))

  (define (analyzed-force-targets context owner value-term)
    (let* ((sites (closure-context-force-targets context))
           (owner-sites (and sites (hashtable-ref sites owner #f))))
      (and owner-sites
           (hashtable-ref owner-sites value-term #f))))

  (define (analyzed-value-targets context owner term)
    (let* ((values (closure-context-value-targets context))
           (owner-values (and values (hashtable-ref values owner #f))))
      (and owner-values
           (hashtable-ref owner-values term #f))))

  (define (analyze-program-call-targets context term source-environment)
    (let ((parameters (make-eq-hashtable))
          (captures (make-eq-hashtable))
          (results (make-eq-hashtable))
          (recursive-arguments (make-eq-hashtable))
          (builtin-arguments (make-eq-hashtable))
          (state-entries (make-eq-hashtable))
          (site-targets (make-eqv-hashtable))
          (force-site-targets (make-eqv-hashtable))
          (value-targets (make-eqv-hashtable))
          (constructor-tokens (make-eqv-hashtable))
          (sequence-tokens (make-eq-hashtable))
          (pair-tokens (make-eq-hashtable))
          (changed? #f))
      (define (grow-table! table key values)
        (let* ((old (hashtable-ref table key '()))
               (new (unionq old values)))
          (unless (same-setq? old new)
            (hashtable-set! table key new)
            (set! changed? #t))))
      (define (grow-vector! vector index values)
        (let* ((old (vector-ref vector index))
               (new (unionq old values)))
          (unless (same-setq? old new)
            (vector-set! vector index new)
            (set! changed? #t))))
      (define (record-site! owner function-term targets)
        (grow-table!
         (site-target-table site-targets owner) function-term targets))
      (define (record-force-site! owner value-term targets)
        (grow-table!
         (site-target-table force-site-targets owner) value-term targets))
      (define (record-value! owner term values)
        (grow-table!
         (site-target-table value-targets owner) term values))
      (define (environment-values environment index)
        (let ((entry (assv index environment)))
          (if entry (cdr entry) '())))
      (define (value-count-before expected step)
        (length
         (filter (lambda (kind) (eq? kind 'value))
                 (list-head expected step))))
      (define (sequence-token entry kind)
        (or (hashtable-ref sequence-tokens entry #f)
            (let ((token
                   (make-abstract-sequence kind (make-vector 1 '()))))
              (hashtable-set! sequence-tokens entry token)
              token)))
      (define (sequence-elements values)
        (fold-left
         (lambda (result value)
           (cond
            ((abstract-sequence? value)
             (unionq
              result
              (vector-ref (abstract-sequence-elements value) 0)))
            ((eq? value abstract-first-order)
             (adjoinq abstract-first-order result))
            (else result)))
         '() values))
      (define (builtin-result-shapes name)
        (cond
         ((member
           name
           '("addInteger" "subtractInteger" "multiplyInteger"
             "divideInteger" "quotientInteger" "remainderInteger"
             "modInteger" "lengthOfByteString" "indexByteString"
             "byteStringToInteger" "countSetBits" "findFirstSetBit"
             "expModInteger" "lengthOfArray" "lookupCoin" "unIData"))
          (list abstract-vint))
         ((member
           name
           '("equalsInteger" "lessThanInteger" "lessThanEqualsInteger"
             "equalsByteString" "lessThanByteString"
             "lessThanEqualsByteString" "equalsString" "nullList"
             "equalsData" "verifyEd25519Signature"
             "verifyEcdsaSecp256k1Signature"
             "verifySchnorrSecp256k1Signature" "readBit"
             "bls12_381_G1_equal" "bls12_381_G2_equal"
             "bls12_381_finalVerify" "valueContains"))
          (list abstract-vbool))
         ((member
           name
           '("appendByteString" "consByteString" "sliceByteString"
             "encodeUtf8" "sha2_256" "sha3_256" "blake2b_256"
             "keccak_256" "blake2b_224" "serialiseData"
             "integerToByteString" "andByteString" "orByteString"
             "xorByteString" "complementByteString" "replicateByte"
             "shiftByteString" "rotateByteString"
             "unBData"
             "bls12_381_G1_compress" "bls12_381_G2_compress"))
          (list abstract-vbytes))
         ((member name '("appendString" "decodeUtf8"))
          (list abstract-vstring))
         ((member
           name
           '("constrData" "mapData" "listData" "iData" "bData"
             "valueData"))
          (list abstract-vdata))
         ((member name '("unListData" "mkNilData"))
          (list abstract-vdata-list))
         ((member name '("unMapData" "mkNilPairData"))
          (list abstract-vpair-data-list))
         ((string=? name "mkPairData") (list abstract-vpair-data))
         ((member
           name
           '("bls12_381_G1_add" "bls12_381_G1_neg"
             "bls12_381_G1_scalarMul" "bls12_381_G1_uncompress"
             "bls12_381_G1_hashToGroup"))
          (list abstract-vg1))
         ((member
           name
           '("bls12_381_G2_add" "bls12_381_G2_neg"
             "bls12_381_G2_scalarMul" "bls12_381_G2_uncompress"
             "bls12_381_G2_hashToGroup"))
          (list abstract-vg2))
         ((string=? name "bls12_381_millerLoop") (list abstract-vml))
         ((string=? name "bls12_381_mulMlResult") (list abstract-vml))
         ((member name '("insertCoin" "unionValue" "unValueData"))
          (list abstract-vvalue))
         (else (list abstract-first-order))))
      (define (control-result-values entry argument-vector)
        (let ((name
               (compiler-builtin-name
                (builtin-entry-descriptor entry))))
          (define (arguments-at indices)
            (fold-left
             (lambda (result index)
               (if (< index (vector-length argument-vector))
                   (unionq result (vector-ref argument-vector index))
                   result))
             '() indices))
          (define (argument-at index)
            (if (< index (vector-length argument-vector))
                (vector-ref argument-vector index)
                '()))
          (cond
           ((string=? name "ifThenElse") (arguments-at '(1 2)))
           ((member name '("chooseUnit" "trace")) (arguments-at '(1)))
           ((string=? name "chooseList") (arguments-at '(1 2)))
           ((string=? name "chooseData") (arguments-at '(1 2 3 4 5)))
           ((string=? name "mkCons")
            (let ((token (sequence-token entry 'list)))
              (grow-vector!
               (abstract-sequence-elements token) 0
               (unionq
                (argument-at 0)
                (sequence-elements (argument-at 1))))
              (list token)))
           ((string=? name "headList")
            (sequence-elements (argument-at 0)))
           ((string=? name "indexArray")
            (sequence-elements (argument-at 0)))
           ((string=? name "tailList")
            (argument-at 0))
           ((string=? name "dropList")
            (argument-at 1))
           ((string=? name "listToArray")
            (let ((token (sequence-token entry 'array)))
              (grow-vector!
               (abstract-sequence-elements token) 0
               (sequence-elements (argument-at 0)))
              (list token)))
           ((string=? name "fstPair")
            (fold-left
             (lambda (result pair)
               (cond
                ((abstract-pair? pair)
                 (unionq result (abstract-pair-first pair)))
                ((eq? pair abstract-vpair)
                 (adjoinq abstract-first-order result))
                (else result)))
             '() (argument-at 0)))
           ((string=? name "sndPair")
            (fold-left
             (lambda (result pair)
               (cond
                ((abstract-pair? pair)
                 (unionq result (abstract-pair-second pair)))
                ((eq? pair abstract-vpair)
                 (adjoinq abstract-first-order result))
                (else result)))
             '() (argument-at 0)))
           ((string=? name "unConstrData")
            (let ((known (hashtable-ref pair-tokens entry #f)))
              (if known
                  (list known)
                  (let ((pair
                         (make-abstract-pair
                          (list abstract-vint)
                          (list abstract-vdata-list))))
                    (hashtable-set! pair-tokens entry pair)
                    (list pair)))))
           (else (builtin-result-shapes name)))))

      (define (abstract-apply functions arguments . options)
        (let ((correlated-self? (and (pair? options) (car options))))
        (fold-left
         (lambda (output target)
           (cond
            ((and (code-entry? target)
                  (eq? (code-entry-kind target) 'lambda))
             (grow-table!
              parameters target
              (if (and correlated-self? (memq target arguments))
                  (list target)
                  arguments))
             ;; When the source is exactly `x x`, both evaluated values are
             ;; the same closure, not two independent choices from x's
             ;; abstract target set.  Preserve that equality and avoid the
             ;; spurious cross-product g_i(g_j) for i != j.
             (unionq output (hashtable-ref results target '())))
            ((recursive-state? target)
             (let* ((entry (recursive-state-entry target))
                    (step (recursive-state-step target))
                    (binding (recursive-entry-binding entry))
                    (argument-vector
                     (hashtable-ref recursive-arguments entry #f)))
               (cond
                ((eq? step 'seed)
                 ;; Discovery accepts redex-style self only as the exact r r
                 ;; operation.  Preserve that contract in the abstract flow.
                 (if (memq target arguments)
                     (adjoinq
                      (recursive-entry-state-at
                       entry
                       (native-recursion-binding-capture-count binding))
                      output)
                     output))
                ((and argument-vector
                      (< step (vector-length argument-vector)))
                 (grow-vector! argument-vector step arguments)
                 (if (= (+ step 1) (vector-length argument-vector))
                     (unionq output (hashtable-ref results entry '()))
                     (adjoinq
                      (recursive-entry-state-at entry (+ step 1))
                      output)))
                (else output))))
            ((and (vector? target)
                  (= (vector-length target) 3)
                  (eq? (vector-ref target 0) 'state))
             (let* ((entry (hashtable-ref state-entries target #f))
                    (descriptor
                     (and entry (builtin-entry-descriptor entry)))
                    (expected
                     (and descriptor
                          (compiler-expected-arguments descriptor)))
                    (step (builtin-state-step target)))
               (if (and entry expected (< step (length expected))
                        (eq? (list-ref expected step) 'value))
                   (let* ((ordinal (value-count-before expected step))
                          (argument-vector
                           (hashtable-ref builtin-arguments entry #f))
                          (last? (= (+ step 1) (length expected))))
                     (when (< ordinal (vector-length argument-vector))
                       (grow-vector! argument-vector ordinal arguments))
                     (if last?
                         (unionq
                          output
                          (control-result-values entry argument-vector))
                         (adjoinq
                          (builtin-state-at entry (+ step 1)) output)))
                   output)))
            (else output)))
         '() functions)))

      (define (abstract-force values)
        (fold-left
         (lambda (output target)
           (cond
            ((and (code-entry? target)
                  (eq? (code-entry-kind target) 'delay))
             (unionq output (hashtable-ref results target '())))
            ((and (vector? target)
                  (= (vector-length target) 3)
                  (eq? (vector-ref target 0) 'state))
             (let* ((entry (hashtable-ref state-entries target #f))
                    (expected
                     (and entry
                          (compiler-expected-arguments
                           (builtin-entry-descriptor entry))))
                    (step (builtin-state-step target)))
               (if (and expected (< step (length expected))
                        (eq? (list-ref expected step) 'type))
                   (if (= (+ step 1) (length expected))
                       (unionq
                        output
                        (control-result-values
                         entry (hashtable-ref builtin-arguments entry #f)))
                       (adjoinq
                        (builtin-state-at entry (+ step 1)) output))
                   output)))
            (else output)))
         '() values))

      (define (record-case-targets! owner alternative stage targets)
        (record-site! owner (case-target-key alternative stage) targets))

      (define (apply-known-fields owner alternative initial arguments)
        (let loop ((functions initial) (remaining arguments) (stage 0))
          (if (null? remaining)
              functions
              (begin
                (record-case-targets!
                 owner alternative stage functions)
                (loop
                 (abstract-apply functions (car remaining))
                 (cdr remaining) (+ stage 1))))))

      (define (apply-dynamic-fields owner alternative initial)
        ;; A first-order Val constructor can have any finite number of
        ;; first-order fields.  Close alternatives under repeated application
        ;; until the finite 0-CFA target set stabilizes.
        (let loop ((current initial) (all initial) (remaining 0))
          (record-case-targets! owner alternative 'dynamic current)
          (if (> remaining (+ 1 (length (closure-context-lambdas context))))
              all
              (let* ((next
                      (abstract-apply current (list abstract-first-order)))
                     (combined (unionq all next)))
                (if (or (null? next) (same-setq? combined all))
                    combined
                    (loop next combined (+ remaining 1)))))))

      (define (run-pass)
        (let ((memo-by-owner (make-eqv-hashtable)))
          (define (owner-memo owner)
            (or (hashtable-ref memo-by-owner owner #f)
                (let ((table (make-hashtable equal-hash equal?)))
                  (hashtable-set! memo-by-owner owner table)
                  table)))
          (define (owner-constructor-tokens owner)
            (or (hashtable-ref constructor-tokens owner #f)
                (let ((table (make-hashtable equal-hash equal?)))
                  (hashtable-set! constructor-tokens owner table)
                  table)))
          (define (constructor-token owner current)
            (let ((table (owner-constructor-tokens owner)))
              (or
               (hashtable-ref table current #f)
               (let ((token
                      (make-abstract-constructor
                       (vector-ref current 1)
                       (make-vector (length (vector-ref current 2)) '()))))
                 (hashtable-set! table current token)
                 token))))
          (define (evaluate owner current environment)
            (let* ((memo (owner-memo owner))
                   (cached (hashtable-ref memo current #f)))
              (or
               cached
               (let ((answer
                      (case (vector-ref current 0)
                        ((var)
                         (environment-values
                          environment (vector-ref current 1)))
                        ((con)
                         (term-constant-shapes (vector-ref current 1)))
                        ((builtin)
                         (let* ((entry
                                 (builtin-entry-by-name
                                  context
                                  (compiler-builtin-name
                                   (vector-ref current 1))))
                                (state (and entry
                                            (builtin-state-at entry 0))))
                           (if state (list state) '())))
                        ((rec-ref)
                         (let* ((id
                                 (and (native-recursion-ref? current)
                                      (native-recursion-ref-id current)))
                                (entry
                                 (and id
                                      (hashtable-ref
                                       (closure-context-recursive-table context)
                                       id #f))))
                           (if entry
                               (list (recursive-entry-state-at entry 0))
                               '())))
                        ((lam)
                         (let ((entry
                                (hashtable-ref
                                 (closure-context-lambda-table context)
                                 current #f)))
                           (when entry
                             (let ((summary
                                    (hashtable-ref captures entry #f)))
                               (let loop
                                   ((indices (code-entry-captures entry))
                                    (index 0))
                                 (unless (null? indices)
                                   (grow-vector!
                                    summary index
                                    (environment-values
                                     environment (car indices)))
                                   (loop (cdr indices) (+ index 1))))))
                           (if entry (list entry) '())))
                        ((delay)
                         (let ((entry
                                (hashtable-ref
                                 (closure-context-delay-table context)
                                 current #f)))
                           (when entry
                             (let ((summary
                                    (hashtable-ref captures entry #f)))
                               (let loop
                                   ((indices (code-entry-captures entry))
                                    (index 0))
                                 (unless (null? indices)
                                   (grow-vector!
                                    summary index
                                    (environment-values
                                     environment (car indices)))
                                   (loop (cdr indices) (+ index 1))))))
                           (if entry (list entry) '())))
                        ((app)
                         (let* ((function-term (vector-ref current 1))
                                (argument-term (vector-ref current 2))
                                (functions
                                 (evaluate owner function-term environment))
                                (arguments
                                 (evaluate owner argument-term environment))
                                (correlated-self?
                                 (and
                                  (node? function-term 'var 2)
                                  (node? argument-term 'var 2)
                                  (= (vector-ref function-term 1)
                                     (vector-ref argument-term 1)))))
                           (record-site! owner function-term functions)
                           (abstract-apply
                            functions arguments correlated-self?)))
                        ((force)
                         (let* ((value-term (vector-ref current 1))
                                (values
                                 (evaluate owner value-term environment)))
                           (record-force-site! owner value-term values)
                           (abstract-force values)))
                        ((constr)
                         (let* ((token (constructor-token owner current))
                                (summaries
                                 (abstract-constructor-fields token)))
                           (let loop ((fields (vector-ref current 2))
                                      (index 0))
                             (unless (null? fields)
                               (grow-vector!
                                summaries index
                                (evaluate owner (car fields) environment))
                               (loop (cdr fields) (+ index 1))))
                           (list token)))
                        ((case)
                         (let* ((scrutinee (vector-ref current 1))
                                (scrutinee-values
                                 (evaluate owner scrutinee environment))
                                (alternatives (vector-ref current 2))
                                (alternative-values
                                 (map (lambda (alternative)
                                        (evaluate owner alternative environment))
                                      alternatives)))
                           (define (alternative-result index arguments)
                             (if (or (< index 0)
                                     (>= index (length alternatives)))
                                 '()
                                 (let ((alternative
                                        (list-ref alternatives index)))
                                   (apply-known-fields
                                    owner alternative
                                    (list-ref alternative-values index)
                                    arguments))))
                           (define (all-alternative-results)
                             (fold-left unionq '() alternative-values))
                           (define (generic-constructor-results)
                             (fold-left
                              (lambda (result alternative+values)
                                (unionq
                                 result
                                 (apply-dynamic-fields
                                  owner
                                  (car alternative+values)
                                  (cdr alternative+values))))
                              '()
                              (map cons alternatives alternative-values)))
                           (fold-left
                            (lambda (output value)
                              (cond
                               ((abstract-constructor? value)
                                (let* ((tag (abstract-constructor-tag value))
                                       (selected
                                        (and (>= tag 0)
                                             (< tag (length alternatives))
                                             (list-ref
                                              alternative-values tag))))
                                  (if (not selected) output
                                      (unionq
                                       output
                                       (let ((alternative
                                              (list-ref alternatives tag)))
                                         (apply-known-fields
                                          owner alternative selected
                                          (vector->list
                                           (abstract-constructor-fields
                                            value))))))))
                               ((abstract-sequence? value)
                                (if (eq? (abstract-sequence-kind value) 'list)
                                    (unionq
                                     output
                                     (unionq
                                      (alternative-result 1 '())
                                      (alternative-result
                                       0
                                       (list
                                        (vector-ref
                                         (abstract-sequence-elements value) 0)
                                        (list value)))))
                                    output))
                               ((abstract-pair? value)
                                (unionq
                                 output
                                 (alternative-result
                                  0
                                  (list (abstract-pair-first value)
                                        (abstract-pair-second value)))))
                               ((memq value '(shape-vbool shape-vint))
                                (unionq output (all-alternative-results)))
                               ((eq? value abstract-vunit)
                                (unionq output (alternative-result 0 '())))
                               ((eq? value abstract-vlist)
                                (unionq
                                 output
                                 (unionq
                                  (alternative-result 1 '())
                                  (alternative-result
                                   0
                                   (list
                                    (list abstract-first-order)
                                    (list abstract-vlist))))))
                               ((eq? value abstract-vdata-list)
                                (unionq
                                 output
                                 (unionq
                                  (alternative-result 1 '())
                                  (alternative-result
                                   0
                                   (list
                                    (list abstract-vdata)
                                    (list abstract-vdata-list))))))
                               ((eq? value abstract-vpair-data-list)
                                (unionq
                                 output
                                 (unionq
                                  (alternative-result 1 '())
                                  (alternative-result
                                   0
                                   (list
                                    (list abstract-vpair-data)
                                    (list abstract-vpair-data-list))))))
                               ((eq? value abstract-vpair)
                                (unionq
                                 output
                                 (alternative-result
                                  0
                                  (list (list abstract-first-order)
                                        (list abstract-first-order)))))
                               ((eq? value abstract-vpair-data)
                                (unionq
                                 output
                                 (alternative-result
                                  0
                                  (list (list abstract-vdata)
                                        (list abstract-vdata)))))
                               ((eq? value abstract-vconstr)
                                (unionq output
                                        (generic-constructor-results)))
                               ((eq? value abstract-first-order)
                                (unionq output
                                        (generic-constructor-results)))
                               (else output)))
                            '() scrutinee-values)))
                        ((uerror) '())
                        (else '()))))
                 (record-value! owner current answer)
                 (hashtable-set! memo current answer)
                 answer))))

          (let ((root-environment
                 (let loop ((index 1) (remaining source-environment)
                            (result '()))
                   (if (null? remaining) result
                       (loop
                        (+ index 1) (cdr remaining)
                        (cons
                         (cons index (symbolic-input-shapes (car remaining)))
                         result))))))
            (evaluate (root-owner context) term root-environment))

          (for-each
           (lambda (entry)
             (let* ((capture-indices (code-entry-captures entry))
                    (capture-values (hashtable-ref captures entry #f))
                    (owner (code-entry-function-id entry))
                    (environment
                     (let loop ((indices capture-indices) (index 0)
                                (result
                                 (if (eq? (code-entry-kind entry) 'lambda)
                                     (list
                                      (cons 1
                                            (hashtable-ref
                                             parameters entry '())))
                                     '())))
                       (if (null? indices) result
                           (loop
                            (cdr indices) (+ index 1)
                            (cons
                             (cons
                              (+ (car indices)
                                 (if (eq? (code-entry-kind entry) 'lambda)
                                     1 0))
                              (vector-ref capture-values index))
                             result))))))
               (grow-table!
                results entry
                (evaluate
                 owner
                 (vector-ref
                  (code-entry-node entry)
                  (if (eq? (code-entry-kind entry) 'lambda) 2 1))
                 environment))))
           (append (closure-context-lambdas context)
                   (closure-context-delays context)))

          (for-each
           (lambda (entry)
             (let* ((binding (recursive-entry-binding entry))
                    (argument-vector
                     (hashtable-ref recursive-arguments entry #f))
                    (arguments (vector->list argument-vector))
                    (capture-count
                     (native-recursion-binding-capture-count binding))
                    (self
                     (case (native-recursion-binding-self-style binding)
                       ((bound)
                        (recursive-entry-state-at entry capture-count))
                       ((redex) (recursive-entry-seed entry))
                       (else #f)))
                    (environment
                     (let loop ((remaining (reverse arguments))
                                (index 1) (result '()))
                       (if (null? remaining)
                           (cons
                            (cons (+ (length arguments) 1)
                                  (if self (list self) '()))
                            result)
                           (loop
                            (cdr remaining) (+ index 1)
                            (cons (cons index (car remaining)) result))))))
               (grow-table!
                results entry
                (evaluate
                 (recursive-entry-function-id entry)
                 (native-recursion-binding-body binding)
                 environment))))
           (closure-context-recursive-entries context))))

      (define (flow-target-summary target)
        (cond
         ((code-entry? target)
          (list (code-entry-kind target)
                (code-entry-function-id target)))
         ((recursive-state? target)
          (list
           'recursive
           (recursive-entry-function-id
            (recursive-state-entry target))
           (recursive-state-step target)))
         ((and (vector? target) (= (vector-length target) 3)
               (eq? (vector-ref target 0) 'state))
          (list 'builtin (builtin-state-step target)
                (builtin-state-tag target)))
         ((abstract-constructor? target)
          (list 'constructor
                (abstract-constructor-tag target)
                (vector-length (abstract-constructor-fields target))))
         ((abstract-sequence? target)
          (list 'sequence (abstract-sequence-kind target)))
         ((abstract-pair? target) 'pair)
         (else target)))

      (define (flow-set-summary targets)
        (map flow-target-summary targets))

      (define (print-flow-diagnostics)
        (for-each
         (lambda (entry)
           (let* ((capture-vector (hashtable-ref captures entry #f))
                  (body
                   (vector-ref
                    (code-entry-node entry)
                    (if (eq? (code-entry-kind entry) 'lambda) 2 1))))
             (fprintf
              (current-error-port)
              "closure-flow id=~a kind=~a body=~a captures=~s parameter=~s results=~s\n"
              (code-entry-function-id entry)
              (code-entry-kind entry)
              (vector-ref body 0)
              (if capture-vector
                  (map flow-set-summary (vector->list capture-vector))
                  '())
              (flow-set-summary
               (hashtable-ref parameters entry '()))
              (flow-set-summary
               (hashtable-ref results entry '())))))
         (append (closure-context-lambdas context)
                 (closure-context-delays context))))

      ;; Allocate stable summary cells before the fixed point starts.
      (for-each
       (lambda (entry)
         (hashtable-set! parameters entry '())
         (hashtable-set!
          captures entry
          (make-vector (length (code-entry-captures entry)) '()))
         (hashtable-set! results entry '()))
       (append (closure-context-lambdas context)
               (closure-context-delays context)))
      (for-each
       (lambda (entry)
         (hashtable-set!
          recursive-arguments entry
          (make-vector (recursive-entry-arity entry) '()))
         (hashtable-set! results entry '()))
       (closure-context-recursive-entries context))
      (for-each
       (lambda (entry)
         (hashtable-set!
          builtin-arguments entry
          (make-vector (bdesc-arity (builtin-entry-descriptor entry)) '()))
         (for-each
          (lambda (state) (hashtable-set! state-entries state entry))
          (builtin-entry-states entry)))
       (closure-context-builtins context))

      (let loop ((iteration 0))
        (set! changed? #f)
        (run-pass)
        (when (getenv "PLUTUSS_CLOSURE_ANALYSIS_DIAGNOSTICS")
          (fprintf
           (current-error-port)
           "closure analysis iteration ~a: changed ~s\n"
           iteration changed?))
        (cond
         ((not changed?)
         (set-closure-context-call-targets! context site-targets)
          (set-closure-context-force-targets! context force-site-targets)
          (set-closure-context-value-targets! context value-targets)
          (when (getenv "PLUTUSS_CLOSURE_FLOW_DIAGNOSTICS")
            (print-flow-diagnostics))
          site-targets)
         ((>= iteration 100)
          (assertion-violation
           'symbolic-evaluate/closure-converted
           "whole-program call-target analysis did not converge"))
         (else (loop (+ iteration 1)))))))

  (define (builtin-literal-value context descriptor)
    (let* ((entry
            (builtin-entry-by-name context (compiler-builtin-name descriptor)))
           (state (and entry (builtin-state-at entry 0))))
      (unless state
        (assertion-violation
         'symbolic-evaluate/closure-converted
         "builtin has no runtime state" (compiler-builtin-name descriptor)))
      (code-value (builtin-state-tag state) '())))

  (define (builtin-entry-for-state context state)
    (find
     (lambda (entry) (memq state (builtin-entry-states entry)))
     (closure-context-builtins context)))

  (define (all-recursive-states context)
    (apply
     append
     (map
      (lambda (entry)
        (let ((seed (recursive-entry-seed entry)))
          (if seed
              (cons seed (recursive-entry-states entry))
              (recursive-entry-states entry))))
      (closure-context-recursive-entries context))))

  (define (all-application-targets context)
    (append
     (closure-context-lambdas context)
     (all-recursive-states context)
     (apply append
            (map builtin-entry-states
                 (closure-context-builtins context)))))

  (define (all-runtime-targets context)
    ;; Delays are not callable, but they can flow through UPLC containers and
    ;; later become force targets.  `first-order` represents every source
    ;; value that cannot carry a compiler-private closure tag.
    (cons
     abstract-first-order
     (append
      (closure-context-lambdas context)
      (closure-context-delays context)
      (all-recursive-states context)
      (apply append
             (map builtin-entry-states
                  (closure-context-builtins context))))))

  (define (callable-application-target? context target)
    (or (recursive-state? target)
        (and (code-entry? target)
             (eq? (code-entry-kind target) 'lambda))
        (and
         (vector? target) (= (vector-length target) 3)
         (eq? (vector-ref target 0) 'state)
         (let* ((entry (builtin-entry-for-state context target))
                (expected
                 (and entry
                      (compiler-expected-arguments
                       (builtin-entry-descriptor entry))))
                (step (builtin-state-step target)))
           (and expected (< step (length expected))
                (eq? (list-ref expected step) 'value))))))

  (define (forceable-target? context target)
    (or
     (and (code-entry? target)
          (eq? (code-entry-kind target) 'delay))
     (and
      (vector? target) (= (vector-length target) 3)
      (eq? (vector-ref target 0) 'state)
      (let* ((entry (builtin-entry-for-state context target))
             (expected
              (and entry
                   (compiler-expected-arguments
                    (builtin-entry-descriptor entry))))
             (step (builtin-state-step target)))
        (and expected (< step (length expected))
             (eq? (list-ref expected step) 'type))))))

  (define (runtime-target-tag target)
    (cond
     ((code-entry? target) (code-entry-tag target))
     ((recursive-state? target) (recursive-state-tag target))
     ((and (vector? target) (= (vector-length target) 3)
           (eq? (vector-ref target 0) 'state))
      (builtin-state-tag target))
     (else
      (assertion-violation
       'symbolic-evaluate/closure-converted
       "invalid runtime dispatch target" target))))

  (define (runtime-target-key target)
    (list (runtime-target-tag target)))

  (define (canonical-targets targets)
    (list-sort
     (lambda (left right)
       (< (runtime-target-tag left) (runtime-target-tag right)))
     targets))

  (define (register-dispatcher! context kind targets)
    (let* ((ordered (canonical-targets targets))
           (key (cons kind (map runtime-target-key ordered)))
           (table (closure-context-dispatch-table context))
           (known (hashtable-ref table key #f)))
      (or
       known
       (let* ((id (closure-context-next-dispatch-id context))
              (entry (make-dispatch-entry kind id ordered)))
         (set-closure-context-next-dispatch-id! context (+ id 1))
         (hashtable-set! table key entry)
         (set-closure-context-dispatchers!
          context (cons entry (closure-context-dispatchers context)))
         entry))))

  (define (application-target-branches
           context fuel function argument targets)
    (let ((branches '()))
      (define (add! condition result)
        (set! branches (cons (cons condition result) branches)))
      (for-each
       (lambda (target)
         (cond
          ((code-entry? target)
           (let* ((captures (code-entry-captures target))
                  (fields (smt-app "vConstrFields" (list function))))
             (add!
              (code-test function (code-entry-tag target))
              (smt-app
               (function-name context (code-entry-function-id target))
               (append
                (list (fuel-expression fuel))
                (let loop ((index 0) (remaining captures) (result '()))
                  (if (null? remaining)
                      (reverse result)
                      (loop
                       (+ index 1) (cdr remaining)
                       (cons (list-field fields index) result))))
                (list argument))))))
          ((recursive-state? target)
           (let* ((entry (recursive-state-entry target))
                  (binding (recursive-entry-binding entry))
                  (step (recursive-state-step target))
                  (fields (state-fields function)))
             (if (eq? step 'seed)
                 (let* ((capture-count
                         (native-recursion-binding-capture-count binding))
                        (next-state
                         (recursive-entry-state-at entry capture-count)))
                   (add!
                    (smt-smart-and
                     (code-test function (recursive-state-tag target))
                     (code-test argument (recursive-state-tag target)))
                    (native-ok
                     (smt-app
                      "VConstr"
                      (list (smt-int (recursive-state-tag next-state))
                            fields)))))
                 (let* ((last?
                         (= (+ step 1) (recursive-entry-arity entry)))
                        (next-state
                         (and
                          (not last?)
                          (recursive-entry-state-at entry (+ step 1))))
                        (result
                         (if
                          last?
                          (smt-app
                           (function-name
                            context (recursive-entry-function-id entry))
                           (cons
                            (smt-sub
                             (fuel-expression fuel)
                             (smt-int
                              (native-recursion-binding-depth-cost binding)))
                            (append
                             (let loop ((index 0) (values '()))
                               (if (= index step)
                                   values
                                   (loop
                                    (+ index 1)
                                    (cons
                                     (list-field fields index) values))))
                             (list argument))))
                          (native-ok
                           (smt-app
                            "VConstr"
                            (list
                             (smt-int (recursive-state-tag next-state))
                             (smt-app "VCons"
                                      (list argument fields))))))))
                   (add!
                    (code-test function (recursive-state-tag target))
                    result)))))
          (else
           (let* ((entry (builtin-entry-for-state context target))
                  (descriptor (builtin-entry-descriptor entry))
                  (expected (compiler-expected-arguments descriptor))
                  (step (builtin-state-step target))
                  (last? (= (+ step 1) (length expected)))
                  (fields (smt-app "vConstrFields" (list function)))
                  (next-state
                   (and (not last?) (builtin-state-at entry (+ step 1))))
                  (result
                   (if last?
                       (smt-app
                        (function-name
                         context (builtin-entry-function-id entry))
                        (append
                         (list (fuel-expression fuel)
                               (smt-app "VUnit" '()) argument)
                         (let loop
                             ((index 0)
                              (count (- (bdesc-arity descriptor) 1))
                              (values '()))
                           (if (= index count)
                               (reverse values)
                               (loop
                                (+ index 1) count
                                (cons (list-field fields index) values))))))
                       (native-ok
                        (code-value
                         (builtin-state-tag next-state)
                         (cons
                          argument
                          (let loop
                              ((index 0)
                               (count
                                (length
                                 (filter
                                  (lambda (item) (eq? item 'value))
                                  (list-head expected step))))
                               (values '()))
                            (if (= index count)
                                (reverse values)
                                (loop
                                 (+ index 1) count
                                 (cons
                                  (list-field fields index) values))))))))))
             (add!
              (code-test function (builtin-state-tag target)) result)))))
       targets)
      (fold-right
       (lambda (branch rest)
         (smt-smart-ite (car branch) (cdr branch) rest))
       native-error (reverse branches))))

  (define (compile-application-dispatch
           context owner fuel function argument analyzed-targets)
    (let ((targets
           (filter
            (lambda (target)
              (callable-application-target? context target))
            (or analyzed-targets (all-application-targets context)))))
      (if (null? targets)
          (fuel-step fuel (lambda (next) native-error))
        (let ((dispatcher
               (register-dispatcher! context 'apply targets)))
          (smt-app
           (dispatch-name context (dispatch-entry-function-id dispatcher))
           (list (fuel-expression fuel) function argument))))))

  (define (force-target-branches context fuel value targets)
    (let ((branches '()))
      (define (add! condition result)
        (set! branches (cons (cons condition result) branches)))
      (for-each
       (lambda (target)
         (cond
          ((code-entry? target)
           (let ((fields (state-fields value)))
             (add!
              (code-test value (code-entry-tag target))
              (smt-app
               (function-name context (code-entry-function-id target))
               (append
                (list (fuel-expression fuel) (smt-app "VUnit" '()))
                (let loop
                    ((index 0)
                     (remaining (code-entry-captures target))
                     (result '()))
                  (if (null? remaining)
                      (reverse result)
                      (loop
                       (+ index 1) (cdr remaining)
                       (cons (list-field fields index) result)))))))))
          (else
           (let* ((entry (builtin-entry-for-state context target))
                  (expected
                   (compiler-expected-arguments
                    (builtin-entry-descriptor entry)))
                  (step (builtin-state-step target))
                  (last? (= (+ step 1) (length expected)))
                  (next-state
                   (and (not last?) (builtin-state-at entry (+ step 1)))))
             (add!
              (code-test value (builtin-state-tag target))
              (if last?
                  (smt-app
                   (function-name
                    context (builtin-entry-function-id entry))
                   (list (fuel-expression fuel) (smt-app "VUnit" '())))
                  (native-ok
                   ;; Force consumes no value argument; preserve the fields
                   ;; accumulated by earlier value applications exactly.
                   (smt-app
                    "VConstr"
                    (list
                     (smt-int (builtin-state-tag next-state))
                     (state-fields value))))))))))
       targets)
      (fold-right
       (lambda (branch rest)
         (smt-smart-ite (car branch) (cdr branch) rest))
       native-error (reverse branches))))

  (define (compile-force-dispatch context owner fuel value analyzed-targets)
    (let ((targets
           (filter
            (lambda (target) (forceable-target? context target))
            (or analyzed-targets (all-runtime-targets context)))))
      (if (null? targets)
          (fuel-step fuel (lambda (next) native-error))
        (let ((dispatcher
               (register-dispatcher! context 'force targets)))
          (smt-app
           (dispatch-name context (dispatch-entry-function-id dispatcher))
           (list (fuel-expression fuel) value))))))

  (define (compile-apply-list-dispatch
           context owner fuel function items analyzed-targets)
    (let* ((candidates
            (or analyzed-targets (all-application-targets context)))
           (targets
            (filter
             (lambda (target)
               (callable-application-target? context target))
             candidates))
           (dispatcher
            (register-dispatcher! context 'apply-list targets)))
      (smt-app
       (vlist-function-name
        context (dispatch-entry-function-id dispatcher))
       (list (fuel-expression fuel) function items))))

  ;; Case alternatives and constructor-field sequencing are mutually
  ;; recursive with the term compiler.  Bind the procedure before those
  ;; helpers so the R6RS library expander sees the lexical reference.
  (define compile-term-dispatch (vector #f))
  (define (compile-term . arguments)
    (apply (vector-ref compile-term-dispatch 0) arguments))

  (define (compile-fields context owner terms environment fuel continuation)
    (if (null? terms)
        (continuation '())
        (bind-native
         context owner
         (compile-term context owner (car terms) environment fuel)
         (lambda (head)
           (compile-fields
            context owner (cdr terms) environment fuel
            (lambda (tail) (continuation (cons head tail))))))))

  (define (alternative-at alternatives index)
    (and (>= index 0)
         (< index (length alternatives))
         (list-ref alternatives index)))

  (define (compile-known-field-applications
           context owner alternative function arguments fuel)
    (let loop ((current function) (remaining arguments) (stage 0))
      (if (null? remaining)
          (native-ok current)
          (bind-native
           context owner
           (compile-application-dispatch
            context owner fuel current (car remaining)
            (analyzed-case-targets
             context owner alternative stage))
           (lambda (next)
             (loop next (cdr remaining) (+ stage 1)))))))

  (define (apply-alternative context owner alternative arguments
                             environment fuel)
    (if (not alternative)
        native-error
        (bind-native
         context owner
         (compile-term context owner alternative environment fuel)
         (lambda (function)
           (compile-known-field-applications
            context owner alternative function arguments fuel)))))

  (define (apply-alternative/dynamic
           context owner alternative fields environment fuel)
    (if (not alternative)
        native-error
        (bind-native
         context owner
         (compile-term context owner alternative environment fuel)
         (lambda (function)
           (compile-apply-list-dispatch
            context owner fuel function fields
            (analyzed-case-targets
             context owner alternative 'dynamic))))))

  (define (case-branches context owner value alternatives environment fuel
                         possible-values)
    (let ((branches '()))
      (define (add! condition result)
        (set! branches (cons (cons condition result) branches)))
      (define (is name) (smt-is-ctor name value))
      (define (possible? shape)
        (or
         (not possible-values)
         (memq abstract-first-order possible-values)
         (memq shape possible-values)
         (and (eq? shape abstract-vconstr)
              (exists abstract-constructor? possible-values))
         (and (eq? shape abstract-vlist)
              (exists
               (lambda (candidate)
                 (and (abstract-sequence? candidate)
                      (eq? (abstract-sequence-kind candidate) 'list)))
               possible-values))
         (and (eq? shape abstract-varray)
              (exists
               (lambda (candidate)
                 (and (abstract-sequence? candidate)
                      (eq? (abstract-sequence-kind candidate) 'array)))
               possible-values))
         (and (eq? shape abstract-vpair)
              (exists abstract-pair? possible-values))))
      (define (generic-constructor-possible?)
        (or (not possible-values)
            (memq abstract-first-order possible-values)
            (memq abstract-vconstr possible-values)))
      (define (known-constructor-signatures)
        (if (not possible-values)
            '()
            (fold-left
             (lambda (result candidate)
               (if (abstract-constructor? candidate)
                   (let ((signature
                          (cons
                           (abstract-constructor-tag candidate)
                           (vector-length
                            (abstract-constructor-fields candidate)))))
                     (if (member signature result)
                         result
                         (cons signature result)))
                   result))
             '() possible-values)))
      (define (vlist-exact-length? fields count)
        (if (= count 0)
            (smt-is-ctor "VNil" fields)
            (smt-smart-and
             (smt-is-ctor "VCons" fields)
             (vlist-exact-length?
              (smt-app "vtail" (list fields)) (- count 1)))))
      (define (vlist-fields fields count)
        (let loop ((index 0) (remaining count) (result '()))
          (if (= remaining 0)
              (reverse result)
              (loop
               (+ index 1) (- remaining 1)
               (cons (list-field fields index) result)))))
      (define (selected condition index arguments)
        (let ((alternative (alternative-at alternatives index)))
          (when alternative
            (add! condition
                  (apply-alternative
                   context owner alternative arguments environment fuel)))))

      ;; Bool tags are false=0 and true=1.
      (when (and (possible? abstract-vbool)
                 (<= (length alternatives) 2))
        (let ((boolean (smt-app "unVBool" (list value))))
          (selected (smt-smart-and (is "VBool") (smt-not boolean)) 0 '())
          (selected (smt-smart-and (is "VBool") boolean) 1 '())))

      (when (and (possible? abstract-vunit)
                 (<= (length alternatives) 1))
        (selected (is "VUnit") 0 '()))

      (when (possible? abstract-vint)
        (let ((integer (smt-app "unVInt" (list value))))
          (do ((index 0 (+ index 1)))
              ((= index (length alternatives)))
            (selected
             (smt-all
              (list (is "VInt") (smt-ge integer (smt-int 0))
                    (smt-eq integer (smt-int index))))
             index '()))))

      (when (and (possible? abstract-vlist)
                 (<= (length alternatives) 2))
        (let* ((items (smt-app "unVList" (list value)))
               (nil? (smt-is-ctor "VNil" items)))
          (selected (smt-smart-and (is "VList") nil?) 1 '())
          (selected
           (smt-all (list (is "VList") (smt-not nil?))) 0
           (list (smt-app "vhead" (list items))
                 (smt-app "VList"
                          (list (smt-app "vtail" (list items))))))))
      (when (and (possible? abstract-vdata-list)
                 (<= (length alternatives) 2))
        (let* ((items (smt-app "unVDataList" (list value)))
               (nil? (smt-is-ctor "DNil" items)))
          (selected (smt-smart-and (is "VDataList") nil?) 1 '())
          (selected
           (smt-all (list (is "VDataList") (smt-not nil?))) 0
           (list (smt-app "VData"
                          (list (smt-app "dhead" (list items))))
                 (smt-app "VDataList"
                          (list (smt-app "dtail" (list items))))))))
      (when (and (possible? abstract-vpair-data-list)
                 (<= (length alternatives) 2))
        (let* ((items (smt-app "unVPairDataList" (list value)))
               (nil? (smt-is-ctor "DPNil" items)))
          (selected (smt-smart-and (is "VPairDataList") nil?) 1 '())
          (selected
           (smt-all (list (is "VPairDataList") (smt-not nil?))) 0
           (list
            (smt-app
             "VPairData"
             (list (smt-app "dpKey" (list items))
                   (smt-app "dpValue" (list items))))
            (smt-app "VPairDataList"
                     (list (smt-app "dpTail" (list items))))))))

      (when (and (possible? abstract-vpair)
                 (<= (length alternatives) 1))
        (selected
         (is "VPair") 0
         (list (smt-app "vfst" (list value))
               (smt-app "vsnd" (list value)))))
      (when (and (possible? abstract-vpair-data)
                 (<= (length alternatives) 1))
        (selected
         (is "VPairData") 0
         (list (smt-app "VData" (list (smt-app "pdfst" (list value))))
               (smt-app "VData" (list (smt-app "pdsnd" (list value)))))))

      ;; Source-level constructors are nonnegative.  Negative tags are the
      ;; compiler's closure/delay/builtin values and are not caseable.
      (when (possible? abstract-vconstr)
        (let ((tag (smt-app "vConstrTag" (list value)))
              (fields (smt-app "vConstrFields" (list value))))
          (if (generic-constructor-possible?)
              (do ((index 0 (+ index 1)))
                  ((= index (length alternatives)))
                (let ((alternative (alternative-at alternatives index)))
                  (when alternative
                    (add!
                     (smt-all
                      (list (is "VConstr") (smt-ge tag (smt-int 0))
                            (smt-eq tag (smt-int index))))
                     (apply-alternative/dynamic
                      context owner alternative fields environment fuel)))))
              (for-each
               (lambda (signature)
                 (let* ((index (car signature))
                        (count (cdr signature))
                        (alternative
                         (alternative-at alternatives index)))
                   (when alternative
                     (add!
                      (smt-all
                       (list
                        (is "VConstr")
                        (smt-eq tag (smt-int index))
                        (vlist-exact-length? fields count)))
                      (apply-alternative
                       context owner alternative
                       (vlist-fields fields count)
                       environment fuel)))))
               (known-constructor-signatures)))))

      (fold-right
       (lambda (branch rest)
         (smt-smart-ite (car branch) (cdr branch) rest))
       native-error (reverse branches))))

  (define compile-term-initialized
    (begin
      (vector-set!
       compile-term-dispatch 0
       (lambda (context owner term environment fuel)
      (fuel-step
     fuel
     (lambda (next)
       (case (vector-ref term 0)
         ((var)
          (let ((value (environment-ref environment (vector-ref term 1))))
            (if value (native-ok value) native-error)))
         ((con)
          (let* ((constant (vector-ref term 1))
                 (value
                  (if (exact-const? constant)
                      (symbolic-value-from-exact-constant constant)
                      (symbolic-constant-from-uplc constant)))
                 (encoded (and value (encode-symbolic-value value))))
            (if encoded (native-ok encoded) native-error)))
         ((builtin)
          (native-ok
           (builtin-literal-value context (vector-ref term 1))))
         ((rec-ref)
          (let* ((id
                  (and (native-recursion-ref? term)
                       (native-recursion-ref-id term)))
                 (entry
                  (and id
                       (hashtable-ref
                        (closure-context-recursive-table context) id #f)))
                 (state (and entry (recursive-entry-state-at entry 0))))
            (if state
                (native-ok (code-value (recursive-state-tag state) '()))
                native-error)))
         ((lam)
          (let ((entry
                 (hashtable-ref
                  (closure-context-lambda-table context) term #f)))
            (if entry
                (native-ok
                 (code-value (code-entry-tag entry)
                             (capture-values entry environment)))
                native-error)))
         ((delay)
          (let ((entry
                 (hashtable-ref
                  (closure-context-delay-table context) term #f)))
            (if entry
                (native-ok
                 (code-value (code-entry-tag entry)
                             (capture-values entry environment)))
                native-error)))
         ((app)
          (let* ((function-term (vector-ref term 1))
                 (argument-term (vector-ref term 2))
                 (targets
                  (analyzed-call-targets context owner function-term)))
            (bind-native
             context owner
             (compile-term context owner function-term environment next)
             (lambda (function)
               (bind-native
                context owner
                (compile-term context owner argument-term environment next)
                (lambda (argument)
                  (compile-application-dispatch
                   context owner next function argument targets)))))))
         ((force)
          (let* ((value-term (vector-ref term 1))
                 (targets
                  (analyzed-force-targets context owner value-term)))
            (bind-native
             context owner
             (compile-term context owner value-term environment next)
             (lambda (value)
               (compile-force-dispatch
                context owner next value targets)))))
         ((constr)
          (compile-fields
           context owner (vector-ref term 2) environment next
           (lambda (fields)
             (native-ok
              (smt-app
               "VConstr"
               (list (smt-int (vector-ref term 1)) (val-list fields)))))))
         ((case)
          (let ((scrutinee (vector-ref term 1)))
            (bind-native
             context owner
             (compile-term context owner scrutinee environment next)
             (lambda (value)
               (case-branches
                context owner value (vector-ref term 2) environment next
                (analyzed-value-targets context owner scrutinee))))))
         ((uerror) native-error)
         (else native-error))))))
      #t))

  (define (typed-declaration context name id argument-sorts)
    (smt-recursive-declaration
     name
     (let loop ((index 0) (remaining argument-sorts) (result '()))
       (if (null? remaining)
           (reverse result)
           (loop
            (+ index 1) (cdr remaining)
            (cons
             (cons (binder-name context id index) (car remaining))
             result))))
     'native-result))

  (define (named-declaration context name id argument-count)
    (typed-declaration
     context name id
     (cons 'int (make-list (- argument-count 1) 'val))))

  (define (declaration context id argument-count)
    (named-declaration
     context (function-name context id) id argument-count))

  (define (formal context id index)
    (smt-sym (binder-name context id index)))

  (define (compile-code-body fuel thunk)
    (let ((maximum-depth 0))
      (let ((body
             (parameterize
                 ((current-depth-observer
                   (lambda (depth)
                     (when (> depth maximum-depth)
                       (set! maximum-depth depth)))))
               (thunk (make-closure-fuel fuel 0)))))
        (smt-smart-ite
         (smt-ge fuel (smt-int maximum-depth))
         body native-timeout))))

  (define (compile-lambda-function context entry)
    (let* ((id (code-entry-function-id entry))
           (captures (code-entry-captures entry))
           (capture-count (length captures))
           (fuel (formal context id 0))
           (argument (formal context id (+ capture-count 1)))
           (environment
            (cons
             (cons 1 argument)
             (let loop ((remaining captures) (index 0) (result '()))
               (if (null? remaining)
                   result
                   (loop
                    (cdr remaining) (+ index 1)
                    (cons
                     (cons (+ (car remaining) 1)
                           (formal context id (+ index 1)))
                     result)))))))
      (cons
       (declaration context id (+ capture-count 2))
       (compile-code-body
        fuel
        (lambda (symbolic-fuel)
          (compile-term
           context id (vector-ref (code-entry-node entry) 2)
           environment symbolic-fuel))))))

  (define (compile-delay-function context entry)
    (let* ((id (code-entry-function-id entry))
           (captures (code-entry-captures entry))
           (fuel (formal context id 0))
           ;; Formal 1 is a checked-schema dummy, keeping even a closed delay
           ;; inside the existing `(Int Val ...) -> NativeRecResult` family.
           (environment
            (let loop ((remaining captures) (index 0) (result '()))
              (if (null? remaining)
                  result
                  (loop
                   (cdr remaining) (+ index 1)
                   (cons
                    (cons (car remaining)
                          (formal context id (+ index 2)))
                    result))))))
      (cons
       (declaration context id (+ (length captures) 2))
       (compile-code-body
        fuel
        (lambda (symbolic-fuel)
          (compile-term
           context id (vector-ref (code-entry-node entry) 1)
           environment symbolic-fuel))))))

  (define (compile-recursive-function context entry)
    (let* ((id (recursive-entry-function-id entry))
           (binding (recursive-entry-binding entry))
           (arity (recursive-entry-arity entry))
           (capture-count
            (native-recursion-binding-capture-count binding))
           (fuel (formal context id 0))
           (arguments
            (let loop ((index 0) (result '()))
              (if (= index arity)
                  (reverse result)
                  (loop (+ index 1)
                        (cons (formal context id (+ index 1)) result)))))
           (captures
            (let loop ((remaining arguments) (count capture-count)
                       (result '()))
              (if (= count 0)
                  (reverse result)
                  (loop (cdr remaining) (- count 1)
                        (cons (car remaining) result)))))
           ;; Runtime recursive states store already-applied arguments newest
           ;; first, hence captured arguments are reversed in SELF's fields.
           (self-state
            (case (native-recursion-binding-self-style binding)
              ((bound) (recursive-entry-state-at entry capture-count))
              ((redex) (recursive-entry-seed entry))
              (else #f)))
           (self
            (and self-state
                 (code-value
                  (recursive-state-tag self-state) (reverse captures))))
           (environment
            (let loop ((remaining (reverse arguments))
                       (index 1) (result '()))
              (if (null? remaining)
                  (cons (cons (+ arity 1) self) result)
                  (loop
                   (cdr remaining) (+ index 1)
                   (cons (cons index (car remaining)) result))))))
      (unless self
        (assertion-violation
         'symbolic-evaluate/closure-converted
         "invalid specialized recursive self style"
         (native-recursion-binding-self-style binding)))
      (cons
       (declaration context id (+ arity 1))
       (compile-code-body
        fuel
        (lambda (symbolic-fuel)
          (compile-term
           context id (native-recursion-binding-body binding)
           environment symbolic-fuel))))))

  (define (outcomes->native outcomes)
    (fold-right
     (lambda (outcome rest)
       (let ((result
              (case (outcome-tag outcome)
                ((ok)
                 (let ((encoded (encode-symbolic-value
                                 (outcome-value outcome))))
                   (if encoded (native-ok encoded) native-timeout)))
                ((error) native-error)
                ((timeout) native-timeout)
                (else native-timeout))))
         (smt-smart-ite
          (smt-simplify-bool (outcome-path outcome)) result rest)))
     native-timeout outcomes))

  (define (compile-builtin-function context entry)
    (let* ((id (builtin-entry-function-id entry))
           (descriptor (builtin-entry-descriptor entry))
           (arity (bdesc-arity descriptor))
           (arguments
            (let loop ((index 0) (result '()))
              (if (= index arity)
                  (reverse result)
                  (loop (+ index 1)
                        (cons (formal context id (+ index 2)) result)))))
           (outcomes
            (symbolic-evaluate-saturated-builtin
             descriptor (map sym-value-dynamic arguments))))
      (cons
       ;; Fuel + one dummy + newest-first builtin arguments.
       (declaration context id (+ arity 2))
       (outcomes->native outcomes))))

  (define (compile-dispatch-function context entry)
    (let* ((id (dispatch-entry-function-id entry))
           (kind (dispatch-entry-kind entry))
           (name
            (if (eq? kind 'apply-list)
                (vlist-function-name context id)
                (dispatch-name context id)))
           (fuel (formal context id 0))
           (value (formal context id 1))
           (argument
            (and (memq kind '(apply apply-list))
                 (formal context id 2))))
      (cons
       (if (eq? kind 'apply-list)
           (typed-declaration context name id '(int val val-list))
           (named-declaration
            context name id (if (eq? kind 'apply) 3 2)))
       (case kind
         ((apply)
          (fuel-step
           fuel
           (lambda (next)
             (application-target-branches
              context next value argument (dispatch-entry-targets entry)))))
         ((force)
          (fuel-step
           fuel
           (lambda (next)
             (force-target-branches
              context next value (dispatch-entry-targets entry)))))
         ((apply-list)
          (smt-smart-ite
           (smt-is-ctor "VNil" argument)
           (native-ok value)
           (bind-native
            context id
            (fuel-step
             fuel
             (lambda (next)
               (application-target-branches
                context next value (smt-app "vhead" (list argument))
                (dispatch-entry-targets entry))))
            (lambda (next-function)
              (smt-app
               name
               (list fuel next-function
                     (smt-app "vtail" (list argument))))))))
         (else native-error)))))

  (define (compile-base-function-pairs context)
    (append
     (map (lambda (entry) (compile-lambda-function context entry))
          (closure-context-lambdas context))
     (map (lambda (entry) (compile-delay-function context entry))
          (closure-context-delays context))
     (map (lambda (entry) (compile-recursive-function context entry))
          (closure-context-recursive-entries context))
     (map (lambda (entry) (compile-builtin-function context entry))
          (closure-context-builtins context))))

  (define (compile-dispatch-function-pairs context)
    (map
     (lambda (entry) (compile-dispatch-function context entry))
     (reverse (closure-context-dispatchers context))))

  (define (function-pair-name pair)
    (smt-recursive-declaration-name (car pair)))

  (define (generated-function-calls expression known-names)
    (let ((seen (make-eq-hashtable))
          (calls (make-hashtable string-hash string=?)))
      (define (walk current)
        (when (and (smt-expr? current)
                   (not (hashtable-ref seen current #f)))
          (hashtable-set! seen current #t)
          (case (smt-expr-tag current)
            ((app)
             (let ((name (vector-ref current 1)))
               (when (hashtable-ref known-names name #f)
                 (hashtable-set! calls name #t))
               (for-each walk (vector-ref current 2))))
            ((ite)
             (walk (vector-ref current 1))
             (walk (vector-ref current 2))
             (walk (vector-ref current 3)))
            ((let)
             (walk (vector-ref current 2))
             (walk (vector-ref current 3)))
            (else (void)))))
      (walk expression)
      (vector->list (hashtable-keys calls))))

  ;; Kosaraju over caller -> callee edges.  Components are returned in
  ;; dependency-first order, which is exactly SMT-LIB definition order:
  ;; calls outside the current recursive group can only name earlier groups.
  (define (function-pair-sccs pairs)
    (let ((known (make-hashtable string-hash string=?))
          (graph (make-hashtable string-hash string=?))
          (reverse-graph (make-hashtable string-hash string=?)))
      (for-each
       (lambda (pair)
         (let ((name (function-pair-name pair)))
           (hashtable-set! known name #t)
           (hashtable-set! reverse-graph name '())))
       pairs)
      (for-each
       (lambda (pair)
         (let* ((name (function-pair-name pair))
                (dependencies
                 (generated-function-calls (cdr pair) known)))
           (hashtable-set! graph name dependencies)
           (for-each
            (lambda (dependency)
              (hashtable-set!
               reverse-graph dependency
               (cons name
                     (hashtable-ref reverse-graph dependency '()))))
            dependencies)))
       pairs)
      (let ((visited (make-hashtable string-hash string=?))
            (finish-order '()))
        (define (finish! name)
          (unless (hashtable-ref visited name #f)
            (hashtable-set! visited name #t)
            (for-each finish! (hashtable-ref graph name '()))
            (set! finish-order (cons name finish-order))))
        (for-each (lambda (pair) (finish! (function-pair-name pair))) pairs)
        (let ((assigned (make-hashtable string-hash string=?))
              (components '()))
          (define (collect! name component)
            (if (hashtable-ref assigned name #f)
                component
                (begin
                  (hashtable-set! assigned name #t)
                  (fold-left
                   (lambda (result predecessor)
                     (collect! predecessor result))
                   (cons name component)
                   (hashtable-ref reverse-graph name '())))))
          (for-each
           (lambda (name)
             (unless (hashtable-ref assigned name #f)
               (set! components
                     (cons (collect! name '()) components))))
           finish-order)
          components))))

  ;; A large context-insensitive closure dispatcher can make many otherwise
  ;; separate loops statically mutually recursive.  Z3 must then ingest one
  ;; enormous `define-funs-rec` declaration even though every runtime call
  ;; selects exactly one target tag.  For experiments (and, once validated,
  ;; production use), fuse a large SCC into one recursive state machine:
  ;;
  ;;   old-fn(fuel, args...)  ==>  scc$arity(fuel, VInt(pc), args...)
  ;;
  ;; Every call is rewritten, so the old member declarations disappear.  A
  ;; component's members are partitioned by exact SMT signature.  Each
  ;; partition gains an integer program counter but keeps its original argument
  ;; sorts, avoiding both list packing and maximum-arity padding.  This changes
  ;; only the SMT presentation, not CEK evaluation or fuel accounting.
  (define (fuse-large-recursive-components context pairs root)
    (if (not (getenv "PLUTUSS_FUSE_LARGE_SCCS"))
        (values pairs root 0 0)
        (let* ((mode (getenv "PLUTUSS_FUSE_LARGE_SCCS"))
               (minimum-size 16)
               (components (function-pair-sccs pairs))
               (signature-table (make-hashtable string-hash string=?))
               (fusion-table (make-hashtable string-hash string=?))
               (fusions '())
               (fused-member-count 0))
          (define (packed-call fusion selector declaration arguments)
            (let ((sorts
                   (map cdr
                        (smt-recursive-declaration-arguments declaration))))
              (unless (and (= (length sorts) (length arguments))
                           (equal? sorts (vector-ref fusion 3)))
                (assertion-violation
                 'symbolic-evaluate/closure-converted
                 "invalid function signature during SCC fusion"
                 (smt-recursive-declaration-name declaration)))
              (smt-app
               (vector-ref fusion 0)
                (append
                 (list
                  (car arguments)
                 (smt-int selector))
                (cdr arguments)))))

          (define (rewrite-expression expression replacements)
            (let ((memo (make-eq-hashtable))
                  (missing (list 'missing)))
              (define (rewrite current)
                (or
                 (hashtable-ref memo current #f)
                 (let ((answer
                        (case (smt-expr-tag current)
                          ((sym)
                           (let ((replacement
                                  (hashtable-ref
                                   replacements (vector-ref current 1)
                                   missing)))
                             (if (eq? replacement missing)
                                 current replacement)))
                          ((app)
                           (let* ((name (vector-ref current 1))
                                  (arguments (map rewrite
                                                  (vector-ref current 2)))
                                  (info
                                   (hashtable-ref fusion-table name #f)))
                             (if info
                                 (packed-call
                                  (vector-ref info 0)
                                  (vector-ref info 1)
                                  (hashtable-ref signature-table name #f)
                                  arguments)
                                 (smt-app name arguments))))
                          ((ite)
                           (smt-ite
                            (rewrite (vector-ref current 1))
                            (rewrite (vector-ref current 2))
                            (rewrite (vector-ref current 3))))
                          ((let)
                           (smt-let
                            (vector-ref current 1)
                            (rewrite (vector-ref current 2))
                            (rewrite (vector-ref current 3))))
                          (else current))))
                   (hashtable-set! memo current answer)
                   answer)))
              (rewrite expression)))

          (define (empty-replacements)
            (make-hashtable string-hash string=?))

          (define (fused-member-body fusion pair)
            (let* ((id (vector-ref fusion 1))
                   (declaration (car pair))
                   (arguments
                    (smt-recursive-declaration-arguments declaration))
                   (replacements (empty-replacements)))
              (unless (and (pair? arguments) (eq? (cdar arguments) 'int))
                (assertion-violation
                 'symbolic-evaluate/closure-converted
                 "SCC member does not start with integer fuel"
                 (smt-recursive-declaration-name declaration)))
              (let loop ((remaining arguments) (index 0))
                (unless (null? remaining)
                  (hashtable-set!
                   replacements (caar remaining)
                   (formal context id (if (= index 0) 0 (+ index 1))))
                  (loop (cdr remaining) (+ index 1))))
              (rewrite-expression (cdr pair) replacements)))

          (define (fused-pair fusion)
            (let* ((name (vector-ref fusion 0))
                   (id (vector-ref fusion 1))
                   (members (vector-ref fusion 2))
                   (selector (formal context id 1))
                   (indexed
                    (let loop ((remaining members) (index 0) (result '()))
                      (if (null? remaining)
                          (reverse result)
                          (loop
                           (cdr remaining) (+ index 1)
                           (cons (cons index (car remaining)) result)))))
                   (body
                    (fold-right
                     (lambda (indexed-member rest)
                       (smt-smart-ite
                        (smt-eq selector (smt-int (car indexed-member)))
                        (fused-member-body fusion (cdr indexed-member))
                        rest))
                     native-error indexed)))
              (cons
               (typed-declaration
                context name id
                (cons 'int (cons 'int (cdr (vector-ref fusion 3)))))
               body)))

          (define (signature-groups members)
            (let ((table (make-hashtable equal-hash equal?))
                  (order '()))
              (for-each
               (lambda (pair)
                 (let* ((signature
                         (map
                          cdr
                          (smt-recursive-declaration-arguments (car pair))))
                        (known (hashtable-ref table signature #f)))
                   (unless known
                     (set! order (cons signature order)))
                   (hashtable-set!
                    table signature (cons pair (or known '())))))
               members)
              (map
               (lambda (signature)
                 (cons signature
                       (reverse (hashtable-ref table signature '()))))
               (reverse order))))

          (define (selected-fusion-member? pair)
            (let* ((name (function-pair-name pair))
                   (length (string-length name))
                   (run?
                    (and (>= length 4)
                         (string=? (substring name (- length 4) length)
                                   "$run"))))
              (cond
               ((string=? mode "run") run?)
               ((string=? mode "dispatch") (not run?))
               (else #t))))

          (for-each
           (lambda (pair)
             (hashtable-set!
              signature-table (function-pair-name pair) (car pair)))
           pairs)
          (for-each
           (lambda (component)
             (when (>= (length component) minimum-size)
               (let ((members
                      (filter
                       (lambda (pair)
                         (and
                          (member (function-pair-name pair) component)
                          (selected-fusion-member? pair)))
                       pairs)))
                 (set! fused-member-count
                       (+ fused-member-count (length members)))
                 (for-each
                  (lambda (signature+members)
                    (let* ((signature (car signature+members))
                           (group (cdr signature+members))
                           (id (closure-context-next-dispatch-id context))
                           (name (scc-function-name context id))
                           (fusion
                            (immutable-vector name id group signature)))
                      (set-closure-context-next-dispatch-id!
                       context (+ id 1))
                      (let loop ((remaining group) (selector 0))
                        (unless (null? remaining)
                          (hashtable-set!
                           fusion-table
                           (function-pair-name (car remaining))
                           (immutable-vector fusion selector))
                          (loop (cdr remaining) (+ selector 1))))
                      (set! fusions (cons fusion fusions))))
                  (signature-groups members)))))
           components)
          (set! fusions (reverse fusions))

          (if (null? fusions)
              (values pairs root 0 0)
              (let* ((retained
                      (filter
                       (lambda (pair)
                         (not
                          (hashtable-ref
                           fusion-table (function-pair-name pair) #f)))
                       pairs))
                     (rewritten
                      (map
                       (lambda (pair)
                         (cons
                          (car pair)
                          (rewrite-expression
                           (cdr pair) (empty-replacements))))
                       retained))
                     (fused (map fused-pair fusions)))
                (values
                 (append rewritten fused)
                 (rewrite-expression root (empty-replacements))
                 (length fusions) fused-member-count))))))

  (define (function-pairs->recursive-groups pairs)
    (map
     (lambda (component)
       ;; Preserve discovery order within an SCC for deterministic output.
       (let ((members
              (filter
               (lambda (pair)
                 (member (function-pair-name pair) component))
               pairs)))
         (if (and (= (length members) 1)
                  (let* ((pair (car members))
                         (name (function-pair-name pair))
                         (known (make-hashtable string-hash string=?)))
                    (hashtable-set! known name #t)
                    (not
                     (member
                      name
                      (generated-function-calls (cdr pair) known)))))
             (let* ((pair (car members))
                    (declaration (car pair)))
               (smt-define-fun
                (smt-recursive-declaration-name declaration)
                (smt-recursive-declaration-arguments declaration)
                (smt-recursive-declaration-sort declaration)
                (cdr pair)))
             (smt-define-funs-rec (map car members) (map cdr members)))))
     (function-pair-sccs pairs)))

  (define (encoded-environment environment)
    (let loop ((remaining environment) (index 1) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((encoded (encode-symbolic-value (car remaining))))
            (and encoded
                 (loop (cdr remaining) (+ index 1)
                       (cons (cons index encoded) result)))))))

  (define (native-call-outcomes call)
    (list
     (outcome-ok
      (smt-is-ctor "NativeOk" call)
      (sym-value-runtime (smt-app "nativeValue" (list call))))
     (outcome-error (smt-is-ctor "NativeError" call))
     (outcome-timeout (smt-is-ctor "NativeTimeout" call))))

  ;; Return #f on any unsupported corner so the caller can atomically retain
  ;; the established bounded/native-recursion backend.
  (define (symbolic-evaluate/closure-converted prefix fuel environment term)
    (and
     (exact-nonnegative-integer? prefix)
     (exact-nonnegative-integer? fuel)
     (guard (condition
             (else
              (when (getenv "PLUTUSS_CLOSURE_DIAGNOSTICS")
                (display "closure-converted fallback: "
                         (current-error-port))
                (display-condition condition (current-error-port))
                (newline (current-error-port)))
              (if (equal? (getenv "PLUTUSS_CLOSURE_DIAGNOSTICS") "raise")
                  (raise condition)
                  #f)))
       (call-with-smt-expression-sharing
        (lambda ()
          (let* ((runtime-environment (encoded-environment environment))
                 ;; Recognition is an optimization only.  An absent plan
                 ;; leaves the original finite program to general closure
                 ;; conversion and call-target analysis.
                 (plan
                  (guard (condition (else #f))
                    (native-recursion-discover term)))
                 (effective-term
                  (if plan (native-recursion-plan-term plan) term))
                 (recursive-bindings
                  (if plan (native-recursion-plan-bindings plan) '()))
                 (context
                  (and runtime-environment
                       (discover-program
                        prefix effective-term recursive-bindings))))
            (and
             context
             ;; Pure first-order builtin terms are already handled more
             ;; compactly by the established evaluator, including exact
             ;; constant folding.  Closure conversion is for programs that
             ;; actually contain higher-order code.
             (or (pair? (closure-context-lambdas context))
                 (pair? (closure-context-delays context))
                 (pair? (closure-context-recursive-entries context)))
             (begin
               (analyze-program-call-targets
                context effective-term environment)
               (when (getenv "PLUTUSS_CLOSURE_DIAGNOSTICS")
                 (fprintf
                  (current-error-port)
                  "closure-converted program: ~a lambdas, ~a delays, ~a builtins, ~a specialized fixpoints\n"
                  (length (closure-context-lambdas context))
                  (length (closure-context-delays context))
                  (length (closure-context-builtins context))
                  (length (closure-context-recursive-entries context)))
                (fprintf
                 (current-error-port)
                 "closure-converted builtins: ~s\n"
                 (map
                  (lambda (entry)
                    (compiler-builtin-name
                    (builtin-entry-descriptor entry)))
                  (closure-context-builtins context)))
                (fprintf
                 (current-error-port)
                 "closure-converted self-application lambda ids: ~s\n"
                 (map code-entry-function-id
                      (filter self-application-lambda-entry?
                              (closure-context-lambdas context)))))
             #t)
             (let* ((_definitions-start
                     (begin
                       (when (getenv "PLUTUSS_CLOSURE_DIAGNOSTICS")
                         (display "closure-converted: compiling definitions\n"
                                  (current-error-port)))
                       #t))
                    ;; Compiling bodies registers the finite target sets used
                    ;; by their application and force sites.
                    (base-pairs (compile-base-function-pairs context))
                    (_root-start
                     (begin
                       (when (getenv "PLUTUSS_CLOSURE_DIAGNOSTICS")
                         (display "closure-converted: compiling root\n"
                                  (current-error-port)))
                       #t))
                    (result
                     (compile-term
                      context (root-owner context)
                      effective-term runtime-environment fuel))
                    (dispatch-pairs
                     (compile-dispatch-function-pairs context)))
               (let-values
                   (((optimized-pairs optimized-result fused-sccs
                                      fused-members)
                     (fuse-large-recursive-components
                      context (append base-pairs dispatch-pairs) result)))
                 (let ((definitions
                        (function-pairs->recursive-groups optimized-pairs)))
                   (when (getenv "PLUTUSS_CLOSURE_DIAGNOSTICS")
                     (fprintf
                      (current-error-port)
                      "closure-converted: ~a shared dispatchers, ~a definition groups, ~a SCC-fusion functions/~a members\n"
                      (length dispatch-pairs) (length definitions)
                      fused-sccs fused-members))
                   (make-automatic-evaluation
                    (native-call-outcomes optimized-result)
                    definitions #t)))))))))))
)
