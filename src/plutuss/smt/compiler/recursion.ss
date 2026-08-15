;;; Structural discovery of Plutarch-style UPLC fixpoints.
;;;
;;; Discovery runs only after the checked source gate has accepted ordinary
;;; normalized UPLC.  It replaces recognized fixpoint values with private
;;; `rec-ref` nodes consumed by the symbolic evaluator. Unsupported or
;;; ambiguous fixpoints are left untouched and retain ordinary bounded
;;; evaluation; any failure while compiling the selected native set discards
;;; the complete transformed plan and retries the original term.
(library (plutuss smt compiler recursion)
  (export
   native-recursion-binding? native-recursion-binding-id
   native-recursion-binding-kind native-recursion-binding-arity
   native-recursion-binding-capture-count
   native-recursion-binding-body native-recursion-binding-self-style
   native-recursion-binding-depth-cost
   native-recursion-binding-list-specialized?
   native-recursion-binding-list-branches
   native-recursion-binding-result-kind
   native-recursion-plan? native-recursion-plan-term
   native-recursion-plan-bindings
   native-recursion-discover
   native-recursion-ref? native-recursion-ref-id
   native-recursion-ref-arity)
  (import (chezscheme) (plutuss builtins))

  (define (node? term tag length)
    (and (vector? term)
         (= (vector-length term) length)
         (eq? (vector-ref term 0) tag)))

  ;; Binder labels are semantically irrelevant after de Bruijn normalization.
  (define (uplc-alpha=? left right)
    (cond
     ((and (vector? left) (vector? right)
           (> (vector-length left) 0) (> (vector-length right) 0)
           (eq? (vector-ref left 0) (vector-ref right 0)))
      (case (vector-ref left 0)
        ((lam)
         (and (= (vector-length left) 3) (= (vector-length right) 3)
              (uplc-alpha=? (vector-ref left 2) (vector-ref right 2))))
        ((app)
         (and (= (vector-length left) 3) (= (vector-length right) 3)
              (uplc-alpha=? (vector-ref left 1) (vector-ref right 1))
              (uplc-alpha=? (vector-ref left 2) (vector-ref right 2))))
        ((force delay)
         (and (= (vector-length left) 2) (= (vector-length right) 2)
              (uplc-alpha=? (vector-ref left 1) (vector-ref right 1))))
        ((constr)
         (and (= (vector-length left) 3) (= (vector-length right) 3)
              (= (vector-ref left 1) (vector-ref right 1))
              (uplc-alpha-list=? (vector-ref left 2)
                                 (vector-ref right 2))))
        ((case)
         (and (= (vector-length left) 3) (= (vector-length right) 3)
              (uplc-alpha=? (vector-ref left 1) (vector-ref right 1))
              (uplc-alpha-list=? (vector-ref left 2)
                                 (vector-ref right 2))))
        (else (equal? left right))))
     (else (equal? left right))))

  (define (uplc-alpha-list=? left right)
    (cond ((null? left) (null? right))
          ((null? right) #f)
          (else
           (and (uplc-alpha=? (car left) (car right))
                (uplc-alpha-list=? (cdr left) (cdr right))))))

  (define (v index) (immutable-vector 'var index))
  (define (lam body) (immutable-vector 'lam "$rec" body))
  (define (app function argument)
    (immutable-vector 'app function argument))

  ;; pfixHoisted's UPLC Z combinator:
  ;;   \f. (\x. f (\v. x x v)) (\x. f (\v. x x v))
  (define canonical-hoisted-fix
    (let ((half
           (lam
            (app (v 2)
                 (lam (app (app (v 2) (v 2)) (v 1)))))))
      (lam (app half half))))

  ;; pfix's left half: \r. r r
  (define canonical-pfix-left (lam (app (v 1) (v 1))))

  (define (peel-lambdas term)
    (let loop ((current term) (arity 0))
      (if (node? current 'lam 3)
          (loop (vector-ref current 2) (+ arity 1))
          (values arity current))))

  (define-record-type
    (native-recursion-binding make-native-recursion-binding
                              native-recursion-binding?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable id native-recursion-binding-id)
     (immutable kind native-recursion-binding-kind)
     ;; UPLC arguments supplied by callers after the fixed point is built.
     (immutable arity native-recursion-binding-arity)
     ;; De Bruijn positions, nearest first, captured from the environment at
     ;; the fixed-point application. Discovery lambda-lifts these positions
     ;; into leading first-order arguments of the generated SMT function.
     (immutable captures native-recursion-binding-captures)
     (immutable body native-recursion-binding-body)
     ;; `bound` is pfixHoisted's self parameter.  `redex` is pfix/pfixInline's
     ;; r-r seed and is reconstructed by the evaluator.
     (immutable self-style native-recursion-binding-self-style)
     ;; Conservative depth charge for replacing the fixed combinator spine.
     (immutable depth-cost native-recursion-binding-depth-cost)
     ;; A body whose strict outer condition inspects its final argument as a
     ;; list can be split exactly into ValList/DataList SMT variants. Earlier
     ;; arguments (for example a fold accumulator) remain ordinary Val
     ;; parameters. Non-list inputs necessarily error before either branch,
     ;; so this specialization does not rely on source types.
     (immutable list-branches native-recursion-binding-list-branches)
     ;; A small result-shape fixed point removes redundant Val constructor
     ;; tests from recursive consumers.  #f keeps the fully dynamic encoding.
     (immutable result-kind native-recursion-binding-result-kind)))

  (define (native-recursion-binding-capture-count binding)
    (length (native-recursion-binding-captures binding)))

  (define (native-recursion-binding-total-arity binding)
    (+ (native-recursion-binding-capture-count binding)
       (native-recursion-binding-arity binding)))

  (define-record-type
    (native-recursion-plan make-native-recursion-plan native-recursion-plan?)
    (sealed #t)
    (opaque #t)
    (fields
     (immutable term native-recursion-plan-term)
     (immutable bindings native-recursion-plan-bindings)))

  (define (native-recursion-ref id arity)
    (immutable-vector 'rec-ref id arity))
  (define (native-recursion-ref? term)
    (and (vector? term) (= (vector-length term) 3)
         (eq? (vector-ref term 0) 'rec-ref)
         (integer? (vector-ref term 1)) (exact? (vector-ref term 1))
         (>= (vector-ref term 1) 0)
         (integer? (vector-ref term 2)) (exact? (vector-ref term 2))
         (> (vector-ref term 2) 0)))
  (define (native-recursion-ref-id term) (vector-ref term 1))
  (define (native-recursion-ref-arity term) (vector-ref term 2))

  ;; Verify that a lambda-lifted body refers only to its self value, lifted
  ;; first-order captures, ordinary arguments, and binders introduced inside
  ;; the body. Higher-order captures are handled separately: closed forced
  ;; builtin aliases and already discovered native recursion references are
  ;; inlined, while other function-valued captures make discovery
  ;; conservatively fall back to bounded evaluation.
  (define (body-closed-over-locals? body local-count)
    (define (walk term nested)
      (and (vector? term) (> (vector-length term) 0)
           (case (vector-ref term 0)
             ((var)
              (and (= (vector-length term) 2)
                   (integer? (vector-ref term 1))
                   (> (vector-ref term 1) 0)
                   (<= (vector-ref term 1) (+ local-count nested))))
             ((con builtin uerror rec-ref) #t)
             ((lam)
              (and (= (vector-length term) 3)
                   (walk (vector-ref term 2) (+ nested 1))))
             ((delay force)
              (and (= (vector-length term) 2)
                   (walk (vector-ref term 1) nested)))
             ((app)
              (and (= (vector-length term) 3)
                   (walk (vector-ref term 1) nested)
                   (walk (vector-ref term 2) nested)))
             ((constr)
              (and (= (vector-length term) 3)
                   (list? (vector-ref term 2))
                   (for-all (lambda (field) (walk field nested))
                            (vector-ref term 2))))
             ((case)
              (and (= (vector-length term) 3)
                   (walk (vector-ref term 1) nested)
                   (list? (vector-ref term 2))
                   (for-all (lambda (alternative)
                              (walk alternative nested))
                            (vector-ref term 2))))
             (else #f))))
    (walk body 0))

  ;; Return the distinct outer-environment positions referenced by BODY.  The
  ;; body is observed after SELF and USER-ARITY argument lambdas have been
  ;; peeled, so position 1 denotes the environment immediately outside the
  ;; fixed-point functional.
  (define (body-outer-captures body user-arity)
    (let ((captures '()))
      (define (record! position)
        (unless (member position captures)
          (set! captures (cons position captures))))
      (define (walk term nested)
        (case (vector-ref term 0)
          ((var)
           (let ((index (vector-ref term 1)))
             (when (> index (+ user-arity 1 nested))
               (record! (- index user-arity 1 nested)))))
          ((con builtin uerror rec-ref) (void))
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
          (else
           (assertion-violation 'body-outer-captures
                                "invalid normalized UPLC node" term))))
      (walk body 0)
      (list-sort < captures)))

  ;; A captured value that is applied (or forced) cannot be represented by the
  ;; first-order SMT Val datatype.  Such a generic higher-order fixed point is
  ;; left for bounded evaluation.  Discovery may still encounter a statically
  ;; specialized copy at a call site, where lambda alias inlining removes the
  ;; function-valued capture and leaves only first-order free variables.
  (define (capture-used-higher-order? body user-arity position)
    (define found? #f)
    (define (target? term nested)
      (and (node? term 'var 2)
           (= (vector-ref term 1)
              (+ user-arity 1 position nested))))
    (define (walk term nested function-position?)
      (unless found?
        (case (vector-ref term 0)
          ((var)
           (when (and function-position? (target? term nested))
             (set! found? #t)))
          ((lam) (walk (vector-ref term 2) (+ nested 1) #f))
          ((delay) (walk (vector-ref term 1) nested #f))
          ((force) (walk (vector-ref term 1) nested #t))
          ((app)
           (walk (vector-ref term 1) nested #t)
           (walk (vector-ref term 2) nested #f))
          ((constr)
           (for-each (lambda (field) (walk field nested #f))
                     (vector-ref term 2)))
          ((case)
           (walk (vector-ref term 1) nested #f)
           (for-each (lambda (alternative)
                       (walk alternative nested #f))
                     (vector-ref term 2)))
          (else (void)))))
    (walk body 0 #f)
    found?)

  (define (captures-first-order? body user-arity captures)
    (not (exists
          (lambda (position)
            (capture-used-higher-order? body user-arity position))
          captures)))

  (define (capture-argument-index captures user-arity position)
    (let loop ((remaining captures) (index 1))
      (cond
       ((null? remaining)
        (assertion-violation 'capture-argument-index
                             "missing captured position" position captures))
       ((= (car remaining) position)
        ;; Captures are applied before ordinary arguments. The evaluator puts
        ;; all arguments into a reversed de Bruijn environment, so the first
        ;; capture is farthest from the ordinary arguments.
        (+ user-arity (- (length captures) index) 1))
       (else (loop (cdr remaining) (+ index 1))))))

  ;; Lambda-lift the free variables in a recursive body.  The generated
  ;; environment is: reversed ordinary args, reversed captures, SELF.
  (define (lambda-lift-captures body user-arity captures)
    (let ((capture-count (length captures))
          (total-arity (+ user-arity (length captures))))
      (define (walk term nested)
        (case (vector-ref term 0)
          ((var)
           (let* ((index (vector-ref term 1))
                  (base (- index nested)))
             (cond
              ;; A binder introduced inside BODY.
              ((<= base 0) term)
              ;; An ordinary recursive-function argument.
              ((<= base user-arity) term)
              ;; SELF moves outward past every lifted capture.
              ((= base (+ user-arity 1))
               (immutable-vector 'var (+ nested total-arity 1)))
              (else
               (let ((position (- base user-arity 1)))
                 (immutable-vector
                  'var
                  (+ nested
                     (capture-argument-index
                      captures user-arity position))))))))
          ((lam)
           (immutable-vector
            'lam (vector-ref term 1)
            (walk (vector-ref term 2) (+ nested 1))))
          ((delay force)
           (immutable-vector (vector-ref term 0)
                             (walk (vector-ref term 1) nested)))
          ((app)
           (immutable-vector
            'app
            (walk (vector-ref term 1) nested)
            (walk (vector-ref term 2) nested)))
          ((constr)
           (immutable-vector
            'constr (vector-ref term 1)
            (map (lambda (field) (walk field nested))
                 (vector-ref term 2))))
          ((case)
           (immutable-vector
            'case (walk (vector-ref term 1) nested)
            (map (lambda (alternative) (walk alternative nested))
                 (vector-ref term 2))))
          (else term)))
      (let ((lifted (walk body 0)))
        (unless (body-closed-over-locals? lifted (+ total-arity 1))
          (assertion-violation 'lambda-lift-captures
                               "capture lifting left a free variable"))
        lifted)))

  ;; For pfix/pfixInline, the r binder may occur only as the exact head r r of
  ;; a saturated recursive application.  This avoids treating an arbitrary
  ;; self-application as a compiler-known recursive function.
  (define (redex-self-uses-safe? body arity)
    (define (self-var? term nested)
      (and (node? term 'var 2)
           (= (vector-ref term 1) (+ arity nested 1))))
    (define (self-redex? term nested)
      (and (node? term 'app 3)
           (self-var? (vector-ref term 1) nested)
           (self-var? (vector-ref term 2) nested)))
    (define (walk term nested parent-is-redex?)
      (and (vector? term) (> (vector-length term) 0)
           (cond
            ((self-var? term nested) parent-is-redex?)
            ((self-redex? term nested)
             ;; Both children are deliberately consumed as one recognized
             ;; seed; do not reject their individual self variables.
             #t)
            (else
             (case (vector-ref term 0)
               ((var con builtin uerror rec-ref) #t)
               ((lam) (walk (vector-ref term 2) (+ nested 1) #f))
               ((delay force) (walk (vector-ref term 1) nested #f))
               ((app)
                (and (walk (vector-ref term 1) nested #f)
                     (walk (vector-ref term 2) nested #f)))
               ((constr)
                (for-all (lambda (field) (walk field nested #f))
                         (vector-ref term 2)))
               ((case)
                (and (walk (vector-ref term 1) nested #f)
                     (for-all (lambda (alternative)
                                (walk alternative nested #f))
                              (vector-ref term 2))))
               (else #f))))))
    (walk body 0 #f))

  (define (shift-free-variables term amount cutoff)
    (case (vector-ref term 0)
      ((var)
       (immutable-vector
        'var
        (let ((index (vector-ref term 1)))
          (if (> index cutoff) (+ index amount) index))))
      ((lam)
       (immutable-vector
        'lam (vector-ref term 1)
        (shift-free-variables
         (vector-ref term 2) amount (+ cutoff 1))))
      ((delay force)
       (immutable-vector
        (vector-ref term 0)
        (shift-free-variables (vector-ref term 1) amount cutoff)))
      ((app)
       (immutable-vector
        'app
        (shift-free-variables (vector-ref term 1) amount cutoff)
        (shift-free-variables (vector-ref term 2) amount cutoff)))
      ((constr)
       (immutable-vector
        'constr (vector-ref term 1)
        (map (lambda (field)
               (shift-free-variables field amount cutoff))
             (vector-ref term 2))))
      ((case)
       (immutable-vector
        'case
        (shift-free-variables (vector-ref term 1) amount cutoff)
        (map (lambda (alternative)
               (shift-free-variables alternative amount cutoff))
             (vector-ref term 2))))
      (else term)))

  ;; Native SMT parameters are first-order.  Final UPLC nevertheless often
  ;; puts a fixed point under an administrative lambda and has the recursive
  ;; body capture that lambda's function-valued argument.  A lambda is already
  ;; a CEK value, so specializing its syntax into the recursive body preserves
  ;; call-by-value behavior.  Any free variables of the lambda remain visible
  ;; to ordinary capture analysis and are lambda-lifted as first-order SMT
  ;; parameters.
  ;;
  ;; Closed, fully-forced builtin aliases and compiler-created native
  ;; recursion values use the same path. DISTANCE is the number of binders
  ;; between the alias's defining environment and its use.
  (define (static-alias-term alias distance)
    (and
     (vector? alias)
     (or (= (vector-length alias) 2)
         (= (vector-length alias) 3))
     (case (vector-ref alias 0)
       ((static-builtin) (vector-ref alias 1))
       ((static-lambda)
        (shift-free-variables
         (vector-ref alias 1)
         (+ distance
            (if (= (vector-length alias) 3)
                (vector-ref alias 2)
                0))
         0))
       ((static-native-recursion)
        (shift-free-variables
         (vector-ref alias 1)
         (+ distance
            (if (= (vector-length alias) 3)
                (vector-ref alias 2)
                0))
         0))
       (else #f))))

  (define (inline-static-outer-references term aliases)
    (define (walk current locals active-aliases)
      (case (vector-ref current 0)
        ((var)
         (let ((index (vector-ref current 1)))
           (if (> index locals)
               (let* ((alias (alias-ref aliases (- index locals)))
                      (replacement
                       (and (not (memq alias active-aliases))
                            (static-alias-term alias index))))
                 (if replacement
                     (walk replacement locals
                           (cons alias active-aliases))
                     current))
               current)))
        ((lam)
         (immutable-vector
          'lam (vector-ref current 1)
          (walk (vector-ref current 2) (+ locals 1) active-aliases)))
        ((delay force)
         (immutable-vector (vector-ref current 0)
                           (walk (vector-ref current 1) locals
                                 active-aliases)))
        ((app)
         (immutable-vector
          'app
          (walk (vector-ref current 1) locals active-aliases)
          (walk (vector-ref current 2) locals active-aliases)))
        ((constr)
         (immutable-vector
          'constr (vector-ref current 1)
          (map (lambda (field)
                 (walk field locals active-aliases))
               (vector-ref current 2))))
        ((case)
         (immutable-vector
          'case
          (walk (vector-ref current 1) locals active-aliases)
          (map (lambda (alternative)
                 (walk alternative locals active-aliases))
               (vector-ref current 2))))
        (else current)))
    (walk term 0 '()))

  ;; Eliminate a constructor case only when every constructor field is already
  ;; a syntactic CEK value.  This is the administrative pattern emitted by
  ;; Plutarch to carry local functions through control flow.  Selecting the
  ;; known branch avoids materializing mutually exclusive closures in the
  ;; symbolic evaluator.  The returned cost is charged conservatively at each
  ;; recursive entry, preserving the public finite-fuel boundary.
  (define (simplify-static-constructor-cases term)
    ;; Final UPLC commonly encodes a local recursive functional as
    ;;
    ;;   (\functional. ... ((\r. r r) functional) ...) (\self. ...)
    ;;
    ;; The argument is already a CEK value, so substituting it cannot suppress
    ;; an error.  Exposing it here lets the ordinary pfix recognizer see the
    ;; nested fixed point during the subsequent discovery walk.  The returned
    ;; simplification cost below conservatively pays for the removed lambda
    ;; evaluation and application at every enclosing recursive entry.
    (define (beta-substitute-value body argument)
      (define (walk current nested)
        (case (vector-ref current 0)
          ((var)
           (let ((index (vector-ref current 1))
                 (target (+ nested 1)))
             (cond
              ((= index target)
               (shift-free-variables argument nested 0))
              ((> index target)
               (immutable-vector 'var (- index 1)))
              (else current))))
          ((lam)
           (immutable-vector
            'lam (vector-ref current 1)
            (walk (vector-ref current 2) (+ nested 1))))
          ((delay force)
           (immutable-vector
            (vector-ref current 0)
            (walk (vector-ref current 1) nested)))
          ((app)
           (immutable-vector
            'app
            (walk (vector-ref current 1) nested)
            (walk (vector-ref current 2) nested)))
          ((constr)
           (immutable-vector
            'constr (vector-ref current 1)
            (map (lambda (field) (walk field nested))
                 (vector-ref current 2))))
          ((case)
           (immutable-vector
            'case
            (walk (vector-ref current 1) nested)
            (map (lambda (alternative) (walk alternative nested))
                 (vector-ref current 2))))
          (else current)))
      (walk body 0))

    (define (syntactic-cek-value? current)
      (memq (vector-ref current 0) '(var con builtin lam delay)))

    ;; Administrative lets use their binder once.  Requiring that shape is
    ;; important: reducing the duplicated binder in a Z/fix combinator would
    ;; unfold recursion during discovery, recreating the expansion this pass
    ;; exists to eliminate.
    (define (single-binder-use? body)
      (let ((uses 0))
        (define (walk current nested)
          (when (< uses 2)
            (case (vector-ref current 0)
              ((var)
               (when (= (vector-ref current 1) (+ nested 1))
                 (set! uses (+ uses 1))))
              ((lam) (walk (vector-ref current 2) (+ nested 1)))
              ((delay force) (walk (vector-ref current 1) nested))
              ((app)
               (walk (vector-ref current 1) nested)
               (walk (vector-ref current 2) nested))
              ((constr)
               (for-each (lambda (field) (walk field nested))
                         (vector-ref current 2)))
              ((case)
               (walk (vector-ref current 1) nested)
               (for-each (lambda (alternative)
                           (walk alternative nested))
                         (vector-ref current 2)))
              (else (void)))))
        (walk body 0)
        (= uses 1)))

    ;; Preserve constructor-field evaluation order exactly.  Each field is
    ;; bound by a CBV lambda before the selected alternative is evaluated, then
    ;; the alternative receives the stored fields in source order.
    (define (bind-constructor-fields alternative fields)
      (let* ((count (length fields))
             (body
              (fold-left
               app
               (shift-free-variables alternative count 0)
               (let loop ((index count) (variables '()))
                 (if (= index 0) variables
                     (loop (- index 1)
                           (append variables (list (v index)))))))))
        (let loop ((index count) (result body))
          (if (= index 0) result
              (loop
               (- index 1)
               (app
                (lam result)
                (shift-free-variables
                 (list-ref fields (- index 1)) (- index 1) 0)))))))
    (define (walk current)
      (case (vector-ref current 0)
        ((lam)
         (let-values (((body cost) (walk (vector-ref current 2))))
           (values
            (immutable-vector 'lam (vector-ref current 1) body) cost)))
        ((delay force)
         (let-values (((body cost) (walk (vector-ref current 1))))
           (values (immutable-vector (vector-ref current 0) body) cost)))
        ((app)
         (let-values (((function function-cost) (walk (vector-ref current 1)))
                      ((argument argument-cost) (walk (vector-ref current 2))))
           (if (and (node? function 'lam 3)
                    (syntactic-cek-value? argument)
                    (single-binder-use? (vector-ref function 2)))
               (let-values
                   (((reduced reduced-cost)
                     (walk
                      (beta-substitute-value
                       (vector-ref function 2) argument))))
                 (values reduced
                         (+ function-cost argument-cost reduced-cost 4)))
               (values (immutable-vector 'app function argument)
                       (+ function-cost argument-cost)))))
        ((constr)
         (let loop ((remaining (vector-ref current 2))
                    (fields '()) (cost 0))
           (if (null? remaining)
               (values
                (immutable-vector 'constr (vector-ref current 1)
                                  (reverse fields))
                cost)
               (let-values (((field field-cost) (walk (car remaining))))
                 (loop (cdr remaining) (cons field fields)
                       (+ cost field-cost))))))
        ((case)
         (let-values (((scrutinee scrutinee-cost)
                       (walk (vector-ref current 1))))
           (let loop ((remaining (vector-ref current 2))
                      (alternatives '()) (alternative-cost 0))
             (if (null? remaining)
                 (let* ((alternatives (reverse alternatives))
                        (known?
                         (and (node? scrutinee 'constr 3)
                              (exact? (vector-ref scrutinee 1))
                              (>= (vector-ref scrutinee 1) 0)
                              (< (vector-ref scrutinee 1)
                                 (length alternatives)))))
                   (if known?
                       (let-values
                           (((selected selected-cost)
                             (walk
                              (bind-constructor-fields
                               (list-ref alternatives
                                         (vector-ref scrutinee 1))
                               (vector-ref scrutinee 2)))))
                         (values
                          selected
                          ;; Eight CEK layers per eliminated administrative
                          ;; case plus any newly exposed beta reductions is an
                          ;; intentional over-approximation.
                          (+ scrutinee-cost alternative-cost
                             selected-cost 8)))
                       (values (immutable-vector 'case scrutinee alternatives)
                               (+ scrutinee-cost alternative-cost))))
                 (let-values (((alternative cost) (walk (car remaining))))
                   (loop (cdr remaining) (cons alternative alternatives)
                         (+ alternative-cost cost)))))))
        (else (values current 0))))
    (walk term))

  (define (binding-from-functional id kind functional aliases)
    (let ((functional
           (inline-static-outer-references functional aliases)))
      (and (node? functional 'lam 3)
           (let-values (((arity body)
                         (peel-lambdas (vector-ref functional 2))))
           (and (> arity 0)
                (let* ((captures (body-outer-captures body arity))
                       (lifted (lambda-lift-captures body arity captures))
                       (total-arity (+ arity (length captures))))
                  (and
                   (captures-first-order? body arity captures)
                   (let-values (((simplified simplification-cost)
                                 (simplify-static-constructor-cases lifted)))
                     (make-native-recursion-binding
                      id kind arity captures simplified 'bound
                      (+ 16 simplification-cost)
                      (list-recursion-shape simplified arity)
                      (binding-result-kind simplified total-arity))))))))))

  (define (binding-from-redex-lambda id kind redex-lambda aliases)
    (let ((redex-lambda
           (inline-static-outer-references redex-lambda aliases)))
      (and (node? redex-lambda 'lam 3)
           (let-values (((arity body)
                         (peel-lambdas (vector-ref redex-lambda 2))))
           (and (> arity 0)
                (redex-self-uses-safe? body arity)
                (let* ((captures (body-outer-captures body arity))
                       (lifted (lambda-lift-captures body arity captures))
                       (total-arity (+ arity (length captures))))
                  (and
                   (captures-first-order? body arity captures)
                   (let-values (((simplified simplification-cost)
                                 (simplify-static-constructor-cases lifted)))
                     (make-native-recursion-binding
                      id kind arity captures simplified 'redex
                      (+ 16 simplification-cost)
                      (list-recursion-shape simplified arity)
                      (binding-result-kind simplified total-arity))))))))))

  (define (alias-ref aliases index)
    (and (> index 0) (<= index (length aliases))
         (list-ref aliases (- index 1))))

  (define (builtin-name builtin)
    (cond ((bdesc? builtin) (bdesc-name builtin))
          ((symbol? builtin) (symbol->string builtin))
          ((string? builtin) builtin)
          (else #f)))

  (define (forced-builtin-name term)
    (let peel ((current term))
      (cond
       ((node? current 'force 2) (peel (vector-ref current 1)))
       ((node? current 'builtin 2) (builtin-name (vector-ref current 1)))
       (else #f))))

  (define (forced-builtin? term expected-name)
    (let ((name (forced-builtin-name term)))
      (and name (string=? name expected-name))))

  (define (closed-forced-builtin-value? term)
    (let peel ((current term) (forces 0))
      (cond
       ((node? current 'force 2)
        (peel (vector-ref current 1) (+ forces 1)))
       ((node? current 'builtin 2)
        (let ((builtin (vector-ref current 1)))
          (and (bdesc? builtin)
               (= forces (bdesc-forces builtin)))))
       (else #f))))

  ;; A partially applied private recursion reference is a compiler-known
  ;; function value. Discovery has already lambda-lifted its first-order
  ;; captures and all generated definitions live in one define-funs-rec group,
  ;; so another recursive helper may call it directly without encoding a
  ;; higher-order closure in SMT Val.
  (define (native-recursion-function-value? term)
    (let* ((spine (application-spine term))
           (head (car spine))
           (arguments (cdr spine)))
      (and (native-recursion-ref? head)
           (< (length arguments) (native-recursion-ref-arity head)))))

  (define (application-spine term)
    (let loop ((current term) (arguments '()))
      (if (node? current 'app 3)
          (loop (vector-ref current 1)
                (cons (vector-ref current 2) arguments))
          (cons current arguments))))

  ;; PlutusTx commonly fuses the initial recursive call into pfix's left half:
  ;;
  ;;   (\r. r r initial-arg ...) functional
  ;;
  ;; This is the CBV-equivalent administrative form of:
  ;;
  ;;   ((\r. r r) functional) initial-arg ...
  ;;
  ;; Return the initial arguments with the seed lambda's binder removed.  A
  ;; reference to that binder anywhere except the exact `r r` head rejects the
  ;; shape, so this cannot reinterpret an arbitrary self-application.
  (define (fused-pfix-initial-arguments term)
    (define (remove-seed-binder root)
      (let ((valid? #t))
        (define (walk current nested)
          (case (vector-ref current 0)
            ((var)
             (let ((index (vector-ref current 1))
                   (target (+ nested 1)))
               (cond
                ((= index target)
                 (set! valid? #f)
                 current)
                ((> index target)
                 (immutable-vector 'var (- index 1)))
                (else current))))
            ((lam)
             (immutable-vector
              'lam (vector-ref current 1)
              (walk (vector-ref current 2) (+ nested 1))))
            ((delay force)
             (immutable-vector
              (vector-ref current 0)
              (walk (vector-ref current 1) nested)))
            ((app)
             (immutable-vector
              'app
              (walk (vector-ref current 1) nested)
              (walk (vector-ref current 2) nested)))
            ((constr)
             (immutable-vector
              'constr (vector-ref current 1)
              (map (lambda (field) (walk field nested))
                   (vector-ref current 2))))
            ((case)
             (immutable-vector
              'case
              (walk (vector-ref current 1) nested)
              (map (lambda (alternative) (walk alternative nested))
                   (vector-ref current 2))))
            (else current)))
        (let ((result (walk root 0)))
          (and valid? result))))
    (and
     (node? term 'app 3)
     (let ((seed (vector-ref term 1)))
       (and
        (node? seed 'lam 3)
        (let* ((spine (application-spine (vector-ref seed 2)))
               (head (car spine))
               (arguments (cdr spine)))
          (and
           (node? head 'var 2)
           (= (vector-ref head 1) 1)
           (pair? arguments)
           (node? (car arguments) 'var 2)
           (= (vector-ref (car arguments) 1) 1)
           (pair? (cdr arguments))
           (let ((lifted (map remove-seed-binder (cdr arguments))))
             (and (for-all values lifted) lifted))))))))

  (define (strict-null-list-branches body arity)
    (and
     (> arity 0)
     (node? body 'force 2)
     (let* ((spine (application-spine (vector-ref body 1)))
            (head (car spine))
            (arguments (cdr spine)))
       (and (forced-builtin? head "ifThenElse")
            (= (length arguments) 3)
            (let* ((condition-spine (application-spine (car arguments)))
                   (condition-head (car condition-spine))
                   (condition-arguments (cdr condition-spine)))
              (and (forced-builtin? condition-head "nullList")
                   (= (length condition-arguments) 1)
                   (node? (car condition-arguments) 'var 2)
                   (= (vector-ref (car condition-arguments) 1) 1)
                   (node? (cadr arguments) 'delay 2)
                   (node? (caddr arguments) 'delay 2)
                   (cons (vector-ref (cadr arguments) 1)
                         (vector-ref (caddr arguments) 1))))))))

  ;; PlutusTx emits the same strict list split through chooseList rather than
  ;; nullList/ifThenElse:
  ;;
  ;;   force (chooseList xs (delay nil-branch) (delay cons-branch))
  ;;
  ;; chooseList is polymorphic and does not pass head/tail to the selected
  ;; branch; generated cons branches use headList/tailList on XS directly.
  (define (strict-choose-list-branches body arity)
    (and
     (> arity 0)
     (node? body 'force 2)
     (let* ((spine (application-spine (vector-ref body 1)))
            (head (car spine))
            (arguments (cdr spine)))
       (and
        (forced-builtin? head "chooseList")
        (= (length arguments) 3)
        (node? (car arguments) 'var 2)
        (= (vector-ref (car arguments) 1) 1)
        (node? (cadr arguments) 'delay 2)
        (node? (caddr arguments) 'delay 2)
        (cons (vector-ref (cadr arguments) 1)
              (vector-ref (caddr arguments) 1))))))

  ;; Final UPLC commonly compiles a recursive list match directly as
  ;;
  ;;   case xs (\head. \tail. cons-branch) nil-branch
  ;;
  ;; rather than through nullList/ifThenElse.  The body shape alone is also
  ;; valid for other case-able constants, so this marker is deliberately only
  ;; a conditional specialization: the evaluator uses it when every observed
  ;; call supplies a statically typed list and aborts native lowering (falling
  ;; back atomically) for a dynamic or non-list call.
  (define (direct-list-case? body arity)
    (and (> arity 0)
         (node? body 'case 3)
         (node? (vector-ref body 1) 'var 2)
         (= (vector-ref (vector-ref body 1) 1) 1)
         (let ((alternatives (vector-ref body 2)))
           (and (list? alternatives)
                ;; A genuine list match has a two-argument cons branch.  This
                ;; excludes constructor/boolean cases that happen to have one
                ;; or two alternatives.
                (pair? alternatives)
                (node? (car alternatives) 'lam 3)
                (node? (vector-ref (car alternatives) 2) 'lam 3)
                (or (= (length alternatives) 1)
                    (= (length alternatives) 2))))))

  ;; A direct list match whose cons head is immediately eliminated as a
  ;; two-field pair is the shape emitted for Map.toList/unMapData traversals.
  ;; Selecting the DataPairList variant is conditional: if a call site later
  ;; supplies another list representation, native lowering aborts atomically
  ;; and the original bounded evaluator remains the semantic fallback.
  (define (direct-pair-data-list-case? body arity)
    (and (direct-list-case? body arity)
         (let* ((cons-alternative (car (vector-ref body 2)))
                (after-head (vector-ref cons-alternative 2))
                (after-tail (vector-ref after-head 2)))
           (and (node? after-tail 'case 3)
                (node? (vector-ref after-tail 1) 'var 2)
                (= (vector-ref (vector-ref after-tail 1) 1) 2)
                (= (length (vector-ref after-tail 2)) 1)
                (let ((pair-alternative
                       (car (vector-ref after-tail 2))))
                  (and (node? pair-alternative 'lam 3)
                       (node? (vector-ref pair-alternative 2) 'lam 3)))))))

  (define (case-second-argument-list-shape? body arity)
    (and (> arity 0)
         (node? body 'case 3)
         (node? (vector-ref body 1) 'var 2)
         (= (vector-ref (vector-ref body 1) 1) 1)
         (let ((alternatives (vector-ref body 2)))
           (and (= (length alternatives) 1)
                (node? (car alternatives) 'lam 3)
                (node? (vector-ref (car alternatives) 2) 'lam 3)
                (let ((nested
                       (vector-ref (vector-ref (car alternatives) 2) 2)))
                  (and (node? nested 'case 3)
                       (node? (vector-ref nested 1) 'var 2)
                       (= (vector-ref (vector-ref nested 1) 1) 1)
                       (or (= (length (vector-ref nested 2)) 1)
                           (= (length (vector-ref nested 2)) 2))))))))

  (define (list-recursion-shape body arity)
    (or (strict-null-list-branches body arity)
        (strict-choose-list-branches body arity)
        (and (direct-pair-data-list-case? body arity)
             'direct-pair-data-list-case)
        (and (direct-list-case? body arity) 'direct-list-case)
        (and (case-second-argument-list-shape? body arity)
             'pair-second-list-case)))

  (define (native-recursion-binding-list-specialized? binding)
    (and (native-recursion-binding-list-branches binding) #t))

  (define (constant-result-kind constant)
    (cond
     ((and (vector? constant) (> (vector-length constant) 0))
      (case (vector-ref constant 0)
        ((integer) 'integer)
        ((bool) 'bool)
        (else #f)))
     ((pair? constant)
      (case (car constant)
        ((integer) 'integer)
        ((bool) 'bool)
        (else #f)))
     (else #f)))

  (define integer-result-builtins
    '("addInteger" "subtractInteger" "multiplyInteger" "divideInteger"
      "quotientInteger" "remainderInteger" "modInteger"
      "lengthOfByteString" "indexByteString" "byteStringToInteger"
      "countSetBits" "findFirstSetBit" "lengthOfArray"))
  (define boolean-result-builtins
    '("equalsInteger" "lessThanInteger" "lessThanEqualsInteger"
      "equalsByteString" "lessThanByteString" "lessThanEqualsByteString"
      "equalsString" "nullList" "equalsData" "readBit"))
  (define value-result-builtins
    '("insertCoin" "unionValue" "unValueData"))

  (define (unify-result-kinds kinds)
    (let ((concrete (filter (lambda (kind) (and kind (not (eq? kind 'self))))
                            kinds)))
      (and (pair? concrete)
           (for-all (lambda (kind) (eq? kind (car concrete)))
                    (cdr concrete))
           (car concrete))))

  (define (binding-result-kind body arity)
    (define (contains-value-producer? term)
      (let ((name (and (node? term 'app 3)
                       (forced-builtin-name
                        (car (application-spine term))))))
        (or (and name (member name value-result-builtins))
            (case (vector-ref term 0)
              ((lam) (contains-value-producer? (vector-ref term 2)))
              ((delay force)
               (contains-value-producer? (vector-ref term 1)))
              ((app)
               (or (contains-value-producer? (vector-ref term 1))
                   (contains-value-producer? (vector-ref term 2))))
              ((constr)
               (exists contains-value-producer? (vector-ref term 2)))
              ((case)
               (or (contains-value-producer? (vector-ref term 1))
                   (exists contains-value-producer?
                           (vector-ref term 2))))
              (else #f)))))
    (define (self-variable? term nested)
      (and (node? term 'var 2)
           (= (vector-ref term 1) (+ arity nested 1))))
    (define (infer term nested)
      (cond
       ((node? term 'con 2)
        (constant-result-kind (vector-ref term 1)))
       ((node? term 'delay 2) (infer (vector-ref term 1) nested))
       ((node? term 'force 2) (infer (vector-ref term 1) nested))
       ((node? term 'case 3)
        ;; A UPLC case applies the selected alternative to all constructor
        ;; fields.  Final UPLC represents those field binders as a lambda
        ;; prefix, so inspect beneath that prefix when determining the result
        ;; carried by the recursive SMT function.
        (unify-result-kinds
         (map
          (lambda (alternative)
            (let peel ((current alternative) (depth nested))
              (if (node? current 'lam 3)
                  (peel (vector-ref current 2) (+ depth 1))
                  (infer current depth))))
          (vector-ref term 2))))
       ((node? term 'app 3)
        (let* ((spine (application-spine term))
               (head (car spine))
               (arguments (cdr spine)))
          (cond
           ((self-variable? head nested) 'self)
           ((node? head 'lam 3)
            (infer (vector-ref head 2) (+ nested 1)))
           (else
            (let ((name (forced-builtin-name head)))
              (cond
               ((and name (member name integer-result-builtins)) 'integer)
               ((and name (member name boolean-result-builtins)) 'bool)
               ((and name (member name value-result-builtins)) 'value)
               ((and name (string=? name "ifThenElse")
                     (= (length arguments) 3))
                (unify-result-kinds
                 (list (infer (cadr arguments) nested)
                       (infer (caddr arguments) nested))))
               (else #f)))))))
       (else #f)))
    (or (infer body 0)
        ;; Accumulator-style Value folds commonly have only two syntactic
        ;; terminal shapes: the unchanged accumulator and a recursive call.
        ;; Neither carries a literal type, but an intervening Value producer
        ;; identifies the invariant. Definition compilation validates every
        ;; successful outcome against this hint before it is accepted.
        (and (contains-value-producer? body) 'value)))

  (define (extract-binding term aliases id)
    ;; Large higher-order bodies can still create a cross-product of symbolic
    ;; outcomes while their recursive definition is inferred.  Select the
    ;; small, first-order fixpoints automatically and leave larger candidates
    ;; on the existing bounded path; this gives one safe hybrid compilation.
    ;; Call-site specialization can inline a predicate closure into a strict
    ;; list scan.  Such specialized bodies remain small enough to compile
    ;; structurally, but can exceed the older generic-helper cutoff.
    ;; Closure conversion emits each accepted body once, so the old 512-node
    ;; guard against outcome-tree expansion is unnecessarily restrictive for
    ;; this backend.  Retain a generous circuit breaker for pathological input
    ;; while allowing production Plutarch fixed points to be recognized.
    (define native-body-node-limit 4096)
    (define (body-node-count root)
      (define (walk current)
        (+ 1
           (case (vector-ref current 0)
             ((lam) (walk (vector-ref current 2)))
             ((delay force) (walk (vector-ref current 1)))
             ((app) (+ (walk (vector-ref current 1))
                       (walk (vector-ref current 2))))
             ((constr) (apply + (map walk (vector-ref current 2))))
             ((case) (+ (walk (vector-ref current 1))
                        (apply + (map walk (vector-ref current 2)))))
             (else 0))))
      (walk root))
    (define (within-budget binding)
      (and binding
           (<= (body-node-count (native-recursion-binding-body binding))
               native-body-node-limit)
           binding))
    (define (trace-candidate kind binding)
      (when (getenv "PLUTUSS_RECURSION_DIAGNOSTICS")
        (fprintf
         (current-error-port)
         "native recursion candidate kind=~a accepted-before-budget=~s~a\n"
         kind (and binding #t)
         (if binding
             (format " body-nodes=~a"
                     (body-node-count
                      (native-recursion-binding-body binding)))
             "")))
      binding)
    (and (node? term 'app 3)
         (let ((left (vector-ref term 1))
               (right (vector-ref term 2)))
           (cond
            ((uplc-alpha=? left canonical-hoisted-fix)
             (within-budget
              (trace-candidate
               'pfixHoisted
               (binding-from-functional id 'pfixHoisted right aliases))))
            ((uplc-alpha=? left canonical-pfix-left)
             (within-budget
              (trace-candidate
               'pfix
               (binding-from-redex-lambda id 'pfix right aliases))))
            ((and (node? left 'lam 3) (uplc-alpha=? left right))
             (within-budget
              (trace-candidate
               'pfixInline
               (binding-from-redex-lambda id 'pfixInline left aliases))))
            ((and (node? left 'var 2)
                  (eq? (alias-ref aliases (vector-ref left 1))
                       'hoisted-fix))
             (within-budget
              (trace-candidate
               'pfixHoistedAlias
               (binding-from-functional id 'pfixHoisted right aliases))))
            (else #f)))))

  (define (native-recursion-discover term)
    (let ((next-id 0)
          (reverse-bindings '())
          ;; UPLC terms assembled by the DSL are often DAGs: a let-bound
          ;; Scheme term may be spliced into several predicates without being
          ;; copied.  Walking that representation as a tree can expand a
          ;; compact query exponentially before symbolic evaluation starts.
          ;; The alias environment is part of the key because de Bruijn
          ;; captures at the same source node can mean different values under
          ;; different surrounding lambda applications.
          (walk-cache (make-eq-hashtable)))
      (define (fresh-id)
        (let ((id next-id)) (set! next-id (+ next-id 1)) id))
      (define (record-binding binding)
        (set! reverse-bindings (cons binding reverse-bindings))
        (fold-left
         app
         (native-recursion-ref
          (native-recursion-binding-id binding)
         (native-recursion-binding-total-arity binding))
         (map v (native-recursion-binding-captures binding))))
      (define (binding-with-body binding body)
        (make-native-recursion-binding
         (native-recursion-binding-id binding)
         (native-recursion-binding-kind binding)
         (native-recursion-binding-arity binding)
         (native-recursion-binding-captures binding)
         body
         (native-recursion-binding-self-style binding)
         (native-recursion-binding-depth-cost binding)
         (list-recursion-shape
          body (native-recursion-binding-arity binding))
         (native-recursion-binding-result-kind binding)))
      ;; Final UPLC frequently applies a curried helper in one application
      ;; spine, for example:
      ;;
      ;;   ((\list. \predicate. ...fix...) list-expression) predicate-lambda
      ;;
      ;; Looking through only the inner application enters the helper with an
      ;; unknown predicate and makes the fixed point appear higher-order.  The
      ;; full spine supplies aliases for every lambda without beta-reducing the
      ;; term or changing its evaluation order.
      (define (multi-lambda-application term)
        (and
         (node? term 'app 3)
         (let* ((spine (application-spine term))
                (head (car spine))
                (arguments (cdr spine)))
           (let loop ((function head) (remaining arguments)
                      (names '()) (count 0))
             (cond
              ((null? remaining)
               (and (>= count 2)
                    (vector (reverse names) function arguments)))
              ((node? function 'lam 3)
               (loop (vector-ref function 2) (cdr remaining)
                     (cons (vector-ref function 1) names) (+ count 1)))
              (else #f))))))
      (define (walk-uncached current aliases)
        (let* ((id next-id)
               (fused-arguments
                (fused-pfix-initial-arguments current))
               (fused-candidate
                (and
                 fused-arguments
                 (extract-binding
                  (app canonical-pfix-left (vector-ref current 2))
                  aliases id)))
               (fused-binding fused-candidate)
               (binding
                (or fused-binding
                    (extract-binding current aliases id)))
               (multi-application
                (and (not binding)
                     (multi-lambda-application current))))
          (cond
           (binding
            (fresh-id)
            ;; A recursive body can itself construct another fixed point.
            ;; Discover that body under its lambda-lifted
            ;; first-order environment before recording the outer definition.
            ;; All generated declarations share one define-funs-rec group, so
            ;; references are valid regardless of declaration order.
            (let* ((body-environment-size
                    (+ 1 (native-recursion-binding-total-arity binding)))
                   (body
                    (walk (native-recursion-binding-body binding)
                          (make-list body-environment-size #f))))
              (let ((reference
                     (record-binding
                      (binding-with-body binding body))))
                (if fused-binding
                    (fold-left
                     app reference
                     (map (lambda (argument) (walk argument aliases))
                          fused-arguments))
                    reference))))
           ((not (and (vector? current) (> (vector-length current) 0)))
            current)
           (multi-application
            (let ((names (vector-ref multi-application 0))
                  (body (vector-ref multi-application 1))
                  (arguments (vector-ref multi-application 2)))
              (let loop ((remaining arguments) (index 1)
                         (reverse-arguments '())
                         (argument-aliases '()))
                (if (null? remaining)
                    (let* ((transformed-body
                            (walk body (append argument-aliases aliases)))
                           (transformed-function
                            (fold-right
                             (lambda (name nested)
                               (immutable-vector 'lam name nested))
                             transformed-body names)))
                      (fold-left app transformed-function
                                 (reverse reverse-arguments)))
                    (let* ((raw-argument (car remaining))
                           (raw-lambda? (node? raw-argument 'lam 3))
                           (argument
                            (if raw-lambda?
                                raw-argument
                                (walk raw-argument aliases)))
                           (alias
                            (cond
                             ((closed-forced-builtin-value? argument)
                              (immutable-vector 'static-builtin argument))
                             ((native-recursion-function-value? argument)
                              (immutable-vector
                               'static-native-recursion
                               argument (- index 1)))
                             ((node? argument 'lam 3)
                              (immutable-vector
                               'static-lambda argument (- index 1)))
                             (else #f))))
                      (loop (cdr remaining) (+ index 1)
                            (cons argument reverse-arguments)
                            (cons alias argument-aliases)))))))
           ((node? current 'lam 3)
            (immutable-vector
             'lam (vector-ref current 1)
             (walk (vector-ref current 2) (cons #f aliases))))
           ;; Track the canonical closed hoist through the lambda application
           ;; representation used by final UPLC.
           ((and (node? current 'app 3)
                 (node? (vector-ref current 1) 'lam 3)
                 (uplc-alpha=? (vector-ref current 2)
                               canonical-hoisted-fix))
            (immutable-vector
             'app
             (immutable-vector
              'lam (vector-ref (vector-ref current 1) 1)
              (walk (vector-ref (vector-ref current 1) 2)
                    (cons 'hoisted-fix aliases)))
             (vector-ref current 2)))
           ;; Retain the value bound by a final UPLC lambda application when
           ;; it is a closed, fully-forced builtin or a compiler-created
           ;; native recursion value. If a recursive body later captures it,
           ;; extraction inlines it instead of pretending that an SMT Val
           ;; formal can be applied as a function.
           ((and (node? current 'app 3)
                 (node? (vector-ref current 1) 'lam 3))
            (let* ((raw-argument (vector-ref current 2))
                   ;; Defer walking a lambda value until a statically known
                   ;; call site supplies its arguments.  Discovering a fixed
                   ;; point inside the generic helper here would capture its
                   ;; higher-order formal before specialization can remove it.
                   (raw-lambda-argument? (node? raw-argument 'lam 3))
                   (argument
                    (if raw-lambda-argument?
                        raw-argument
                        (walk raw-argument aliases)))
                   (lambda-argument? (node? argument 'lam 3))
                   (alias
                    (cond
                     ((closed-forced-builtin-value? argument)
                      (immutable-vector 'static-builtin argument))
                     ((native-recursion-function-value? argument)
                      (immutable-vector 'static-native-recursion argument))
                     (lambda-argument?
                      (immutable-vector 'static-lambda argument))
                     (else #f))))
              (immutable-vector
               'app
               (immutable-vector
                'lam (vector-ref (vector-ref current 1) 1)
                (walk (vector-ref (vector-ref current 1) 2)
                      (cons alias aliases)))
               argument)))
           (else
            (case (vector-ref current 0)
              ((delay force)
               (immutable-vector
                (vector-ref current 0)
                (walk (vector-ref current 1) aliases)))
              ((app)
               (immutable-vector
                'app (walk (vector-ref current 1) aliases)
                (walk (vector-ref current 2) aliases)))
              ((constr)
               (immutable-vector
                'constr (vector-ref current 1)
                (map (lambda (field) (walk field aliases))
                     (vector-ref current 2))))
              ((case)
               (immutable-vector
                'case (walk (vector-ref current 1) aliases)
                (map (lambda (alternative) (walk alternative aliases))
                     (vector-ref current 2))))
              (else current))))))
      (define (walk current aliases)
        (let* ((entries (hashtable-ref walk-cache current '()))
               (cached (assq aliases entries)))
          (if cached
              (cdr cached)
              (let ((transformed (walk-uncached current aliases)))
                (hashtable-set!
                 walk-cache current
                 (cons (cons aliases transformed) entries))
                transformed))))
      ;; `let` initializer order is deliberately unspecified in Scheme.  The
      ;; transformed walk records bindings, so sequence it before observing
      ;; the accumulator.
      (let* ((transformed (walk term '()))
             (bindings (reverse reverse-bindings)))
        (and (pair? bindings)
             (make-native-recursion-plan transformed bindings)))))
)
