# Plutuss refinement verifier: design and implementation plan

## Purpose

This document is the contract for the replacement `(plutuss refine)` API. The
old refinement API is deliberately gone. There is no compatibility facade,
global predicate registry, marker-string protocol, raw SMT escape hatch,
legacy compiler fallback, silently inlined “summary” mode, or second UPLC DSL.

The refinement verifier is a client of `(plutuss smt compiler)`. The checked
compiler remains refinement-independent and accepts ordinary validated UPLC.
Predicate bodies, function bodies, clause arguments, exact calls, deployable
terms, and ordinary programs are all built with the existing `(plutuss dsl)`.

The Lean development in Moist is the semantic oracle for the compiler. Scheme
ports executable compiler behavior; it does not pretend to port Lean proofs.

## Release invariants

The implementation must preserve all of these invariants:

1. A satisfying definite public CEK-result observation denotes the
   corresponding actual CEK behavior with the identical decoded value, error,
   or result classification. The internal unresolved-frontier diagnostic is
   deliberately excluded: it is a compiler status, not a CEK result.
2. A universal `verified` result is enabled only when symbolic outcome coverage,
   the conservative unresolved frontier, result-condition complements, and the
   solver-UNSAT boundary together justify the universal conclusion.
3. Any unsupported builtin, malformed UPLC, unresolved symbolic frontier,
   solver `unknown`, solver/process failure, or missing proof coverage fails
   closed. None becomes a theorem.
4. Refinement code cannot inject SMT expressions, declarations, prelude forms,
   tactics, or unchecked solver text.
5. The checked compiled-query capability is sealed and opaque. Reflection and
   caller mutation cannot alter the text consumed by Z3 after validation.
6. A definition that deploys through the ordinary named DSL must have the same
   binding meaning when compiled symbolically. Raw or mixed numeric de Bruijn
   variables are rejected at refinement-descriptor ingress.

The Z3 executable remains an external trusted boundary. The compiler builds a
structural SMT-LIB S-expression tree and validates/renders a sealed snapshot;
the Scheme process bridge trusts Z3's `sat`/`unsat` answer after strict transcript
parsing. A future proof-producing solver path can reduce this trust boundary.

## Current release-gate state

The executable API tracks two independent Lean obligations:

1. production `evalSym` must emit a total and covered
   success/error/unresolved partition for every admitted represented model;
2. every concrete CEK value admitted by each public refinement kind must have
   an admissible SMT declaration assignment satisfying the generated validity
   assumptions.

The first theorem prevents a dropped symbolic path from making a bad-result
query spuriously UNSAT. It is not yet proved for production `evalSym`. The
second prevents an unrepresented CEK input from falling outside the solver's
quantification domain. It is now constructively proved in
`Moist.SMT.UPLC.Soundness.GeneratedInput.representable`, with exact kind guards
covered by `representable_resultKind`, for the primitive/symVal declaration
family emitted here. The checked Scheme boundary enforces the theorem's
distinct-sanitized-name and canonical-declaration premises.

Until outcome coverage is present and audited, an otherwise successful
universal check returns `inconclusive`. Both `soundness-gate` obligations remain
visible, but input representability is discharged and only production outcome
coverage has actual status `proof-unavailable`. Definite non-frontier SAT
violations are still reported as `counterexample` when their observation has a
proved SAT-to-CEK endpoint. An UNSAT input-domain query is likewise not promoted
to `vacuous` yet. No caller-facing flag can bypass the remaining gate.

## Semantic model

### Refinement predicates

A predicate is an ordinary closed UPLC function. For concrete CEK arguments,
membership means evaluation terminates successfully with exactly `Bool true`.

- `Bool false` does not satisfy the predicate.
- Runtime error does not satisfy it.
- Successful non-Boolean output does not satisfy it.
- A symbolic unresolved/fuel frontier does not establish it.

Before a predicate can be used as an assumption, the verifier checks it as a
total Boolean function on its declared first-order kinds. Each use site also
checks the complete applied predicate at its actual assertion fuel. Checking
the predicate and arguments independently is insufficient because the
call-by-value applications themselves consume fuel.

### Function contracts

For inputs `rho`, let `Pre(rho)` mean:

1. every input has its declared kind;
2. every requirement application is total Boolean; and
3. every requirement evaluates to `Bool true`.

For a total function, a counterexample is an input in `Pre` where:

- the body reaches CEK error;
- symbolic execution reaches the conservative unresolved frontier;
- a successful result is outside the declared result kind; or
- the complete postcondition program errors, becomes unresolved, returns a
  non-Boolean, or returns `Bool false`.

The domain is checked independently for satisfiability. An empty `Pre` is
reported as `vacuous`, not `verified`.

### Kinds

The supported refinement kinds are:

```text
integer  bool  bytestring  string  unit  data
list  data-list  pair-data-list  pair  pair-data
array  constructor  any
```

All are recursively first-order CEK values representable by the compiler's SMT
value model. `any` is the complete encodable first-order `Val` universe; it
excludes closures, delays, and partially applied builtins. It can include a
direct G1/G2/ML carrier constant even though the refinement API exposes no
crypto-specific kind and crypto operations remain unsupported. A constructor
containing a closure is not `constructor` and not `any` for refinement purposes.

A negative kind observation is the literal successful-value complement of the
positive observation:

```text
not-kind(k, v) = not (first-order(v) and outer-kind(v) = k)
not-kind(any,v) = not first-order(v)
```

This complement is essential. If nested higher-order values satisfied neither
positive nor negative, a universal result-kind query could miss them.

### Effects

`#:total` is the default and requires every admitted input to return a valid
result.

`#:may-error` permits CEK error but still rejects unresolved execution and a
wrong successful-result kind. It is currently accepted only with an empty
`#:ensures` list. Relational postconditions need a checked success-gated
consumer that evaluates the predicate only for successful source outcomes;
ordinary UPLC application cannot distinguish a permitted source error from a
consumer error. Nonempty partial postconditions are rejected until that
compiler endpoint and its Lean theorem exist.

`#:errors-when (predicate args...)` is an exact Boolean error partition:

- where it is true, the body must have no successful result;
- where it is false, the body must not error and every success must satisfy the
  result contract; and
- the complete error-domain application must be total Boolean under `Pre`.

An empty true partition is valid; `#:errors-when` with an always-false predicate
is simply a total contract.

## Public API

### Imports

```scheme
(import (plutuss dsl)
        (plutuss refine)
        (plutuss smt compiler))
```

The refinement facade intentionally does not reimplement or re-export a second
term language. The aggregate `(plutuss)` facade still re-exports the ordinary
DSL for convenience.

### Predicates

```scheme
(define-refinement (non-zero? (x integer))
  (force
   [[[(force (builtin ifThenElse))
      [(builtin equalsInteger) x (con integer 0)]]
     (delay (con bool #f))]
    (delay (con bool #t))]))
```

An optional predicate fuel is explicit and ordered:

```scheme
(define-refinement (bounded-predicate? (x integer)) #:fuel 400
  ...ordinary UPLC...)
```

The result is a sealed immutable predicate descriptor. Its body is expanded by
the existing `uplc` macro and wrapped in ordinary UPLC lambdas.

### Refined functions

```scheme
(define/refined (safe-divide (x integer) (y integer))
  #:requires ((non-zero? y))
  #:returns (result integer)
  #:ensures ()
  #:total
  [[(builtin divideInteger) x] y])
```

`#:requires`, `#:returns`, and `#:ensures` are mandatory, which keeps malformed
or ambiguous option order out of macro expansion. Empty clause lists are valid.
The effect is optional and defaults to `#:total`.

An explicit per-definition fuel follows an explicit effect:

```scheme
(define/refined (bounded-safe-divide (x integer) (y integer))
  #:requires ((non-zero? y))
  #:returns (result integer)
  #:ensures ()
  #:total
  #:fuel 1200
  [[(builtin divideInteger) x] y])
```

`#:errors-when` accepts `#:fuel` in the same position, after its predicate
clause. The captured fuel belongs to the immutable descriptor; it does not
depend on the verifier used later.

The removed legacy forms—including `define-upred`, `#:where`, `#:may-fail`,
`#:fails-when`, `define/refined-rec`, and `recur`—are not aliases.

### Exact calls and deployment

```scheme
(refined-call safe-divide x y)
(refined-function-term safe-divide)
(refined-apply safe-divide argument-terms)
```

`refined-call` has exactly one meaning: exact ordinary call-by-value UPLC
application. There is no `#:mode`, `#:inline`, or `#:summary`. It lowers
immediately to the callee's deployable UPLC application, including when used
directly in an ordinary `(uplc ...)` program; there is no refinement-only AST
marker to erase later.

`refined-function-term` and `refined-apply` return ordinary named UPLC accepted
by `uplc-eval`, `uplc-run`, the Flat pipeline, and the checked SMT compiler.

### Verification and reports

```scheme
(define verifier (make-refinement-verifier))
(define result (verify-refined safe-divide verifier))
(display-refinement-report result)
(verify-refined! safe-divide verifier)
```

Statuses are:

```text
verified            all required universal proof gates discharged
counterexample      a definite satisfiable semantic violation
vacuous             the input refinement domain is empty
inconclusive        unresolved frontier, Z3 unknown/failure, or proof gap
invalid             compiler rejection or unsupported contract operation
dependency-failed   a predicate dependency was not verified
```

A fuel/frontier witness is `inconclusive`, not automatically an executable CEK
counterexample. A definite non-fuel violation takes diagnostic priority when
both kinds of model exist.

`verified` and `vacuous` are semantic statuses reserved by the API, but the
current fail-closed build cannot produce either while production symbolic
outcome coverage is `proof-unavailable`.

SAT model text is retained as a copied diagnostic string. The current
implementation does not decode arbitrary models or replay them through the
concrete CEK, so reports must not call them replayed executable witnesses.

### Workflow composition

Real contracts split protocol behavior across validators, minting policies,
order handlers, and state transitions. `(plutuss refine)` composes their
existing descriptors without introducing a second contract language:

- `make-refinement-invariant-bundle` gives a nonempty ordered predicate
  inventory a name;
- `compose-refinement-invariant-bundles` concatenates nonoverlapping
  inventories in component order;
- `make-refinement-invariant-use` assigns a bundle to exactly one of
  `requires`, `ensures`, or `errors-when`;
- `make-refinement-case` binds those uses to one existing refined definition;
  and
- `make-refinement-workflow` groups at least two cases for all-case
  verification with one shared verifier.

The included
[treasury workflow](../example-refinement-workflow.ss) is a decoded scalar
preparation/commit kernel, and the
[batched-order workflow](../example-refinement-batched-order.ss) is a decoded
route/settlement kernel with explicit interface entailment. They are not
deployable Cardano validators. An enclosing production contract must still
authenticate and validate datum, redeemer, and `ScriptContext` shapes; signer
or role authorization; input/output `Value`; continuing outputs; token
mint/burn policy; datum evolution; index resolution; and the complete state
transition. Workflow composition and interface entailment do not infer or
silently discharge those ledger conditions.

`#:returns` is a binding and result-kind declaration, not a predicate phase.
The three accepted phases are therefore intentionally exhaustive.

Bundles store exact sealed predicate descriptor identities. Fingerprints and
names are diagnostic only. Empty or invalid inventories, duplicate predicates,
overlapping composed parents, and one public predicate or bundle name mapped to
different descriptor identities in a transitive case/workflow graph are
rejected.

At case construction, the implementation derives the predicate identities from
the definition's actual requirement clauses, postcondition clauses, and
optional error clause. For each phase, the declared bundle and derived
inventory must contain exactly the same identities in both directions.
Repeated applications of one predicate are stably deduplicated only for this
coverage check; every original clause application, argument, and backend
obligation remains in the definition and is still verified. Invariant uses are
stored in canonical `requires`, `ensures`, `errors-when` order.

Workflows reject duplicate case names, duplicate definition descriptor
identities, and ambiguous bundle-name mappings across cases. Verification is an
explicit left-to-right traversal that does not short-circuit, so every case
produces a sealed child result. Aggregate status takes the first present value
in this conservative order:

```text
invalid > counterexample > dependency-failed >
inconclusive > vacuous > verified
```

The counterexample-before-dependency rule preserves a definite witnessed
violation when a separate case cannot establish a dependency. It does not turn
either status into success.

### Explicit interface entailment

A workflow inventories and verifies cases independently. An interface
entailment adds one checked producer-to-consumer formula without inferring
relationships from names, fingerprints, predicate identity, or bundle
membership:

```scheme
(define handoff
  (make-refinement-interface-entailment
   'state-handoff
   workflow
   produce-state-case
   consume-state-case
   '((state . next-state)
     (config . config))))

(define verifier (make-refinement-verifier))
(define workflow-result
  (verify-refinement-workflow workflow verifier))
(define handoff-result
  (verify-refinement-interface-entailment
   handoff workflow-result verifier))
```

Version 1 intentionally requires distinct source and target cases and
definitions. It therefore does not express self-loop or same-case invariant
preservation. That useful but different proof shape needs a separately
reviewed extension; this is a product-scope boundary, not a claim that
soundness inherently requires different validators.

The wiring is a target-to-source association list. Construction requires exact
source and target case identities in the exact workflow, distinct endpoint
definitions, a total source with at least one postcondition, and a target with
at least one precondition. Every target input must occur exactly once. Each
right-hand side must be a distinct source input or the source result, at least
one must be the result, and both bindings must have the same concrete non-`any`
kind. Stored wiring is canonicalized to target declaration order. Version 1
does not accept constants, projections, arbitrary expressions, or duplicated
source slots.

For source inputs `Γs`, source result `r`, and wiring `w`, the bridge checks:

```text
domain:      K(Γs, r) ∧ source-requires(Γs) ∧ source-ensures(Γs, r)
non-vacuity: exists Γs, r. domain
entailment:  forall Γs, r. domain => target-requires[w](Γs, r)
```

The implementation creates a private total Unit definition and sends it
through the existing refinement verifier. Its inputs are the source inputs
followed by the source result. Its requirements preserve every source
requirement then every source postcondition occurrence in order. Its
postconditions preserve every target requirement occurrence in order.

Wiring is lexical rather than textual. For target inputs `t1 ... tn`, wired
source slots `s1 ... sn`, and each original target clause argument `a`, the
bridge constructs:

```text
(lambda t1 ... tn. a) s1 ... sn
```

The source variables are application operands outside the target binders.
Nested lambdas in `a` therefore cannot capture them, including when names
collide. Core constructors recheck the resulting UPLC terms and clause scopes.

Verification requires the exact workflow-verification descriptor and retrieves
the exact sealed source and target results from it. The synthetic bridge is
always verified; component status does not short-circuit another component.
The combined status applies the existing precedence to source, target, and
bridge:

```text
invalid > counterexample > dependency-failed >
inconclusive > vacuous > verified
```

The bridge's actual `non-vacuity` result remains observable. A non-frontier SAT
violation originating in the synthesized target consequent is an
`interface-gap-model`: values satisfy the declared source interface but fail
the wired target precondition. A SAT totality or kind model originating in a
copied source assumption is instead an
`interface-assumption-invalid-model`; it shows that the declared antecedent is
ill-defined for some values, not that an admitted-domain value fails the
target. Both retain raw backend status, and neither is a source execution,
Cardano transaction, or replayed CEK counterexample. An empty bridge domain is
reported as such and never promoted by the wrapper. The current missing
production symbolic-coverage theorem keeps otherwise discharged or empty
bridges `inconclusive`.

Interface evidence uses subject `interface-entailment` and scope
`contract-interface-only`. It contains the exact endpoints and wiring, all
source, target, and bridge obligations, component statuses, the bridge-domain
result, obligation origins, model roles, and explicit nonclaims. Only an
aggregate `verified` status would establish the listed logical predicate
entailment. No evidence status establishes cross-validator execution, UTxO
continuity, value or token conservation, `ScriptContext` facts, artifact
identity, concrete CEK replay, or liveness.

### Canonical evidence

The legacy `refinement-report` and `display-refinement-report` behavior is
unchanged. Additive machine-readable diagnostics accept either a definition
verification, workflow verification, or interface-entailment verification:

```scheme
(refinement-evidence-sexp verification)
(refinement-evidence-string verification)
(write-refinement-evidence verification)
(write-refinement-evidence verification output-port)
```

The result is a canonical `plutuss-refinement-evidence` S-expression with
schema version 1, fixed field order, conservative claim, limitations, and every
case and obligation in verification order. A definition has `backend-status`
with status origin `refinement-backend`. A workflow has `aggregate-status`,
status origin `workflow-aggregation`, verification scope
`independent-case-aggregation`, ordered `case-statuses`, and fixed-order status
counts. Case verification does not prove a cross-case state-transition theorem;
that limitation remains explicit.
`refinement-evidence-string` uses Scheme `write` and exactly one trailing
newline. Repeated calls over the same sealed result are byte-identical.
This is not a cross-run reproducibility claim: solver configuration, identity,
and model formatting are not bound by the result.

Each `fingerprint` is the diagnostic content identifier of the referenced
definition, case, bundle, or workflow descriptor and is accompanied by
`fingerprint-kind diagnostic-fnv1a-64-noncryptographic`. It is not an identity
or digest of the evidence, verification result, solver execution, proof,
security claim, concrete replay, or deployable artifact.

Executable checked-query objects are never serialized. Copied SAT model text is
included with an obligation-level role: `domain-witness-model`,
`frontier-model`, `violation-model`, or the defensive
`unclassified-model`. An absent model has role `none`. A violation model has
replay status `not-run`, and limitations state that the model was not decoded
or replayed. A mixed workflow reports `mixed-case-outcomes-see-cases`; if any
child retains a violation model, top-level replay is still `not-run` even when
the aggregate status is `invalid`. The evidence also states that solver
identity was not recorded and artifact identity was not bound, instead of
manufacturing either provenance claim.

## Exact obligation pipeline

For each function, the backend currently performs these checks:

1. certify each distinct predicate descriptor by sealed object identity;
2. prove simple variable argument kinds statically where declared kinds imply
   the predicate parameter kind;
3. query nontrivial argument kinds through ordinary UPLC consumers;
4. prove complete precondition/effect applications do not error, become
   unresolved, or return a non-Boolean;
5. query input-domain satisfiability;
6. query body error and unresolved outcomes;
7. query the successful-result kind complement;
8. for total/outside-error-domain results, query complete postcondition error,
   unresolved, non-Boolean, and `Bool false` separately.
9. expose production outcome coverage and CEK-input representability as
   independent mandatory soundness obligations.

Separating postcondition categories prevents a permitted or conservative
frontier from being mislabeled as a false Boolean counterexample.

The backend deliberately uses only sealed queries produced by
`(plutuss smt compiler)`. No procedure accepts a raw SMT condition.

## Immutability, caching, and authority

Core descriptors are sealed and opaque. Mutable caller data is deeply copied;
cycles are rejected. Public accessors return snapshots where nested mutation
would otherwise reach stored UPLC.

Fingerprints are diagnostic content identifiers, not proof-relevant hashes.
Verification caches use exact sealed descriptor identity, so an FNV collision
cannot reuse another contract's result or skip predicate certification. The
complete `#:errors-when` clause is included in the definition fingerprint.

Only stable results (`verified`, `counterexample`, `vacuous`, `invalid`) are
cached. Solver `unknown`, process failure, and transient dependency failures
are retryable. Active dependency keys are removed on exceptions.

Checked SMT query records are sealed and opaque. Their private structural tree
and solver strings are snapshotted after validation; public accessors return
copies. Record reflection cannot recover the private strings for mutation.

## Module layout

```text
src/plutuss/refine/core.ss
    kinds, sealed descriptors, validation, snapshots, fingerprints

src/plutuss/refine/syntax.ss
    define-refinement, define/refined, refined-call via the existing UPLC DSL

src/plutuss/refine/lower.ss
    capture-safe symbolic parameters, substitution, clauses, declarations

src/plutuss/refine/backend.ss
    exact checked queries, effects, caching, solver orchestration, and the
    private constructors for opaque verification results

src/plutuss/refine/workflow.ss
    named predicate inventories, exact phase coverage, multi-case verification

src/plutuss/refine/interface-entailment.ss
    explicit producer-to-consumer wiring and checked interface entailment

src/plutuss/refine/diagnostics.ss
    legacy reports and canonical S-expression evidence over sealed results

src/plutuss/refine.ss
    narrow public facade; no legacy exports
```

There are no fictional `obligations` or `termination` modules in the shipped
layout.

## Validation and QA

Frontend validation rejects duplicate names, result/input shadowing, bad kinds,
bad effects, nonpositive fuel, arity mismatch, free named variables, every raw
numeric de Bruijn variable, cyclic data, malformed UPLC, and unsupported
compiler input.

The dedicated suite covers:

- DSL expansion, immediate exact-call lowering, ordinary CEK deployment, and mutation
  isolation;
- positive, broken, vacuous, wrong-kind, higher-order, non-Boolean predicate,
  runtime error, and unsupported-builtin contracts;
- `#:may-error` result-kind behavior and intentional partial-post rejection;
- exact error partitions, empty partitions, ill-kinded arguments, partial
  argument expressions, and whole-application fuel holes;
- shared-verifier cache isolation for contracts differing only by error domain;
- positive/negative compiler observations for every result kind, including
  nested higher-order constructor rejection;
- opaque checked-query reflection attacks; and
- attempted verification-result forgery through implementation sublibraries;
- exact workflow inventory coverage, ambiguity rejection, conservative status
  aggregation, and complete canonical evidence without query serialization;
- capture-safe explicit interface wiring, source-domain non-vacuity, and
  same-predicate old/result swap falsification;
- the complete public-kind declaration/result-guard matrix through Z3; and
- the complete pre-existing ground/symbolic builtin compiler matrix.

Run:

```sh
Test/Refine/run.sh
Test/SMT/run.sh
chez --script example-refinement.ss
chez --script example-refinement-workflow.ss
chez --script example-refinement-batched-order.ss
```

Lean builds must be limited to eight cores in this workspace:

```sh
flock /tmp/moist-lean-build.lock \
  taskset -c 0-7 env LEAN_NUM_THREADS=8 lake build
```

## Implementation plan and status

| Stage | Deliverable | Status |
|---|---|---|
| 1 | Remove legacy API/examples and make the existing DSL the only term syntax | Implemented |
| 2 | Sealed immutable descriptors, strict validation, exact UPLC lowering | Implemented |
| 3 | Exact nonrecursive total contracts and structured diagnostics | Implemented |
| 4 | Exact error partitions and kind-only `#:may-error` | Implemented |
| 5 | Seal checked compiler artifacts against reflection/mutation | Implemented |
| 6 | Prove exact positive/negative first-order kind observations in Lean and keep Scheme identical | Implemented and axiom-audited |
| 7 | Prove conservative symbolic outcome coverage and universal UNSAT endpoint for each admissible represented model | Required release gate; fail-closed obligation shipped |
| 8 | Prove every public refinement-kind CEK input has an admissible SMT representation satisfying declaration assumptions | Implemented and axiom-audited |
| 9 | Add a success-gated consumer with Lean proof for relational `#:may-error` postconditions | Planned; API currently rejects |
| 10 | Share symbolic evaluation/SMT DAGs across obligations and combine bad categories without weakening diagnostics | Planned optimization |
| 11 | Add model decoding/replay, differential fuzzing, and broader all-kind refinement matrices | Planned QA |
| 12 | Design certificate-backed modular summaries | Future; no shipped syntax |
| 13 | Design a separate well-founded structural-recursion proof rule | Future; no shipped syntax |
| 14 | Add exact-identity invariant bundles, multi-contract workflows, and canonical evidence | Implemented |
| 15 | Add explicit, capture-safe producer-to-consumer interface entailment | Implemented, coverage-gated |

Stages 12 and 13 must not be implemented as unproved uninterpreted summaries or
silent exact fallbacks. Until their proof-composition rules exist, exact calls
and ordinary fuel-bounded UPLC recursion are the only semantics.
