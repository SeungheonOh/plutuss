# Implementation proposal 03: explicit interface entailment

Status: accepted and integrated bounded implementation; coverage-gated;
not release-eligible

Date: 2026-07-30

Plutuss design baseline: `c8d5767` plus the accepted D-013
exact-identity workflow delta

## Claim enabled

This proposal adds one explicit, checked relationship between two existing
workflow cases:

> Under the source case's declared preconditions and postconditions, the
> explicitly wired target inputs satisfy the target case's declared
> preconditions.

The relationship is an interface-entailment obligation. It is not inferred
from shared names, fingerprints, predicate identities, case statuses, or
bundle membership.

The feature is deliberately narrower than whole-protocol verification. It
checks one listed source-interface-to-target-interface formula. It does not
claim that a Cardano UTxO was consumed or produced, that value or mint is
conserved, that a continuing output exists, or that either script artifact is
the one deployed.

## Product rationale

Production Cardano protocols split behavior across validator branches,
minting policies, order handlers, batchers, and state-transition helpers.
Named D-013 workflows organize and verify those definitions independently,
but intentionally report `cross-case-properties-not-proved`.

The smallest sound follow-on is refinement entailment at an explicit handoff:

- a producer promises facts about its inputs and result;
- a consumer requires facts about its inputs;
- a wiring declaration says exactly which producer input or result occupies
  each consumer input slot; and
- the verifier checks that the producer interface entails the consumer
  interface and that the producer-interface domain is inhabited.

This is the familiar refinement-subtyping boundary: a produced value may flow
to a consumer only when the producer's promised refinement is at least as
strong as the consumer's required refinement.

Two alternatives are rejected for this slice:

1. **Predicate-name or predicate-identity flow.** The same predicate applied
   to different arguments does not establish a handoff, while different
   predicates may have a real logical implication. Inventory equality is not
   entailment.
2. **Execute the source body inside a monolithic bridge harness.** That checks
   incidental implementation behavior rather than the declared interface,
   duplicates symbolic execution, and encourages downstream code to depend on
   facts the producer did not promise. Exact implementation-to-model fidelity
   remains a separate later check.

## Exact public API

The additive descriptor surface is:

```scheme
refinement-interface-entailment?
make-refinement-interface-entailment
refinement-interface-entailment-name
refinement-interface-entailment-workflow
refinement-interface-entailment-source-case
refinement-interface-entailment-target-case
refinement-interface-entailment-wiring
refinement-interface-entailment-fingerprint
```

Construction has this signature:

```scheme
(make-refinement-interface-entailment
  name workflow source-case target-case wiring)
```

The additive verification surface is:

```scheme
refinement-interface-entailment-verification?
refinement-interface-entailment-verification-entailment
refinement-interface-entailment-verification-workflow
refinement-interface-entailment-verification-source
refinement-interface-entailment-verification-target
refinement-interface-entailment-verification-bridge
refinement-interface-entailment-verification-status
refinement-interface-entailment-verification-non-vacuity-actual
verify-refinement-interface-entailment
```

Verification has two forms:

```scheme
(verify-refinement-interface-entailment
  entailment workflow-verification)

(verify-refinement-interface-entailment
  entailment workflow-verification verifier)
```

The second form permits reuse of the verifier supplied to
`verify-refinement-workflow`. The workflow result does not retain that
verifier, so cache/session reuse is an optimization supplied by the caller,
not proof evidence.

All new descriptors and verification wrappers are sealed and opaque. Public
list/string accessors return copied snapshots. Fingerprints remain diagnostic,
non-cryptographic FNV-1a content identifiers and never participate in
correctness decisions.

## Explicit wiring contract

`wiring` is a proper association list:

```scheme
((target-input-name . source-slot-name) ...)
```

The constructor validates all of the following:

1. `workflow`, `source-case`, and `target-case` are exact sealed descriptors;
2. both cases occur by `eq?` identity in that exact workflow;
3. the source definition has effect tag `total`;
4. the source has at least one `#:ensures` clause;
5. the target has at least one `#:requires` clause;
6. every target input name occurs exactly once as a wiring key;
7. no unknown, duplicate, omitted, or extra target key is accepted;
8. every right-hand side names an exact source input or the source result;
9. right-hand-side source slots are unique, so one source slot cannot
   silently fill several target positions;
10. at least one target input is wired from the source result;
11. each wired source and target binding has exactly the same declared
    refinement kind;
12. neither side of a wired pair has kind `any`; and
13. source and target cases and definitions are distinct.

The validated wiring is stored in target declaration order. The right-hand
side is injective over the selected source slots; it is not required to use
every source input. A producer may legitimately consume an old state, action,
or auxiliary parameter that is not forwarded.

Version 1 permits variable forwarding only. It does not accept arbitrary UPLC
expressions, projections, constants, computed hashes, tuple construction, or
one source value duplicated into multiple target arguments. Those extensions
need their own kind and aliasing rules and therefore require a separate
reviewed proposal.

Version 1 also excludes self-loop and same-case invariant preservation. That
is a bounded product decision, not a soundness claim that interfaces must
belong to different validators.

Example:

```scheme
;; Source inputs:  (config integer)
;; Source result:  (next-state data)
;; Target inputs:  (state data) (config integer)
(define state-handoff
  (make-refinement-interface-entailment
   'state-handoff
   workflow
   produce-state-case
   consume-state-case
   '((state . next-state)
     (config . config))))
```

## Formal semantics

Let:

- `Γs` be the source input bindings;
- `r` be the source result binding, treated as an independent bridge input;
- `K(Γs, r)` be the exact declared-kind assumptions emitted by the existing
  refinement backend;
- `Spre(Γs)` be the conjunction of all source `#:requires` clauses;
- `Spost(Γs, r)` be the conjunction of all source `#:ensures` clauses;
- `w` be the validated target-to-source variable wiring; and
- `Tpre[w](Γs, r)` be every target `#:requires` clause after lexical
  application through `w`.

For target inputs `t1 ... tn`, their wired source slots `s1 ... sn`, and one
original target clause argument `a`, define:

```text
wire_w(a) = (lambda t1 ... tn. a) s1 ... sn
```

`Tpre[w]` applies each original target predicate descriptor to
`wire_w(argument)` for each of its original arguments. The source-slot terms
are application operands outside the target lambdas; they are never inserted
textually into `a`. Nested lambdas in a target argument therefore cannot
capture a wired source variable, even when their binder names collide.

Define the bridge domain:

```text
D(Γs, r) = K(Γs, r) ∧ Spre(Γs) ∧ Spost(Γs, r)
```

The two required checks are:

```text
non-vacuity:  exists Γs, r. D(Γs, r)

entailment:   forall Γs, r. D(Γs, r) => Tpre[w](Γs, r)
```

Predicate membership retains the existing exact semantics: the complete
predicate application must terminate successfully with `Bool true`. Runtime
error, non-Boolean success, `Bool false`, or an unresolved symbolic frontier
does not establish either an assumption or a target precondition.

`Spost` is an interface promise, not an unchecked fact about the source body.
The combined result can become `verified` only when the exact source case is
verified separately, the target case is verified separately, and this bridge
definition is verified.

## Synthesis through the existing verifier

No new SMT expression language, solver query constructor, backend status, or
summary rule is needed.

The implementation creates one private refined definition:

| Synthetic field | Exact value |
| --- | --- |
| inputs | source inputs followed by the source result binding |
| requires | source `#:requires` followed by source `#:ensures` |
| result | one fresh non-colliding Unit binding |
| ensures | target `#:requires`, with every argument lexically wired by lambda/application |
| effect | `refinement-effect-total` |
| body | ordinary UPLC Unit constant |
| fuel | `max(source-definition-fuel, target-definition-fuel)` |

Construction uses existing public APIs:

- `(plutuss refine core)`:
  `make-refinement-binding`, `make-refinement-clause`,
  `make-refinement-contract`, `make-refined-definition`, contract/binding
  accessors, `uplc-lambda*`, `uplc-apply*`,
  `refinement-effect-total`, and `refinement-object-fingerprint`;
- `(plutuss refine backend)`: `verify-refined` and the existing sealed
  verification/obligation accessors; and
- `(plutuss refine workflow)`: exact case/workflow identities and the ordered
  case results in a workflow verification.

The implementation creates fresh private bridge names deterministically and
keeps them disjoint from all source and target contract binding names. It must
not call `substitute-free-names` for wiring. That helper protects occurrences
already bound in the target term, but it does not alpha-rename nested target
binders around newly inserted replacement variables. Lexical
lambda/application is the required hygiene boundary.

The ordinary core constructors revalidate scope, arity, duplicate names,
malformed terms, raw numeric de Bruijn variables, kinds, and snapshots. The
existing backend then supplies predicate dependency certification, clause
argument-kind checks, complete application totality/Boolean checks, a
`non-vacuity` obligation, target postcondition checks, frontier checks, and
the mandatory soundness gates.

The implementation must not edit the semantics of
`src/plutuss/refine/core.ss`, `syntax.ss`, `lower.ss`, `backend.ss`, or
`workflow.ss` for this slice.

## Status and aggregation semantics

This feature introduces no seventh verification status.

The private bridge verification retains one of the existing backend statuses:

```text
invalid
counterexample
dependency-failed
inconclusive
vacuous
verified
```

The combined interface verification aggregates, in order:

1. the exact source case verification;
2. the exact target case verification; and
3. the synthesized bridge verification.

It uses the existing conservative precedence:

```text
invalid > counterexample > dependency-failed >
inconclusive > vacuous > verified
```

Therefore the combined result is `verified` only when source, target, and
bridge results are all `verified`. No interface result may bypass the existing
production symbolic-coverage gate.

A satisfying target-consequent violation query is a backend `counterexample`
to the synthetic interface contract. Its product meaning is narrower:

```text
interface-gap-model
```

It demonstrates values satisfying the declared source pre/post interface for
which the wired target precondition fails, errors, becomes non-Boolean, or is
otherwise a definite non-frontier violation. A satisfying fuel/frontier
obligation remains `inconclusive` with frontier-model evidence; it is never
relabeled as an interface gap or counterexample. An interface-gap model is not
evidence that the source implementation emits those values, not a replayed CEK
transition, and not a Cardano transaction counterexample.

A non-fuel SAT totality or kind obligation originating in a copied source
assumption instead uses:

```text
interface-assumption-invalid-model
```

That model is outside the admitted bridge domain. It establishes no failed
entailment and receives the conservative claim
`source-interface-assumption-is-ill-defined-no-entailment-conclusion`.
Obligation origins remain explicit in evidence.

The backend currently keeps an otherwise successful universal result
`inconclusive` at the missing production coverage gate. It also does not
promote an UNSAT bridge domain to `vacuous` while that gate is absent. The
wrapper must expose the actual `non-vacuity` obligation result and preserve
the backend status; it must not manufacture `vacuous`.

## Canonical evidence

`refinement-evidence-sexp`, `refinement-evidence-string`, and
`write-refinement-evidence` may accept the new sealed verification wrapper as
an additive `interface-entailment` subject. Existing definition and workflow
evidence must remain byte-for-byte unchanged.

The new subject records, in fixed order:

1. schema version and subject;
2. bridge name and diagnostic fingerprint kind/value;
3. aggregate status, status origin, and verification scope;
4. exact workflow, source case, target case, and definition identities by
   diagnostic name/fingerprint;
5. canonical target-to-source wiring and exact binding kinds;
6. ordered source, target, and bridge backend statuses;
7. the actual bridge non-vacuity result;
8. a conservative claim and replay status;
9. explicit limitations; and
10. complete source, target, and bridge verification subtrees, including every
    obligation, copied model, detail, limitation, and status except executable
    query objects.

The interface-entailment evidence is self-contained. A consumer must not need
to locate a separate workflow-evidence object to discover an endpoint
obligation that influenced the aggregate status.

For a target-consequent SAT result, evidence uses:

```text
evidence-kind: interface-gap-model
claim: declared-source-interface-does-not-entail-target-precondition
replay-status: not-run
```

Source-assumption-invalid, input-domain witness, frontier, and interface-gap
models remain distinguishable. Raw model text may be copied, but is not decoded
or replayed. Every fingerprint is labeled
`diagnostic-fnv1a-64-noncryptographic`.

At minimum, limitations state:

```text
source-postcondition-used-as-declared-interface
interface-model-not-source-execution-or-ledger-replay
interface-assumption-model-not-an-entailment-gap
logical-predicate-entailment-only
utxo-continuity-not-modeled
cross-artifact-property-not-proved
solver-identity-not-recorded
artifact-identity-not-bound
```

If component statuses differ, the aggregate claim directs the reader to the
source, target, and bridge components instead of masking a lower-precedence
fact.

## Exact product-code scope

### Add

- `src/plutuss/refine/interface-entailment.ss`
- `Test/Refine/interface-entailment-z3.ss`

### Modify

- `src/plutuss/refine/diagnostics.ss`
- `src/plutuss/refine.ss`
- `src/plutuss.ss`
- `Test/Refine/run.sh`
- `README.md`
- `docs/REFINEMENT_TYPES.md`

### Do not modify

- concrete CEK, Flat, CBOR, builtin, cost, or SMT compiler semantics;
- Moist or any Lean theorem/certification flag;
- refinement core, syntax, lower, backend, or workflow semantics;
- existing definition/workflow evidence bytes;
- solver command/configuration, cache behavior, CLI, JSON, SARIF, schema
  generation, or deployment tooling; or
- the accepted D-013 workflow example and test except for the single runner
  entry needed to execute the new test.

## Sparse acceptance test

Add one focused Z3 script with four semantic assertions:

1. **Compatible interface.** Exact result/config forwarding makes the bridge
   domain SAT and discharges executable bridge obligations, but the combined
   result remains `inconclusive` only at the existing universal coverage gate;
   it is never falsely `verified`.
2. **Old/result swap falsification.** Source and target use the same predicate
   descriptor with the same declared kinds, but a non-vacuous wiring swaps the
   old-state and source-result slots. The bridge must produce backend
   `counterexample` with evidence role `interface-gap-model`, raw model marked
   unreplayed, and no runtime or ledger counterexample claim. This prevents
   predicate identity, names, or kind equality from masquerading as
   entailment. The same composite assertion also uses a partial source
   assumption with an always-true target to require
   `interface-assumption-invalid-model` and forbid a false interface-gap
   claim.
3. **Contradictory producer interface.** An inconsistent source pre/post
   interface exposes an UNSAT non-vacuity obligation and remains fail-closed;
   it is not reported as successful entailment and no wrapper-manufactured
   `vacuous` status appears.
4. **Wiring rejection.** One composite construction check rejects missing,
   duplicate, unknown, aliased, result-free, `any`, and kind-mismatched
   wiring.

Do not add a broad matrix. Existing frontend, semantic, all-kind, workflow,
aggregate-facade, cache, and solver-retry suites remain the regression
coverage for the reused machinery.

## Acceptance gates

Implementation is accepted only when all of the following hold:

1. focused interface-entailment test passes;
2. `Test/Refine/run.sh` and `Test/SMT/run.sh` pass;
3. existing refinement examples retain their exact expected outcomes;
4. existing definition/workflow evidence serialization is byte-identical;
5. `git diff --check` passes for the bounded path set;
6. a separate reviewer checks formula-to-synthesis fidelity, exact wiring,
   lexical hygiene under nested binder collisions, endpoint identity,
   non-vacuity, status preservation, complete three-component evidence,
   mutation isolation, and facade compatibility;
7. an adversarial reviewer attempts vacuous entailment, predicate-name
   matching, nested-binder capture, old/result swapping,
   wrong-kind/result-free/aliased wiring, endpoint/result replacement, status
   promotion, omitted endpoint obligations, and runtime/ledger overclaiming;
   and
8. the validation and decision ledgers record exact file hashes, commands,
   results, limitations, and both review verdicts.

Any unreviewed core/backend/workflow semantic edit, new proof flag, new status,
unchecked wiring expression, identity-by-fingerprint decision, missing
non-vacuity evidence, or overstated Cardano claim rejects the wave.

## Compatibility and rollback

The public change is additive. Existing workflow construction, verification,
statuses, legacy human reports, and definition/workflow evidence output remain
unchanged.

The main compatibility risk is an exhaustive consumer of
`refinement-evidence-sexp` encountering the new `interface-entailment` subject.
Documentation must require subject dispatch. If preserving that dispatcher is
not acceptable, use a dedicated interface-evidence entrypoint rather than
changing existing subject handling.

Rollback removes the new module, facade exports, diagnostics branch, one test
and runner entry, and the bounded documentation additions. It requires no
semantic rollback in the compiler, backend, workflow, Flat, or Moist.

## Non-goals and forbidden claims

This proposal does not provide:

- inference from predicate names, fingerprints, descriptor identity, or
  invariant bundles;
- a checked source-body summary or exact source-body-to-target execution;
- partial, `#:may-error`, `#:errors-when`, rejection-path, or multi-hop
  entailment;
- self-loop or same-case invariant preservation;
- arbitrary expression wiring, projections, constructors, constants, hashing,
  or aliasing;
- Datum, Redeemer, `ScriptContext`, `Value`, transaction, or deployment
  schemas;
- UTxO continuity, continuing-output, state-thread-token, value/mint
  conservation, redeemer-index, signer, validity-interval, or parameter-hash
  proof;
- any claim that a predicate with a ledger-oriented name is connected to an
  actual transaction, ledger guarantee, decoded context, or deployed script;
- target execution correctness beyond the separately retained target case
  verification;
- artifact/hash/session/proof-attestation binding;
- model decoding or CEK/Cardano replay;
- liveness, liquidity, fidelity, trace, or whole-protocol proof;
- structural recursion, checked summaries, automatic optimization, CLI,
  JSON, SARIF, schema generation, or deployment tooling; or
- any stable, production, compatibility, or release claim.

The feature closes no existing release risk. Only an aggregate `verified`
result would establish the exact listed interface formula, and the current
production symbolic-coverage gap keeps an otherwise discharged bridge
`inconclusive`. Every unmodeled ledger, artifact, replay, and release property
remains open.

## Review convergence

The pre-code review converged on these points:

- research/product review selected explicit interface entailment over static
  identity flow and exact-body coupling;
- code feasibility review confirmed the design can be synthesized entirely
  through current public core/backend/workflow APIs;
- adversarial review required explicit variable wiring, non-vacuity, closed
  six-status reuse, exact non-`any` kinds, nonempty producer/consumer clauses,
  mandatory source-result flow, unique source slots, and source+target+bridge
  verification for any overall `verified` result;
- adversarial review rejected the first textual-substitution premise because
  an inserted source variable could be captured by a nested target lambda;
  the accepted design instead wires every original target argument through
  lexical lambda/application and requires a nested-binder collision test;
- adversarial review also required the same-predicate old/result swap
  falsification and self-contained source, target, and bridge obligations in
  evidence;
- product review accepted one-to-one wiring over selected source slots but
  rejected a requirement to forward every source input, because real
  transitions legitimately consume values that are not carried forward; and
- technical leadership froze this proposal as the next bounded
  implementation wave, without reopening D-013, Flat, Stage 0, or Stage 1.

Post-code product review rejected the first evidence classifier because a
partial source assumption was mislabeled as a target interface gap. The
accepted classifier records exact source-assumption versus target-consequent
origins, fails unknown origins closed, and retains complete source, target, and
bridge subtrees. Independent product and adversarial reviewers then returned
PASS, and every acceptance gate passed in the shared tree.

The bounded implementation is integrated under D-014. Every material semantic
change still requires a proposal revision and renewed
independent/adversarial review.
