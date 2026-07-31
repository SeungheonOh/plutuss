# Work breakdown and ownership

Status: active baseline
Last updated: 2026-07-31

## Roles

| Role | Current owner | Responsibility |
| --- | --- | --- |
| Technical lead and bookkeeper | `/root` | Goal, sequencing, delegation, integration decisions, and final acceptance |
| Codebase and architecture lead | `/root/codebase_lead` | Repository baseline, architecture map, validation ledger, and persistent program records |
| Research lead | `/root/research_lead` | Academic refinement-type practice, production Cardano workflows, and comparative language/platform evidence |
| Adversarial release lead | `/root/adversarial_lead` | Soundness, security, unnecessary-scope rejection, and release-claim acceptance |

Implementation, review, and adversarial validation must be separate assignments.
The technical lead does not make direct product-code edits.

## Dependency map

```text
P0 semantic oracle repair ─┬─> Scheme port parity ─> production coverage proof
                           └─> artifact parity tests

P0 refined Flat encoding ─────> exact artifact identity ─┬─> witness replay
                                                         └─> Cardano workflow

truthful outcomes + session manifest ────────────────────┬─> trusted caching/CI
                                                         ├─> witness reports
                                                         └─> publishable results

typed Cardano schemas/entrypoints ─> representative fixtures ─> stable platform
```

No production-coverage theorem should be promoted until the Moist list/pair
semantics match the ledger oracle. Proving the present oracle more completely
would strengthen confidence in the wrong behavior.

## Workstreams

### W0 — Correctness prerequisites

Owner class: Moist implementation agent, Plutuss port agent, independent
reviewer, adversarial validator.

Deliverables:

- Retain exact `BuiltinType` metadata through Term constants, CEK `VCon`,
  builtin unlifting/results, readback, typed equality, encoding, symbolic
  values, and model conversion.
- Define one recursive canonical `(Const, BuiltinType)` well-formedness
  invariant and prove that every accepted ingress and builtin result
  preserves it; admit the implemented scalar/Data/list/pair/array universe and
  recursively reject BLS/Value types.
- Make `listData` and `mapData` agree across official conformance text, Flat
  decode, Flat roundtrip, Moist CEK, Plutuss CEK, plutuz, and checked SMT.
- Make `unConstrData` return the official
  `pair integer (list data)` concrete and symbolic result.
- Audit every compound consumer, including generic `mkCons`, `writeBits`,
  pair/list projections, constant-case decomposition, and empty/nested types.
- Pin the deployed Plutus-V3/protocol-11/Plutus-Core-1.1.0/Variant-E profile,
  its authoritative evaluator, phase-1 limits, and an observed active cost
  vector. Complete recursive typed arrays and exact builtin-constant casing;
  retain the nine released-but-unimplemented Batch-6 functions as
  `unsupported-by-compiler`.
- Run a whole-AST checked preflight before optimization or CEK, including
  dead, delayed, and unreachable constants/builtins; retain `Machine.step`
  validation only as defense in depth.
- Prove the named whole-term completeness implication for that preflight and
  bind all new theorem dependencies to a frozen Lean foundation-axiom
  allowlist.
- Resolve immutable builtin names at the Plutuss Flat encoder boundary.
- Add one compact table-driven typed-compound/oracle matrix and one
  refined-builtin serialization regression.
- Rebuild Moist, audit axioms, port exact changes, and rerun the full existing
  Plutuss suites and official conformance baseline.

Exit gate: no supported list/pair/array semantic behavior depends on source
origin or type inference; phase-1 bounds and the 65/36 checker frontier are
enforced before CEK; the exact reviewed Moist and Scheme states are
compatibility-bound.

### W1 — Truthful results and reproducible verification

Owner class: Plutuss implementation agent plus separate reviewer.

Deliverables:

- A closed result vocabulary distinguishing invalid, unsupported,
  solver-failed, solver-unknown, frontier, proof-gap, violation-model,
  counterexample, no-modeled-violation, vacuous, and verified.
- Immutable structured solver configuration rather than a shell command.
- One session manifest recording compiler/prelude/contract/artifact digests,
  Moist/Plutuss revisions, solver executable/version/arguments/seed/tactic,
  resource limits, UPLC/ledger version, fuel, assumptions, and timestamps.
- Cache keys that include every proof-relevant configuration field.
- Machine-readable report plus concise human rendering.
- Bounded solver output and one-session SAT/model acquisition.

Exit gate: two developers can reproduce the same query and identify every
proof-relevant difference; an untrusted solver command cannot produce
`verified`.

### W2 — Production symbolic-outcome coverage

Owner class: Moist proof agent, independent proof reviewer, Scheme port agent,
adversarial proof auditor.

Deliverables:

- End-to-end `CompleteOutcomes` for the exact accepted `evalSym` fragment,
  including every term form, builtin path, compaction rule, and conservative
  frontier.
- Exact query theorem connecting complete outcomes to universal success and
  violation queries.
- No project axioms, `sorryAx`, or admitted result.
- Generated compatibility attestation with theorem names and semantic-policy
  digests.
- Negative proof-gate tests that prevent a Boolean-only promotion.

Exit gate: a non-vacuous, otherwise-good contract can truthfully become
`verified`, and deleting any independent proof gate prevents that status.

### W3 — Typed Cardano vertical slice and witness replay

Owner class: schema/workflow implementation agent, replay agent, independent
Cardano reviewer, adversarial fixture validator.

Deliverables:

- A schema declaration that generates Data encoder, decoder,
  well-formedness refinement, constructors/matchers, fixtures, and diagnostic
  names from one source of truth.
- A validator declaration with parameters, datum/redeemer/context convention,
  UPLC version, and language/ledger version.
- Project command/config for compile, concrete check, symbolic check,
  Flat-roundtrip, script digest, size, fixture budget, and report output.
- Model decoders and CEK replay for the supported refinement kinds, followed by
  recursive Data/Value-shaped inputs.
- First representative treasury-authorization fixture; batched AMM and CDP
  fixtures follow only after the first slice is accepted.

Exit gate: one small Cardano-shaped validator moves from typed fixtures to the
exact deployable artifact, produces an honest report, and replays a proposed
violation.

Status note (2026-07-30): D-015 accepts decoded treasury and batched-order
teaching kernels only. They exercise local contracts, workflow inventories,
exact errors, interface checks, and concrete CEK paths, but satisfy none of
W3's typed schema, validator entrypoint, Cardano `Value`/context, artifact, or
replay deliverables. No next protocol example is started; CDP, Merkle,
insurance, AMM, and other additions depend on the reviewed typed Cardano
domain layer.

Status note (2026-07-31): D-016 records independently accepted external
Batched-AMM batch-tail and action-22 snapshot-CSE evidence. It is a design input,
not a W3 deliverable: no source enters Plutuss, and it supplies none of this
workstream's schema declaration, generated codec/refinement, validator
entrypoint, exact Plutuss artifact/session binding, typed treasury fixture, or
decoded-model replay. `semantic_match=false` remains explicit, so W3 stays open.

### W4 — Composition, recursion, and broader Cardano fitness

Deliverables:

- Stable content-addressed specification/module identity.
- Capture-safe linking and dependency evidence.
- Explicit bounded-collection theorems for preview use.
- A proved structural-recursion/termination path before claiming unbounded
  collection verification.
- Versioned builtin policy and carefully justified crypto/Value semantics.
- Batched-AMM and CDP fixtures.

This workstream must not hide exact behavior behind unproved summaries.

Status note (2026-07-30): bounded D-013 and D-014 precursors are accepted.
Named predicate inventories validate exact per-phase descriptor identity;
multi-definition workflows verify all cases independently; and one explicit
distinct-case handoff can check an inhabited source-interface implication with
capture-safe lexical wiring and origin-aware evidence. This does not provide
stable specification identity, ledger/artifact linking, multi-hop
composition, self-loop preservation, bounded-collection theorems, or
structural recursion. The sole not-started follow-on composition candidate is
the separately reviewed self-loop/same-case preservation rule recorded in
`TODO.md`.

Status note (2026-07-31): the external D-016 checkpoints demonstrate useful
bounded patterns for participant grouping, exact transition linkage, hostile
identity substitution, manifest recomputation, and two-copy reproduction. They
do not implement Plutuss module/specification identity, cross-definition
artifact linking, bounded-collection theorems, recursion, or broader Cardano
fitness. They therefore provide no W4 completion credit and do not authorize a
new AMM fixture before W3.

### W5 — CI, packaging, performance, and release

Deliverables:

- One clean-checkout setup/check/build entrypoint.
- Pinned toolchain or explicit compatibility matrix.
- CI for Scheme suites, compact oracle matrix, representative fixtures, Moist
  build/axiom gates, Flat parity, and scheduled conformance.
- Cold/warm benchmark with progress, cancellation, memory/output limits, and
  compilation-versus-solver cache metrics.
- Versioned release metadata and known-limitations report.

## Candidate comparison requested for the first major feature wave

| Candidate | Value | Dependencies | Principal risk | Smallest coherent slice | Recommendation |
| --- | --- | --- | --- | --- | --- |
| A. Complete production symbolic-coverage certification | Unlocks a truthful `verified` result and closes the largest formal gap | W0 Moist semantic repair; exact `evalSym` fragment; theorem-to-port attestation | High proof complexity; a theorem against the current wrong oracle would be actively harmful | Prove end-to-end `CompleteOutcomes` for the existing checked canonical fragment, audit axioms, generate an attestation, then enable the gate without a hand-edited Boolean | Strategically essential, but begin only after W0 |
| B. Truthful tiered outcomes plus reproducible solver/session manifest | Immediately improves every diagnosis, cache, CI result, and published claim | Can begin independently; exact artifact digest field becomes authoritative after W0 Flat fix | Medium API migration and cache compatibility; easy to create a report that records data without enforcing it | Introduce closed outcomes, immutable solver config, one manifest, config-sensitive cache key, and fake-solver rejection; no new builtin semantics | Best first independent DX slice; deliver after or alongside W0 |
| C. Typed/project-level Cardano workflow and decoded witnesses | Largest direct real-contract usability gain; converts raw models into actionable validator inputs | W0 artifact parity; W1 manifests/outcomes; schema and fixture design; broader decoders | High breadth and temptation to invent a new language or port a whole protocol | One treasury validator with a tiny typed Data/context view, fixtures, integer/bytes/Data model decode, exact Flat roundtrip, and CEK replay | Start after W0/W1; do one vertical slice before broader schemas |

## Recommended sequencing

1. Stop the line for W0 oracle and artifact corrections.
2. Implement B as the first independent developer-experience feature.
3. Begin A once W0 is reviewed; begin C's single treasury slice after W0 and
   the minimal B manifest are stable.
4. Require A before claiming a stable refinement core.
5. Require the accepted C fixture matrix before claiming a Cardano development
   platform.

This sequencing separates theorem risk from workflow risk while making every
intermediate result more reproducible and less likely to overclaim.

The exact first patch is specified in
[IMPLEMENTATION_PROPOSAL_01.md](IMPLEMENTATION_PROPOSAL_01.md). It fixes only
refined builtin Flat serialization; the broader Moist typed-constant repair is
kept as a separate semantic wave. That paired Moist-first repair and its exact
Scheme port are specified in
[IMPLEMENTATION_PROPOSAL_02.md](IMPLEMENTATION_PROPOSAL_02.md).
The first Proposal 02 design was rejected because specialized Data
constructors left generic runtime type erasure intact; the revised design
retains full list/pair/array metadata and implements the complete deployed
array surface.
The accepted bounded decoded-example progression and its explicit Cardano
nonclaims are specified in
[IMPLEMENTATION_PROPOSAL_04_REFINEMENT_EXAMPLES.md](IMPLEMENTATION_PROPOSAL_04_REFINEMENT_EXAMPLES.md).

## Change review protocol

For every implementation wave:

1. Record the exact user-visible claim and affected trust boundary.
2. Assign implementation to one agent.
3. Assign source/diff/test review to a different agent.
4. Assign adversarial validation to the adversarial lead.
5. Reject unrelated builtins, optimizers, abstractions, and test proliferation.
6. Record commands and evidence in `VALIDATION_LEDGER.md`.
7. Update decisions, risks, and TODO state before accepting the wave.
