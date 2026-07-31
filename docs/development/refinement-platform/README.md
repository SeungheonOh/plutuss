# Refinement platform development charter

Status: provisional implementation-only baseline; not release-eligible
Baseline date: 2026-07-30
Plutuss baseline: `c8d5767` on `uplc-smt-compiler`
Moist baseline: `7030ca3` on `sho/smtcompattempt3`

## Goal

Make Plutuss a stable, honest, and practical development platform for Cardano
smart contracts whose executable UPLC behavior is constrained by refinement
contracts and checked with the symbolic compiler ported from Moist.

The target is not merely a successful SMT query. A result must remain tied to:

1. the source-level contract and its typed inputs;
2. the exact UPLC term interpreted by the concrete CEK;
3. the Flat/CBOR artifact intended for deployment;
4. the exact symbolic compiler and proof boundary;
5. a reproducible solver session; and
6. a concrete replay when a solver proposes a violation.

## Current platform claim

The current system is a promising, deliberately fail-closed research preview.
It provides a checked symbolic compiler boundary, refinement declarations,
exact-call composition, immutable contract snapshots, structural SMT
generation, strict solver protocol checks, and broad focused test coverage.

It is **not yet** a stable Cardano refinement platform:

- original Proposal-02 Stage 0 is incomplete because no authoritative
  synchronized-node cost observation is available; the only authorized
  exception is the non-publishable official Flat builtin-mapping repair
  bounded by `stage0/checkpoint-manifest.json`;
- production symbolic-outcome coverage is intentionally uncertified, so an
  otherwise successful universal check remains `inconclusive`;
- Proposal 01 repairs and validates refined-builtin Flat serialization, but an
  exact artifact/session manifest and corrected checked Flat parity remain
  open;
- Moist erases generic compound-constant types at CEK runtime, and the Scheme
  SMT exact/symbolic port mirrors related provenance/type defects and Moist's
  wrong `unConstrData` result (the Scheme concrete runtime is correct);
- the checked policy is not yet bound to the deployed
  Plutus-V3/Variant-E/cost-model profile; the ledger has 101 official Flat
  names while the checker currently models 65 and rejects 36, including nine
  released-but-unimplemented Batch-6 functions;
- Scheme's public Flat descriptor order is wrong at tags 92–100; Moist's
  encoder is wrong at 58–60, 65–67, and 96–100, and its decoder is wrong at
  96–100;
- SAT models are not decoded and replayed through the exact concrete artifact;
- solver/compiler/proof/artifact identities are not bound in a reproducible
  result manifest; and
- there is no typed Cardano validator/project workflow or CI release chain.

These are release blockers, not documentation polish.

`(plutuss compile)` remains a public legacy symbolic surface used by examples
and tools. It is not imported or re-exported by `(plutuss refine)`, and it is
explicitly outside the refinement-certified and compatibility claims. It is
neither internal nor unreachable; its outputs are non-certified unless a
later reviewed migration places it behind the common checked preflight.

## Success criteria

### Semantic and deployment integrity

- Text, DSL, Flat decode, Flat roundtrip, concrete CEK, and checked symbolic
  evaluation agree for the supported UPLC fragment.
- The verifier records and checks the identity of the same artifact that is
  deployed.
- Unsupported operations, insufficient symbolic fuel, compiler rejection,
  solver failure, solver `unknown`, and missing proof evidence remain distinct.

### Sound verification claims

- Moist proves complete guarded outcomes for the exact production `evalSym`
  path without project axioms or admitted results.
- A generated compatibility attestation binds that proof to the exact Scheme
  port, builtin policy, prelude, result-kind policy, and compiler revisions.
- `verified` is possible only when coverage, input representability,
  non-vacuity, artifact parity, port compatibility, and solver authority are
  all discharged.

### Real Cardano workflow

- Typed schemas generate Data codecs, well-formedness refinements, fixtures,
  and readable diagnostics from one constructor definition.
- A validator project can compile, evaluate, refine-check, Flat-roundtrip,
  hash, and report size/budget information with one reproducible command.
- Small treasury, batched-AMM, and CDP-liquidation fixtures exercise malformed
  Data, list/map traversal, partial arithmetic, state transitions, and exact
  rejection behavior.

### Useful counterexamples

- A SAT violation model is decoded into typed arguments, checked against its
  assumptions, and replayed on the exact concrete CEK artifact.
- Only a replayed violation is called a `counterexample`; undecodable or
  non-reproducing models are proof-boundary failures.

### Sustainable development

- A clean checkout has documented setup, check, proof-audit, and artifact-build
  commands.
- CI pins or explicitly matrices Chez, Lean, Zig, and Z3, and records resource
  limits.
- Tests remain sparse and adversarial: a new test must cover a distinct
  semantic constructor, error class, or trust boundary.

## Governing invariants

1. Fail closed at every compiler, proof, solver, and artifact boundary.
2. Never promote bounded symbolic exploration into an unbounded theorem.
3. Never treat a local Boolean as proof evidence.
4. Do not add opaque SMT escape hatches to the refinement layer.
5. Preserve exact call-by-value behavior unless a separately proved summary
   rule and artifact binding are available.
6. Prefer compact differential matrices and representative validator fixtures
   over hundreds of shallow cases.
7. Correct the semantic oracle before proving more theorems about it.

## Stop-the-line findings

### P0: compound types are erased and Data destructuring is ledger-wrong

Official Plutus conformance fixtures, Plutuss concrete CEK, Plutuss Flat
roundtrip, and plutuz accept a typed generic `(list data)` for `listData`.
Moist's text parser happens to specialize it, while its Flat decoder emits
`ConstList`; the Moist builtin accepts only `ConstDataList`. Existing Plutuss
SMT provenance tests currently bless the resulting Flat failure.

The same issue is worse for `mapData`: the official conformance fixture and
plutuz accept `(list (pair data data))`, while Moist's concrete text evaluator
fails the fixture. More generally, Moist drops `BuiltinType` when a constant
enters `VCon`, then guesses generic list/pair/array types during readback and
encoding. Empty, tail-produced, nested, `mkCons`, and `writeBits` paths are
therefore affected. Official `unConstrData` returns
`pair integer (list data)`, but Moist and the Scheme SMT port return a
Data-wrapped `PairData` (the Scheme concrete runtime is already correct).
W0.2 must retain exact list/pair metadata end to end, repair the official
fixtures, and then port the reviewed semantics exactly.

### P0 mitigated: refined builtin serialization

Refinement snapshots intentionally replace mutable builtin descriptors with
symbols. Proposal 01 now resolves descriptor/symbol/string forms at the Flat
encoder boundary, preserves immutable snapshots, roundtrips identical bytes,
and has passed focused, suite, and adversarial review. Exact artifact binding
remains open under R-002; the former serializer defect is not.

### P0: production semantics profile is not yet bound

Current mainnet runs Plutus V3 at protocol 11 with Plutus Core 1.1.0,
`DefaultFunSemanticsVariantE`, all 101 official Flat builtin names,
builtin-constant
casing, and a live 350-entry Plutus-V3 cost model. The checker currently
implements 65 names and rejects 36: it already includes `expModInteger`,
`dropList`, and the three array operations, while nine other Batch-6 names are
released but checker-unsupported. W0.2 binds exact node/Plutus/evaluator
revisions and an observed cost-vector digest, completes recursive typed arrays
and the five caseable constant universes, audits the Variant-C-to-E delta, and
keeps the nine unimplemented functions and recursively disallowed BLS/Value
constant types fail-closed.

The revised Proposal 02 design has passed research and adversarial pre-code
review for staged implementation, not release. Stage 0 evidence and every
implementation checkpoint remain separately gated.

The current controlled deviation does not authorize that semantic stage. It
authorizes only the paired Scheme/Moist Flat mapping correction identified by
D-012. `releaseEligible` remains false, R-020 remains open, and cost, budget,
restricting-mode, coverage, compatibility, stable, production, and release
claims remain forbidden.

See the complete acceptance analysis in
[reviews/ADVERSARIAL_ACCEPTANCE.md](reviews/ADVERSARIAL_ACCEPTANCE.md).

## Accepted bounded workflow checkpoint

The shared Plutuss worktree now includes the exact-identity refinement workflow
slice recorded by D-013. It adds named predicate inventories, phase-checked
cases, left-to-right all-case verification through one shared verifier, and
canonical S-expression evidence without changing compiler, solver, cache,
backend-status, or human-report semantics.

This is a developer-experience checkpoint, not the typed Cardano vertical slice
or a release milestone. The included treasury example is ledger-agnostic, the
workflow proves no relationship between independent cases, retained models are
not decoded or replayed, fingerprints are non-cryptographic diagnostics, and
artifact/session/proof identities remain unbound. Full semantics, review
verdicts, path hashes, and gate results are recorded in
[DECISIONS.md](DECISIONS.md#d-013--exact-identity-workflow-composition) and
[VALIDATION_LEDGER.md](VALIDATION_LEDGER.md).

## Accepted bounded interface-entailment checkpoint

D-014 and Proposal 03 are now integrated. One sealed descriptor binds distinct
exact workflow cases and a complete target-to-source variable wiring. The
existing verifier checks source-interface non-vacuity and the wired target
requirements through capture-safe lexical lambda/application, retaining exact
source, target, and bridge results.

Only aggregate `verified` establishes that listed logical implication. The
current production coverage gap keeps otherwise discharged bridges
`inconclusive`. Evidence distinguishes a target `interface-gap-model` from a
source `interface-assumption-invalid-model`, records complete component
obligations and limitations, and claims no Cardano execution, UTxO/value/token
property, artifact/session identity, or replay. Version 1 supports distinct
cross-case endpoints only; self-loop preservation is a not-started follow-on.
No risk, proof gate, or release gate is closed.

Exact content and patch identities, final shared hashes, protected controls,
gate results, and both independent PASS verdicts are recorded in
[D-014](DECISIONS.md#d-014--explicit-interface-entailment) and the
[validation ledger](VALIDATION_LEDGER.md#2026-07-30--explicit-interface-entailment-checkpoint).

## Accepted bounded decoded-example checkpoint

D-015 and Proposal 04 are integrated. The unchanged generic refinement example
now leads into a decoded treasury preparation/commit kernel and a decoded
batched-order route/settlement kernel. Together they demonstrate local
contracts, exact rejection, named workflow inventories, honest interface
checking, a semantic credential-swap gap, evidence roles, and concrete CEK
paths through three self-checking commands.

The two Cardano-shaped examples assume already decoded and authenticated scalar
fields. They are not validators or ledger models, and establish no
Datum/Redeemer/`ScriptContext`/`Value` decoding, transaction continuity,
artifact/session identity, or model replay. Sound results remain
`inconclusive`; the swap is an unreplayed `interface-gap-model`. No product
semantics, test, or runner changed, and no risk or proof/release gate closed.
Exact hashes, gates, review stop-lines, deferrals, and PASS verdicts are in
[D-015](DECISIONS.md#d-015--decoded-refinement-example-progression) and the
[validation ledger](VALIDATION_LEDGER.md#2026-07-30--decoded-refinement-example-checkpoint).

## External bounded Batched-AMM evidence intake

D-016 records two independently accepted checkpoints from the separate
`/home/sho/io/plutuss-protocols` program: an exact N=1 native batch-tail host
classification with inherited participant replay, and the exact
`native-action22-cse-projection-v1` snapshot successor. The latter rebuilds and
replays the bounded action-22/action-23 participant set, but deliberately
retains `semantic_match=false` because its native integer transition identifier
is not the typed semantic-v5 transition hash.

This is evidence intake, not a Plutuss feature or W3/W4 completion. No external
source, artifact, test, example, or runner is imported here. The checkpoints do
not establish this platform's typed Cardano schemas, validator entrypoint,
checked/deployed artifact identity, model replay, proof coverage, phase-1
validity, cost fitness, or production readiness. Exact identities, results,
and nonclaims are in
[D-016](DECISIONS.md#d-016--external-batched-amm-evidence-intake) and the
[validation ledger](VALIDATION_LEDGER.md#2026-07-31--external-batched-amm-evidence-intake).

## Document map

- [WORK_BREAKDOWN.md](WORK_BREAKDOWN.md): workstreams, ownership, dependencies,
  and candidate comparison.
- [ARCHITECTURE_BASELINE.md](ARCHITECTURE_BASELINE.md): current pipelines,
  interfaces, trust boundaries, and gaps.
- [DECISIONS.md](DECISIONS.md): durable architectural decisions and proposals.
- [RISKS.md](RISKS.md): risk register and mitigations.
- [VALIDATION_LEDGER.md](VALIDATION_LEDGER.md): commands, observed results, and
  unresolved validation.
- [TODO.md](TODO.md): immediate ordered tasks and release gates.
- [IMPLEMENTATION_PROPOSAL_01.md](IMPLEMENTATION_PROPOSAL_01.md): exact first
  P0 patch scope and acceptance gates.
- [IMPLEMENTATION_PROPOSAL_02.md](IMPLEMENTATION_PROPOSAL_02.md): end-to-end
  typed compound oracle, ledger-profile repair, exact port boundary, and
  acceptance gates.
- [IMPLEMENTATION_PROPOSAL_03_INTERFACE_ENTAILMENT.md](IMPLEMENTATION_PROPOSAL_03_INTERFACE_ENTAILMENT.md):
  accepted explicit source-interface-to-target-precondition entailment bridge,
  hygienic lexical wiring, non-vacuity, origin-aware self-contained evidence,
  and sparse acceptance gates.
- [IMPLEMENTATION_PROPOSAL_04_REFINEMENT_EXAMPLES.md](IMPLEMENTATION_PROPOSAL_04_REFINEMENT_EXAMPLES.md):
  accepted decoded treasury and batched-order example slice with explicit
  workflow/interface boundaries and nonledger nonclaims.
- [stage0/checkpoint-manifest.json](stage0/checkpoint-manifest.json):
  machine-readable scope and gates for the provisional Flat-mapping repair.
- [research/CARDANO_ECOSYSTEM_AUDIT.md](research/CARDANO_ECOSYSTEM_AUDIT.md):
  fixed-revision production-contract and tooling evidence.
- [research/REFINEMENT_TYPES_LITERATURE.md](research/REFINEMENT_TYPES_LITERATURE.md):
  academic and real-world refinement workflow findings.
- [research/PLATFORM_RECOMMENDATIONS.md](research/PLATFORM_RECOMMENDATIONS.md):
  artifact-first platform recommendations derived from both research tracks.
- [reviews/ADVERSARIAL_ACCEPTANCE.md](reviews/ADVERSARIAL_ACCEPTANCE.md):
  adversarial release rubric and rejection criteria.

## Workspace protection

`Jul30Prompt.md` was present as untracked user work before this program began.
It is explicitly outside scope and must remain unmodified.
