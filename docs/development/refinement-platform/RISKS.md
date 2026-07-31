# Risk register

Status: active
Last updated: 2026-07-31

Severity describes damage to soundness or platform usability, not schedule.

| ID | Severity | Risk | Evidence / trigger | Mitigation | Status |
| --- | --- | --- | --- | --- | --- |
| R-001 | Critical | Moist erases generic compound `BuiltinType` at CEK runtime and Scheme symbolic IR mirrors related provenance/type loss | Generic constructors omit parameters; readback/encode infer list/pair/array as Data; empty/tail/nested `mkCons` and `writeBits` obligations cannot be enforced | Recursively type-tagged generic constructors; recursive well-formedness invariant; typed equality/encoding/symbolic tags; exact reviewed port | Open, stop-the-line |
| R-002 | Critical | Checked source is not yet bound to the deployable artifact | Proposal 01 now serializes immutable builtin symbols with reviewed concrete/byte parity, but no exact artifact manifest or corrected Flat symbolic parity exists | Exact artifact manifest; encode/decode/concrete parity; corrected symbolic parity only after W0.2 | Serializer sub-defect mitigated; broader gate open |
| R-003 | Critical | Universal verification claim lacks complete symbolic-outcome coverage | `universal-symbolic-coverage-certified?` is false; no end-to-end `CompleteOutcomes ... evalSym` theorem | Complete theorem only after R-001; axiom audit; generated theorem/revision attestation; negative gates | Open |
| R-004 | Critical | Scheme port can drift from proved Moist semantics | No dependency lock or compatibility artifact | Bind revisions and digests for prelude, policies, kinds, declarations, compiler, and proofs; differential CI | Open |
| R-005 | High | Solver can be impersonated or changed without invalidating results | Mutable complete `z3-command`; solver identity/config absent from cache/report | Structured trusted solver profile, executable digest/version, deterministic settings, config-sensitive cache, fake-solver rejection | Open |
| R-006 | High | A raw SAT model is overstated as a counterexample | No typed model decode, assumption recheck, or CEK replay | Use `violation-model` until exact artifact replay reproduces the same category | Open |
| R-007 | High | Failure categories collapse and send developers in the wrong direction | Compiler rejection, unsupported operation, frontier/fuel, solver failure, unknown, and proof gap are not a closed public vocabulary | Introduce truthful tiered outcomes and structured reason codes | Open |
| R-008 | High | Real Cardano contracts cannot express checked ledger inputs | Only broad runtime kinds; no Datum/Redeemer/ScriptContext/Value schema workflow | Generate codecs/refinements/fixtures from schemas; start with a treasury vertical slice | Open |
| R-009 | High | Bounded symbolic recursion is mistaken for totality | Real validators traverse unbounded lists/maps; current execution is fueled | Preview size bounds; first-class frontier; later proved structural recursion/induction | Open |
| R-010 | High | Cached results survive proof-relevant changes | Cache is definition-oriented and omits solver/compiler/session identity | Split compilation and solver caches; hash effective immutable configuration and all semantic artifacts | Open |
| R-011 | High | Unsupported crypto/Value/new-builtin behavior is modeled unsafely to improve coverage | All 101 names are ledger-live, but the checker models 65 and rejects 36; real-contract demand may pressure unsound stubs for the nine released-but-unimplemented Batch-6 names | Preserve the audited 65/36 checker frontier; report `unsupported-by-compiler` precisely; require versioned concrete, symbolic, costing, and proof semantics before expansion | Open |
| R-012 | Medium | Refinement obligations scale poorly in edit/check loops | Identity produces 13 obligations; SAT launches a second solver; many queries share structure | DAG/evaluation sharing, coupled non-vacuity reuse, one-session model, progress/timing, bounded caches | Open |
| R-013 | Medium | Toolchain and foreign dependencies make results non-reproducible | Chez/Z3/Lean/Zig unpinned; secp library missing; conformance exception formatter breaks on Chez 10 | Pinned setup or compatibility matrix; dependency preflight; structured runner errors | Open |
| R-014 | Medium | Baseline documentation overstates conformance | README says 999/999; vendored suite currently has 1003 cases and observed baseline is 960/1003 | Replace static claim with generated manifest/report and explain dependency/version exclusions | Open |
| R-015 | Medium | Project abstraction grows into a new language before core trust is stable | Broad inspiration from Aiken/Scalus/production protocols | One representative vertical slice; reject whole-protocol port and unrelated syntax until evidence supports extraction | Controlled |
| R-016 | Medium | Excess tests obscure distinct semantics and increase maintenance | Existing suites have thousands of assertions | Enforce test-economy policy and table-driven differentials | Controlled |
| R-017 | High | User work is overwritten in a shared dirty tree | `Jul30Prompt.md` is pre-existing untracked work; multiple agents share filesystem | Explicit protection; inspect status before edits; never stage/modify it; coordinate file ownership | Controlled |
| R-018 | Medium | Two-repository implementation becomes inconsistent during parallel work | Moist must change before/with Scheme port, but repositories have no shared release process | Separate worktrees/agents, compatibility manifest, reviewed merge order, post-merge differential validation | Open |
| R-019 | Critical | `unConstrData` returns a ledger-wrong type and payload in Moist and the Scheme SMT port | Official result is `pair integer (list data)`; Moist/SMT return `PairData (Data.I tag, Data.List fields)` while Scheme concrete is correct; Moist success fixture mismatches | Correct Moist concrete/symbolic result, projections, result kinds, proof families, exact SMT port, and official success/failure fixtures | Open, stop-the-line |
| R-020 | Critical | Verification is not bound to the deployed ledger/builtin semantics profile | UPLC version is treated as sufficient; Variant-E deltas, arrays, builtin-constant casing, phase-1 bounds, recursive BLS/Value exclusion, and the active cost vector are not bound as one profile | Pin Plutus V3/PV11/PLC1.1.0/Variant-E, node/Plutus/evaluator revisions, authoritative costs, bounds, and type allowlist; prove whole-AST preflight completeness against a frozen foundation-axiom allowlist; fully repair arrays/casing and fail closed on nine checker-unsupported names | Open, stop-the-line |
| R-021 | Critical | Value constants bypass the checked type policy by aliasing to Data | Moist text parsing maps `value` to `TypeData`/`Data.Map`; `BuiltinType` and Flat type decode omit official universe tag 13 | Add Moist tag-only Value recognition and reject recursively before payload decode; preserve Scheme concrete Value support while checked symbolic preflight rejects it | Open, stop-the-line |
| R-022 | Critical | Malformed Flat type headers normalize into a different accepted constant | Scheme accepts naked proto list/pair tags and ignores trailing tags in the terminated type vector | Require kind-correct official applications, total tag consumption, canonical byte rejection, and one compact Flat negative table | Open, stop-the-line |
| R-023 | Critical | Public Flat builtin tags disagree with deployed `Flat DefaultFun` | Scheme descriptor-driven encode/decode is wrong at 92–100; Moist encode is wrong at 58–60, 65–67, and 96–100; Moist decode is wrong at 96–100 | D-012 exact official 101-row oracle; seven sparse official-byte decode/name/re-encode rows; paired Scheme/Moist acceptance; preserve 65/36; no local registry as authority | Open, stop-the-line; narrow repair authorized |

## Risk acceptance rules

- R-001 through R-004 plus R-019 through R-023 block any `verified`,
  stable-core, or production-platform claim.
- R-005 through R-010 block a stable refinement-core release.
- R-008, R-009, and an accepted representative fixture matrix block a Cardano
  development-platform claim.
- Controlled means the current fail-closed behavior is acceptable for a
  research preview; it does not mean the feature is complete.
- A passing unit suite does not close a risk unless it exercises the exact
  trust boundary and the validation ledger records the evidence.

## 2026-07-30 workflow-checkpoint risk effect

The exact-identity workflow slice closes no release risk:

- R-006 remains open. Evidence now distinguishes a non-fuel
  expected-UNSAT/actual-SAT `violation-model` from a domain witness or frontier
  model and marks it `not-run`, but no model is decoded, assumption-rechecked,
  or replayed through the concrete artifact.
- R-007 remains open. The additive evidence gives every existing backend
  status, child status, obligation, and limitation a deterministic structure
  for one sealed result, but it does not replace the backend's six-status
  vocabulary or add a reproducible session manifest.
- R-008 remains open. The treasury example is a ledger-agnostic authorization
  relation and commit gate; it has no Datum/Redeemer/ScriptContext schema,
  signer/role validation, value preservation, continuing outputs, mint/burn
  policy, datum evolution, or proved state transition.
- R-012 remains open. Shared-verifier reuse avoids duplicate stable work where
  the backend cache applies, but independent cases still generate their full
  obligation sets and run sequentially.
- R-015 stays controlled. The shipped abstraction is bounded to exact existing
  definitions and predicate inventories; it adds no second term language,
  optimizer, protocol port, clause rewriting, or logical-summary mode.

Workflow fingerprints are explicitly non-cryptographic diagnostic content
identifiers. They do not mitigate R-002, R-004, R-005, or R-010 because they
bind neither an artifact, proof-compatible port, solver session, nor
proof-relevant cache configuration.

## 2026-07-30 interface-entailment risk effect

The accepted D-014 slice closes no release risk:

- R-003 remains open. Only aggregate `verified` establishes the listed
  interface implication, and the missing production coverage theorem keeps an
  otherwise discharged bridge `inconclusive`.
- R-006 remains open. Evidence distinguishes a target
  `interface-gap-model` from an
  `interface-assumption-invalid-model`, records both as unreplayed, and never
  calls either a Cardano transaction or concrete replay.
- R-007 remains open. Obligation origins and complete component subtrees make
  this one result more diagnostic, but the six backend statuses and missing
  session/replay vocabulary are unchanged.
- R-008 remains open. Logical predicate wiring models no Datum, Redeemer,
  `ScriptContext`, UTxO continuity, value/token conservation, continuing
  output, signer rule, or deployment artifact.
- R-012 remains open because each interface adds a complete synthetic bridge
  verification.
- R-015 stays controlled. Wiring is capture-safe, exact, injective variable
  forwarding between distinct cases; arbitrary expressions, self-loops,
  multi-hop flow, protocol ports, and a second term language remain outside
  the accepted slice.

Diagnostic fingerprints, interface evidence, and passing suites do not bind a
solver, proof-compatible compiler port, deployed artifact, or replay, and
therefore do not mitigate R-002, R-004, R-005, or R-010.

## 2026-07-30 decoded-example checkpoint risk effect

The accepted D-015 example slice closes no risk:

- R-003 remains open. Every sound local, workflow, and honest-interface result
  stays `inconclusive` at the production symbolic-coverage gate.
- R-006 remains open. The credential swap exposes an
  `interface-gap-model` with replay `not-run`; it is neither decoded nor a
  runtime/Cardano transaction counterexample.
- R-008 remains open. The treasury and batched-order files accept only
  already decoded/authenticated integer and bytestring fields. They add no
  Datum, Redeemer, `ScriptContext`, `Value`, codec, entrypoint, transaction,
  artifact, or replay model.
- R-009 remains open. Neither kernel traverses ledger collections or adds a
  recursion/termination rule.
- R-015 stays controlled because the wave keeps one treasury and one
  batched-order kernel, explicitly defers CDP, Merkle, insurance, and
  standalone AMM work, and adds no language/framework surface.
- R-016 stays controlled. The examples self-check five treasury and three
  settlement paths plus the two interface outcomes; no test or runner changed.

The initial batched-order wording `interface proof` was rejected and changed
to `interface check`. Passing examples improve teaching and discoverability
only; they do not mitigate R-002, R-004, R-005, R-007, R-010, or any
proof/release risk.

## 2026-07-31 external Batched-AMM evidence intake risk effect

D-016 closes no platform risk. The two accepted external checkpoints improve
the evidence available to future design, but remain outside the Plutuss product
and proof boundary:

- R-002 remains open. The snapshot successor has exact external artifacts,
  manifest recomputation, and two source-only rebuilds, but none is the exact
  artifact produced from a Plutuss refinement session.
- R-004 remains open. The external native compiler and runtime do not bind the
  Scheme symbolic port to the proved Moist semantics.
- R-008 remains open. The checkpoints execute bounded native V3-shaped
  contexts, but supply no accepted Plutuss schema declaration, generated codec,
  validator entrypoint, typed treasury slice, or model replay.
- R-013 remains open. The snapshot review externally pins its exact predecessor
  and Chez-dependent runtime credit, while its public scripts still consume
  that mutable sibling; it does not pin this repository's full toolchain.
- R-015 and R-016 stay controlled. No protocol source or broad AMM example was
  imported, and the recorded matrices remain bounded rather than being counted
  as new Plutuss test coverage.

Batch-tail host execution credit is false. Snapshot semantic parity remains
`semantic_match=false`; verifier-only success and the structural inherited lane
receive no standalone runtime credit. The evidence therefore does not mitigate
R-003, R-005 through R-010, R-019 through R-023, or any stable, production, or
release gate.

## Review prompts

For each risk proposed as closed:

1. What user-visible claim becomes newly true?
2. Which exact artifact/revision/configuration is evidence attached to?
3. What adversarial case would falsify the claim?
4. Was implementation reviewed by a different agent?
5. Did validation avoid unnecessary shallow tests?
6. Did the fix introduce a new assumption or widen the trusted base?
