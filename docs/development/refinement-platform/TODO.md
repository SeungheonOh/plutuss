# Immediate TODO and release gates

Status: active
Last updated: 2026-07-31

Only check an item after evidence is recorded in `VALIDATION_LEDGER.md` and a
different agent has reviewed the implementation.

## Accepted bounded workflow integration

- [x] Add sealed named invariant bundles over exact predicate identities with
  ordered, overlap-free composition and transitive name/identity validation.
- [x] Bind bundles to `requires`, `ensures`, and `errors-when` with exact
  two-way `eq?` coverage of each definition's real clause predicates.
- [x] Add at-least-two-case workflows with unique case/definition identities,
  left-to-right shared-verifier execution, all-case results, and conservative
  aggregate status precedence.
- [x] Add canonical S-expression evidence with ordered child statuses,
  complete obligations, model roles, unreplayed-model labels, no raw query,
  non-cryptographic fingerprint labels, and an explicit no-cross-case-theorem
  limitation.
- [x] Export the workflow/evidence API through `(plutuss refine)` and
  `(plutuss)` without changing backend status or legacy human-report behavior.
- [x] Add one focused 17-check Z3 workflow regression and one ledger-agnostic
  treasury authorization/commit-gate example; keep the example explicit about
  omitted Cardano state/value/context checks.
- [x] Record research and adversarial PASS verdicts, shared-tree full gates,
  exact path hashes, and feature-only patch SHA-256 in the validation ledger.

## Accepted bounded Proposal 03 integration

- [x] Freeze the explicit formula, hygienic lexical variable wiring,
  non-vacuity, six-status reuse, self-contained three-component evidence,
  non-goals, sparse old/result-swap test budget, independent review
  requirements, and adversarial stop-lines in
  [Proposal 03](IMPLEMENTATION_PROPOSAL_03_INTERFACE_ENTAILMENT.md).
- [x] Implement only the bounded Proposal-03 path set without changing
  refinement core/lower/backend/workflow, compiler, Flat, solver, cache, or
  Moist semantics.
- [x] Run the focused four-assertion bridge test, full Refine/SMT suites,
  unchanged examples, evidence-compatibility check, independent product
  review, and adversarial review.
- [x] Record exact hashes, feature-only patch digest, commands, results,
  limitations, and acceptance/rejection verdicts before marking the wave
  complete.

## Accepted bounded Proposal 04 examples

- [x] Freeze the exact decoded treasury and batched-order shapes, honest and
  adversarial interface wiring, current-status expectations, nonclaims, sparse
  checks, and bounded path set in
  [Proposal 04](IMPLEMENTATION_PROPOSAL_04_REFINEMENT_EXAMPLES.md).
- [x] Evolve the treasury workflow example, add the batched-order interface
  example, and add only the frozen user-facing links; do not change product
  semantics or tests.
- [x] Run the three self-checking examples and unchanged full Refine/SMT
  suites, then obtain independent product and adversarial acceptance.
- [x] Record exact final hashes, commands, results, limitations, and both
  verdicts before marking this example wave accepted.

## Accepted external evidence bookkeeping — D-016

- [x] Record the exact external batch-tail and action-22 snapshot-CSE review,
  preaudit, worklog, closure, and package identities in the validation and
  decision records.
- [x] Preserve the bounded labels: batch-tail is N=1 host classification with
  host execution credit false; snapshot is
  `native-action22-cse-projection-v1` with `semantic_match=false`, structural
  inherited `runtime-credit #f`, and no verifier-alone authority.
- [x] Keep every W3/W4 typed Cardano, checked-artifact, model-replay, proof,
  phase-1, budget, deployment, and release item unchecked. Import no external
  protocol source, artifact, example, test, or runner into Plutuss.

## Next example wave — typed Cardano dependency, not started

- [ ] Start no CDP, Merkle, insurance, AMM, or other protocol example until the
  W3 typed Cardano domain layer supplies reviewed schemas/entrypoints and the
  relevant `Data`, `Value`, context, artifact, and replay boundaries. Proposal
  04's decoded kernels do not satisfy that dependency.

## Next bounded composition candidate — not started

- [ ] Design, but do not implement, a separately reviewed self-loop/same-case
  invariant-preservation rule for continuing-state workflows. Proposal 03
  deliberately supports distinct cross-case endpoints only; this item grants
  no product-edit authority.

## Controlled checkpoint — official Flat builtin mappings

- [ ] Obtain focused independent acceptance of
  `stage0/checkpoint-manifest.json`; original Stage 0 remains incomplete,
  nonrelease, and cost-authority-blocked.
- [ ] In an isolated Moist worktree, change only
  `Moist/Plutus/Encode.lean`, `Moist/Plutus/Decode.lean`, and
  `Test/Plutus/FlatBuiltinOrder.lean`; make all 11 encoder and five decoder
  mismatches equal the frozen official order.
- [ ] In an isolated Plutuss worktree, change only
  `src/plutuss/builtins.ss` and
  `Test/SMT/ported/builtin-policy.ss`; extend the existing table-driven
  101-name suite row so all nine descriptor-driven encode/decode mismatches
  equal the frozen official order.
- [ ] Require one table-driven 101-row invariant, the seven sparse
  official-byte decode/name/re-encode rows, unchanged 65/36 and 5/9 sets,
  full `lake build`, `Test/SMT/run.sh`, and `Test/Refine/run.sh`.
- [ ] Accept or reject the two repository states atomically in a separate
  nonrelease attestation; do not overwrite the pre-repair evidence.
- [ ] Keep costs, budgets, restricting mode, typed-semantic/proof work,
  coverage, compatibility, merge/publication, stable, production, and release
  claims forbidden.

## P0 — Semantic and artifact integrity

- [ ] Complete and review the W0.2 profile/inventory spike: pin Plutus
  V3/PV11/PLC1.1.0/Variant-E, node/Plutus/evaluator revisions, the active
  350-entry cost vector and canonical digest, phase-1 bounds, all compound
  consumers, dependent files, theorem names, and the derived 65/36 policy.
- [ ] After the controlled mapping repair, retain R-023 as open until the
  paired attestation is reviewed; do not treat the narrow repair as
  completion of Stage 0 or W0.2.
- [ ] Correct stale builtin Batch availability labels/comments and surfaced
  policy reports to the deployed six-Batch inventory without changing Flat
  tags or builtin indices.
- [ ] Add exact element/component type parameters to generic Moist compound
  `Const` constructors and retain them through parser/Flat, Term, CEK `VCon`,
  constant-case decomposition, builtin unlifting/results, readback, typed
  equality, and encoding.
- [ ] Define the recursive `(Const, BuiltinType)` canonical well-formedness
  invariant and prove every successful ingress/builtin result preserves it;
  recursively reject BLS G1/G2/MLResult and Value types.
- [ ] Add a tag-only Value universe type for text/Flat ingress, remove the
  Value-to-Data alias, and reject direct/nested Value before payload decoding
  in Moist; preserve Scheme concrete Value parsing/codecs while rejecting
  Value only at checked symbolic entrypoints/preflight.
- [ ] Correct official `listData`, `mapData`, and `unConstrData` concrete and
  symbolic results, projections, result kinds, and proof families.
- [ ] Audit and repair all list/pair consumers, including empty/tail/nested
  values, generic `mkCons`, `writeBits`, pair projections, and `mkNil*`.
- [ ] Complete `ConstArray` metadata, canonicalization, text/Flat codecs,
  equality/readback, CEK, `listToArray`/`indexArray`/`lengthOfArray`, symbolic
  values/model conversion, Scheme parity, and preservation/simulation proofs;
  encode/decode official ProtoArray tag 12 and reject the legacy tag-9 form.
- [ ] Make Scheme Flat constant-type decoding kind-correct and total: reject
  naked proto tags 5/6/12, wrong applications, legacy array tag 9, and trailing
  type tags before normalization.
- [ ] Retain `expModInteger`, `dropList`, and the three array operations in the
  supported set only after Variant-E differential/proof gates; keep both MSM
  and seven Value/Coin Batch-6 functions explicitly
  `unsupported-by-compiler`.
- [ ] Implement the exact PV11 builtin-constant casing rules for bool, unit,
  integer, list, and pair, including generic and specialized Data compounds;
  keep Data/array/Value/BLS/bytestring/string non-caseable.
- [ ] Add a whole-AST checked preflight before optimizer or CEK that traverses
  dead, delayed, and unreachable terms; enforce recursive typed-constant
  validity, `defaultUniSize <= 32`, `Constr` field count <= 1024, and builtin
  policy. Keep `Machine.step` checks as defense in depth.
- [ ] Prove a named `preflight ok -> whole-term profile valid` theorem over
  every subterm/policy/bound, freeze the approved Lean foundation-axiom
  allowlist in Stage 0, and require every new theorem dependency to stay
  within it.
- [ ] Mirror exact type tags, well-formedness guards, projections, model
  conversion, and result kinds in the symbolic runtime and Scheme port.
- [ ] Add one compact table-driven matrix for typed empty/tail/nested
  compounds, `mkCons`/`writeBits` mismatch, official Data fixtures, malformed
  metadata, typed equality/roundtrip, full arrays, constant casing, the
  65/36 policy, and accept-at/reject-over phase-1 bounds.
- [ ] Run named theorem `#print axioms` audits plus the full Moist build;
  `Coverage.lean` and the universal certification gate must remain unchanged.
- [ ] Assign a separate Plutuss agent to port only the reviewed Moist
  checkpoint, replace wrong provenance/type expectations, and generate the
  non-self-referential compatibility record.
- [x] Resolve immutable builtin symbol/string names through the validated
  builtin table at the Flat encoder boundary.
- [x] Resolve/validate the descriptor before writing the builtin node tag;
  keep public failure atomic without an AST-wide prevalidation pass.
- [x] Add one compact refined `addInteger` regression covering pre-encode
  `uplc-eval` 41 -> 42; snapshot symbol; identical descriptor/symbol/immutable
  string/mutable string bytes; decoded `machine-run` 41 -> 42; byte-identical
  re-encode; direct mutable-string no-alias; and unknown/invalid stable
  `flat-encode-program` condition/phase failures.
- [x] Reject shared-resolver refactoring, numeric aliases, a builtin matrix,
  snapshot weakening, and edits beyond `flat.ss` plus the focused
  test/harness entry.
- [x] For Proposal 01, require refined concrete CEK ->
  `name->debruijn (refined-function-term ...)` -> Flat encode/decode ->
  concrete CEK plus representation/byte parity.
- [ ] Only after W0.2 Moist typed list/pair repair and its exact Scheme port,
  require checked Flat symbolic parity with that same decoded artifact.
- [ ] Rerun all current Scheme suites, Moist build, plutuz differentials, and
  the full official conformance baseline.

## P1 — Truthful outcomes and reproducible sessions

- [ ] Define the closed public outcome vocabulary from the adversarial rubric.
- [ ] Rename unreplayed SAT `counterexample` results to `violation-model`.
- [ ] Introduce immutable structured solver configuration with executable and
  arguments separated.
- [ ] Record solver version/digest, seed, tactic, timeout, memory/output limit,
  and deterministic/parallel profile.
- [ ] Record Plutuss/Moist revisions, prelude and policy digests, source mode,
  fuel, UPLC/ledger version, contract fingerprint, and Flat digest.
- [ ] Split compile cache from solver-result cache and include all
  proof-relevant configuration in keys.
- [ ] Acquire SAT status and model in one solver session or bind/recheck both
  runs explicitly.
- [ ] Add bounded machine-readable output and a concise human report.
- [ ] Add one fake-solver/config-invalidation adversarial test, not a large
  matrix.

## P1 — Production coverage certification

- [ ] State the exact accepted production `evalSym` fragment after P0 repairs.
- [ ] Complete end-to-end `CompleteOutcomes` including every term form,
  certified builtin, compaction path, and frontier.
- [ ] Connect complete outcomes to the exact universal and violation queries.
- [ ] Run theorem dependency and axiom/admission audit.
- [ ] Generate a compatibility attestation with theorem names, revisions, and
  semantic-policy digests.
- [ ] Make Plutuss consume the attestation; do not hand-edit a certification
  Boolean.
- [ ] Add one negative case per independent proof gate.
- [ ] Demonstrate a non-vacuous supported contract reaches `verified`.

## P2 — Typed Cardano workflow and witness replay

- [ ] Design one schema declaration generating Data codec,
  well-formedness refinement, fixtures, and diagnostic paths.
- [ ] Define one versioned spending-validator entrypoint with parameter,
  datum, redeemer, and context convention.
- [ ] Implement the smallest treasury authorization fixture with malformed
  Data, duplicate/unknown signer, threshold boundaries, and exact errors.
- [ ] Add a project command/config for compile, concrete run, symbolic check,
  Flat artifact/digest, size, fixture budget, and report output.
- [ ] Decode integer, bool, bytestring, and recursive Data model values.
- [ ] Recheck model assumptions/preconditions and replay the exact violation
  category through the roundtripped concrete artifact.
- [ ] Call only a successful replay a `counterexample`.
- [ ] Review the first slice before extracting broader framework APIs.
- [ ] Add batched-AMM and CDP-liquidation fixtures only after acceptance of the
  typed Cardano treasury vertical slice, not the decoded Proposal-04 example.

## P2 — Composition and recursion

- [ ] Define content-addressed module/specification identity and dependency
  evidence.
- [ ] Preserve exact-call fallback and call-by-value behavior.
- [ ] Add explicit collection-size refinements for bounded preview claims.
- [ ] Design a proved structural-recursion/termination rule before claiming
  unbounded ledger-list verification.
- [ ] Keep crypto/BLS/serialization/Value operations precisely unsupported
  until versioned semantics and proof policies are reviewed.

## P2 — CI, packaging, and performance

- [ ] Add one clean-checkout setup/check/artifact-build entrypoint.
- [ ] Pin or explicitly matrix Chez, Z3, Lean/Lake, Zig, and native crypto
  libraries.
- [ ] Repair the conformance runner's Chez 10 exception reporting and add
  dependency preflight.
- [ ] Replace the stale 999/999 claim with generated conformance evidence.
- [ ] Add CI for existing suites, compact oracle matrix, Moist proof audit,
  Flat parity, witness replay, and representative fixtures.
- [ ] Add scheduled full official conformance separately from the fast edit
  loop.
- [ ] Measure cold/warm verification with progress, cancellation, and resource
  ceilings before setting acceptance thresholds.

## Bookkeeping

- [x] Record program charter and explicit success criteria.
- [x] Record repository/architecture baseline.
- [x] Record workstreams, ownership, dependencies, and A/B/C comparison.
- [x] Record durable decisions and proposals.
- [x] Record risks and stop-the-line findings.
- [x] Record baseline commands and observed results.
- [x] Cross-link adversarial acceptance criteria.
- [x] Protect pre-existing `Jul30Prompt.md`.
- [x] Link the research dossier.
- [x] Obtain research and adversarial pre-code acceptance of the current
  Proposal 02 design for staged implementation, not release.
- [x] Update all ledgers for the accepted exact-identity workflow integration
  wave.
- [ ] Update all ledgers after every later implementation/review wave.
