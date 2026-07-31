# Plutuss Refinement Platform Recommendations

Status: architecture proposal informed by ecosystem and literature research

Research date: 2026-07-29

Post-baseline note (2026-07-30): Proposal 01's refined-builtin serialization
repair is implemented, validated, and accepted. Statements below that say the
encoder “currently” rejects immutable builtin names record the fixed research
baseline; the broader exact-artifact gate remains open.

Companion evidence:

- [Cardano ecosystem audit](CARDANO_ECOSYSTEM_AUDIT.md)
- [Refinement-types literature review](REFINEMENT_TYPES_LITERATURE.md)

## Executive decision

Repair and attest the semantic oracle, then build an **artifact-first
verifier**, not a source-only theorem command.

The identity of executable code must be the ledger Plutus language tag/version
and exact serialized script in the ledger script-hash domain. Source
refinements, symbolic queries, concrete CEK evaluation, budgets, blueprint
schemas, and deployment metadata reference that artifact without becoming part
of its identity.

This is necessary because:

- production Cardano protocols apply parameters and script hashes through
  multi-script dependency graphs;
- transaction-wide and cross-validator invariants dominate real security work;
- serialization and builtin representation choices are observable;
- Moist and Scheme currently disagree with official Plutus conformance for
  typed list/pair/Data builtins; this is a model defect, not a valid source
  provenance distinction;
- at the research baseline, refinement-bearing builtin terms could not
  complete the Flat artifact path (Proposal 01 has since repaired this narrow
  serializer defect);
- universal symbolic coverage is not yet certified.

Until oracle repair, exact-Flat verification, runtime replay, and universal
coverage pass, the platform can truthfully provide violation models, concrete
execution evidence, artifact reproducibility, diagnostics, and coverage
reports. It cannot promote a violation model to a counterexample without exact
CEK replay, or return a universal `verified` result.

## Current baseline to preserve and extend

The existing refinement layer already has several sound design choices:

- sealed immutable descriptors created by `define-refinement` and
  `define/refined`;
- explicit `requires`, `returns`, `ensures`, and error/effect contracts;
- exact-arity refined calls and per-definition fuel;
- validated, sealed query construction before the external solver boundary;
- distinct aggregation for solver/model findings, vacuity, inconclusive,
  invalid, and dependency failure;
- fail-closed universal results.

The current backend still labels raw SAT as `counterexample` without typed
decoding or exact-Flat CEK replay. In the proposed status model that finding is
only a `violation-model`; the existing label is not runtime-validated evidence.

The last point is implemented explicitly: the backend currently sets universal
symbolic coverage certification to false, so an unsatisfiable query is reported
as proof unavailable rather than promoted to a theorem
([backend](../../../../src/plutuss/refine/backend.ss),
[refinement guide](../../../REFINEMENT_TYPES.md)).

Four baseline gaps determine the roadmap:

1. The refinement backend normalizes with the text/DSL query path rather than
   the all-Flat path. Sealed query construction does not make the current
   shell-based solver runner, raw SAT model, or second model interaction a
   trusted proof boundary
   ([backend](../../../../src/plutuss/refine/backend.ss),
   [validated baseline](../ARCHITECTURE_BASELINE.md)).
2. The current Moist model and Scheme port encode source-origin-specific
   `ConstDataList`/`ConstPairDataList` behavior that conflicts with official
   `listData`/`mapData` conformance. Existing provenance tests preserve the
   wrong expectation and must change after the Moist repair
   ([SMT compiler guide](../../../SMT_COMPILER.md),
   [current fixture](../../../../Test/SMT/constant-provenance.ss),
   [validated baseline](../ARCHITECTURE_BASELINE.md)).
3. At the research baseline, immutable refinement snapshots replaced builtin
   descriptors with names while the Flat encoder expected descriptors.
   Proposal 01 has since repaired and validated that narrow serialization
   boundary; exact artifact/session binding remains open
   ([implementation proposal](../IMPLEMENTATION_PROPOSAL_01.md)).
4. The public layer is definition-oriented; it has no project, deployment
   profile, artifact graph, whole-transaction domain model, or structured
   assurance manifest yet.

The recommendations below extend the honest failure behavior already present.
They do not require weakening it to improve the user experience.

## Product shape

```text
Semantic oracle
  official Plutus conformance
    -> repaired Moist model/proofs
    -> exact Scheme port
    -> cross-engine attestation
  |
  v
Plutuss project
  |
  +-- source modules and refinement contracts
  +-- Cardano domain schemas and invariant libraries
  +-- validator/deployment profiles
  +-- ordered parameter and script-hash dependency graph
  +-- focused concrete/emulator/adversarial fixtures
  |
  v
Project compiler
  source -> lowered term -> parameterized term -> exact Flat bytes
       \                                      -> blueprint/schema
        \-> source map and obligation graph   -> script hash
  |
  v
Evidence engine
  symbolic query + checked input values + exact CEK replay + budgets + parity
  |
  v
Content-addressed report
  artifact manifest + obligation matrix + assumptions + evidence + provenance
```

The project report, not a line of solver output, is the main user-facing
artifact.

## Ranked implementation program

### P0.0 — Repair and attest the semantic oracle

**Why first:** exact-artifact verification is meaningless if the verified
semantics are known to be wrong. Official conformance expects well-typed
`(list data)` and `(list (pair data data))` values to work with `listData` and
`mapData`. Moist currently specializes by source origin and fails `mapData`;
the Scheme symbolic port preserves part of that model while the Scheme concrete
CEK accepts the generic typed values.

Implement:

- define canonical typed list/pair semantics from the Plutus specification and
  official conformance fixtures;
- repair Moist's constant representation, CEK builtins, symbolic semantics, and
  affected proofs together;
- port the semantic change exactly to Scheme;
- replace tests that currently bless source-origin-dependent behavior;
- run a compact matrix across official text fixtures, encoded/decoded Flat,
  Moist concrete/symbolic execution, and Scheme concrete/symbolic execution;
- hard-fail every affected verification path until the matrix and port
  attestation pass.

Do not add another provenance flag or a Scheme-only workaround. Text and Flat
are serializations of the same typed UPLC semantics.

Minimum semantic attestation:

```text
plutus_specification/conformance_snapshot
moist_revision
named_semantic_theorems[] + theorem_declaration_digests[]
transitive_proof_dependency_digests[]
no_sorryAx_result + reviewed_axiom_allowlist[]
scheme_revision + exact_port_mapping
typed_container_matrix_digest
supported_builtin_semantics_digest
known_unsupported_frontier
```

The differential matrix validates implementations but is not itself a proof.
The attestation must name the Moist declarations/theorems that justify the
repaired cases, bind their transitive dependency digests, reject `sorryAx`, and
list every remaining axiom for explicit review.

Acceptance criteria:

- empty and nonempty typed Data lists and pair-Data lists agree across every
  matrix lane for `listData`, `mapData`, and the minimal affected list/pair
  operations;
- official `listData` and `mapData` fixtures succeed where specified;
- invalid element types fail for the same semantic reason across engines;
- named semantic theorems and dependency digests cover the repaired cases, with
  no `sorryAx` or unreviewed axiom in their dependency closure;
- the currently incorrect Scheme provenance expectations are removed;
- universal coverage remains disabled.

### P0.1 — One exact-artifact vertical slice

**Why next:** prove that one immutable refined definition can become the exact
artifact evaluated and identified at runtime before building parameter graphs,
blueprint tooling, or project UI.

Implement in order:

1. Land the narrow builtin-name resolver from
   [implementation proposal 01](../IMPLEMENTATION_PROPOSAL_01.md), so an
   immutable refined `addInteger` term can Flat-encode without AST mutation.
2. For that one unparameterized fixture, lower, Flat-encode, Flat-decode,
   re-encode, concrete-CEK evaluate, and calculate the ledger script identity.
3. Emit a small deterministic manifest with separate identities.
4. Only after this passes, add one explicit parameter application edge with its
   exact CBOR bytes and recomputed artifact identity.

Keep identities separate:

```text
artifact_id =
  H(ledger_plutus_language_tag,
    exact_ledger_script_serialization_in_hash_domain)

spec_id =
  H(refinement_schema, source_labelled_obligations,
    domain_library_semantics)

build_manifest_id =
  H(source_revision, compiler/dependency revisions, build configuration,
    ordered parameter inputs, produced artifact_id)

evidence_run_id =
  H(artifact_id, spec_id, semantic_attestation,
    CEK/builtin/cost environment,
    structured_runner/approved_solver/prelude/query configuration,
    bounded_solver_transcript)
```

The manifest records the UPLC program/Flat-payload digest, exact ledger script
serialization digest, ledger language tag, script hash, Flat round-trip digest,
source/compiler/dependency revisions, and—after the unparameterized vertical
passes—one parameter edge. Solver configuration and refinement schema reference
the artifact; they do not redefine it.

Acceptance criteria:

- descriptor, symbol, and equivalent immutable/mutable direct-string inputs
  serialize the same builtin index/bytes;
- the refinement snapshot's canonical symbol encodes without caller repair;
- mutating a direct caller string after the encoder returns neither reveals
  encoder mutation nor alters the returned bytes;
- an unknown or invalid builtin is rejected before that builtin node's tag or
  index is emitted, and the top-level encoder returns no bytevector; this does
  not claim that an internal streaming buffer received no earlier program bits;
- the unparameterized fixture survives encode/decode/re-encode byte equality
  and returns the same result in the concrete CEK;
- artifact identity uses the ledger Plutus language namespace and exact ledger
  script serialization, not merely UPLC version or a source digest;
- changing the script bytes, language tag, or later parameter bytes changes the
  appropriate artifact/build identities;
- no symbolic `verified` claim is enabled by this slice.

**Possible now:** builtin serialization repair, one concrete artifact vertical,
separate identity records, then one parameter edge.

**Blocked:** symbolic artifact verification until P0.0, exact-Flat symbolic
coverage, replay, and universal coverage certification all pass.

### P0.2 — Stable obligation model and truthful status lattice

**Why second:** users must know exactly what was checked and why it did or did
not finish.

Represent every obligation as a stable record:

```text
obligation_id
definition_id
source_range
kind                # requires, returns, ensures, errors-when, dependency
path/branch_label
normalized_formula_digest
dependencies[]
assumptions[]
artifact_id
result
reason
timing/resource statistics
```

Use a non-collapsing result set:

- `verified` — reserved for a universal, exact-artifact, replay/parity-complete
  result;
- `counterexample` — satisfiable model decoded and reproduced on exact CEK;
- `violation-model` — satisfiable declared input values not yet fully decoded
  or replayed;
- `vacuous` — the admitted input domain is empty;
- `inconclusive` — timeout, unknown, symbolic frontier, unsupported semantics,
  representation gap, or missing artifact parity;
- `invalid` — malformed contract or query;
- `dependency-failed` — prerequisite artifact, summary, or assumption failed;
- `unchecked` — intentionally outside the selected profile.

Do not order these as a simple success/failure enum. `Violation-model`,
`counterexample`, `vacuous`, and `inconclusive` carry different engineering
actions. An unreachable branch is a coverage/unused-specification diagnostic,
not whole-contract vacuity.

Add precise reason codes:

```text
unsupported-builtin
unsupported-term
flat-encode-gap
flat-semantic-mismatch
input-representation-gap
model-decode-gap
cek-replay-mismatch
solver-timeout
solver-unknown
symbolic-frontier
empty-admitted-domain
unreachable-specification-clause
unused-assumption
assumption-taint
dependency-failure
```

Acceptance criteria:

- text and JSON outputs contain the same IDs, statuses, and reasons;
- results are deterministic apart from explicit timing fields;
- an unsupported case cannot become a generic success;
- source ranges take the user directly to the relevant refinement clause.

**Possible now:** records, reason codes, violation models, inconclusive results,
invalid/dependency outcomes, and narrow empty-domain diagnostics.

**Blocked:** counterexample promotion until P0.4 replay, and `verified` until all
positive assurance gates pass.

### P0.3 — One deterministic evidence report

**Why:** stable evidence is needed immediately, but a project discovery system,
CLI suite, SARIF/JUnit adapters, cache, and full validator matrix would build
scaffolding on top of a semantic spine that is still being repaired.

For the P0.1 vertical fixture, emit one concise human report and one canonical
deterministic data representation containing:

- separate artifact, specification, build-manifest, and evidence-run IDs;
- semantic-oracle attestation status;
- stable obligation IDs and source labels;
- exact result/reason codes;
- assumptions and unsupported frontier;
- concrete Flat/CEK parity result;
- structured runner, approved solver binary, and prelude identity when a
  symbolic query is present.

Acceptance criteria:

- the human and data forms carry the same identities, statuses, and reasons;
- changing a semantic or build input changes the appropriate identity;
- an unselected or unsupported obligation remains visible;
- the report is sufficient for the vertical fixture's adversarial review;
- no project discovery, broad cache, output adapter, or CI policy layer is
  required in this slice.

### P0.4 — Violation-model capture and exact CEK replay

**Why:** raw SMT models are poor developer feedback and may exploit an encoding
behavior absent from the runtime.

Pipeline:

```text
SAT in the P0.5 checked solver session
  -> (get-value (...)) for ordered declared inputs
  -> decode each refinement kind
  -> validate representation constraints
  -> construct concrete Data/UPLC inputs
  -> execute exact Flat-decoded artifact in production CEK
  -> compare normal/error result with failed obligation
  -> promote violation-model to counterexample only on agreement
```

Prefer checked `(get-value ...)` responses for the explicitly declared inputs
over parsing arbitrary solver-defined functions from `(get-model)`. The values
must come from the same checked query session and be parsed through a
kind-specific literal grammar.

Replay calling convention:

1. Flat-decode the payload named by `artifact_id`.
2. Encode values in the sealed descriptor's declared argument order and exact
   runtime representation.
3. Apply the decoded function to exactly that arity using ordinary UPLC
   call-by-value application.
4. Evaluate with the production CEK named by `evidence_run_id`.
5. Re-evaluate the relevant requires/normal/error refinement predicates through
   checked concrete UPLC semantics, not host-language approximations.
6. Promote only if the concrete artifact outcome reproduces the violated
   obligation. Otherwise retain the violation model and record the mismatch.

Render:

- source clause and path;
- decoded arguments in both typed and Data/CBOR forms;
- required assumptions;
- expected refinement behavior;
- actual CEK result and trace;
- artifact/script hash;
- a one-command replay handle.

If decoding or replay fails, retain the model as a
`violation-model`; do not upgrade it. Counterexample minimization and automatic
fixture writing are follow-on work after replay is stable.

Acceptance criteria:

- integer, Boolean, bytestring, Data, Data-list, and Data-pair models have
  explicit decoders with representability checks;
- any path affected by the typed list/pair semantic defect hard-fails until
  P0.0 is attested;
- replay is deterministic against the artifact manifest;
- a partial decoder never promotes a violation model.

**Possible now:** checked declared-value capture, a staged decoder, the
violation-model distinction, and replay for the P0.1 artifact.

**Blocked:** replay for unsupported values/terms and promotion before P0.0 and
P0.1 pass. Solver-derived promotion also depends on the P0.5 runner.

### P0.5 — Structured no-shell solver runner

This is a gate before any solver result can contribute to `verified`.
Validated/sealed query construction is necessary but does not make a
shell-command runner or arbitrary executable trustworthy.

Implement:

- invoke an approved solver directly with a structured argv vector; never
  construct or interpolate a shell command;
- pin and record the approved binary digest and reported version;
- record argv, solver options, random seed, timeout, memory/process limits, and
  stdout/stderr byte bounds;
- perform `check-sat` and subsequent checked `(get-value ...)` commands in the
  same solver process/session;
- fail closed on launch failure, signal/nonzero exit, timeout, resource/output
  bound, unexpected status, incomplete response, malformed parse, or trailing
  protocol data;
- bind binary/configuration/transcript digests into `evidence_run_id` and cache
  keys.

Add exactly two focused regressions:

1. **Fake UNSAT rejection:** an unapproved executable that prints `unsat` is
   rejected by digest/version policy and cannot discharge an obligation.
2. **Same-session SAT/value:** one small SAT query obtains declared values in
   the same solver process/session and records the bounded parsed transcript.

Do not add a solver matrix in this slice.

Acceptance criteria:

- no shell parses user-, source-, path-, or option-derived solver text;
- only the pinned approved binary/configuration can produce admissible
  evidence;
- a second process or second satisfiability run cannot supply values for the
  first result;
- every exit, parse, and resource-bound failure produces a precise non-success
  reason;
- the complete runner identity is present in evidence and cache records.

### P1.0 — Explicit project manifests and evidence matrix

After the artifact spine exists, add a project layer over sealed refinement
definitions:

- begin with an explicit manifest of modules, validators, policies, profiles,
  and dependencies; defer implicit discovery;
- extend the single parameter edge into a checked acyclic graph;
- show a matrix by validator × branch × invariant × profile;
- run incrementally with content-based cache keys;
- keep deterministic JSON as the canonical interchange format;
- add CLI ergonomics, SARIF/JUnit adapters, and broad CI policies only after the
  core report has stabilized.

Cache key:

```text
H(artifact_id,
  spec_id,
  obligation_formula,
  dependency_certificates,
  semantic_attestation,
  symbolic_prelude,
  approved_solver_binary_digest/version,
  runner_protocol/argv/options/seed/resource_bounds,
  symbolic_bound/timeout,
  CEK/builtin/cost semantics)
```

Acceptance criteria:

- editing an unrelated module preserves valid cache entries;
- changing any semantic input invalidates affected entries;
- every skipped or unselected obligation is visible as `unchecked`;
- project policies can reject new counterexamples, violation models, invalid
  artifacts, vacuity, assumption taint, parity failures, or budget regressions;
- no project headline implies unavailable universal evidence.

### P1.1 — Cardano domain model and refinement library

**Why:** requiring every team to rebuild ledger semantics from raw UPLC lists
would make refinements unusable and error-prone.

Introduce versioned, explicit definitions for:

- `AssetClass`, `Value`, policy/token maps, quantities, and normalization;
- `Transaction`, `Input`, `Output`, `OutputReference`, `Address`, datum and
  redeemer variants;
- script purpose, validity intervals, signatories, mint, withdrawals, and
  reference inputs;
- one-shot/state-thread tokens and continuing-output relations;
- typed datum/redeemer decoders with normal and abnormal contracts.

Prioritize reusable measures and predicates:

```text
quantity(value, asset)
policies(value)
assets_under(value, policy)
normalized(value)
value_conserved(inputs, outputs, mint, fees)
unique_asset(value, asset)
find_unique_input/output(...)
continuing_outputs(...)
resolved_redeemer(...)
interval_before/after/contains(...)
datum_matches_value(...)
```

Design rules:

- state canonicalization requirements explicitly;
- never silently treat arbitrary map/list encodings as normalized;
- separate ledger-guaranteed facts from validator-checked facts;
- publish the supported symbolic fragment and unsupported builtin frontier per
  library version;
- retain explicit UPLC representation choices.

Acceptance criteria:

- the AMM, treasury, batched-order, and decoder fixtures can express their key
  invariants without private ad hoc encodings;
- malformed and noncanonical inputs have explicit abnormal behavior;
- library use cannot change a result from `inconclusive` to `verified` merely
  through an unchecked assumption.

**Possible now:** schemas, explicit predicates, concrete execution, and partial
symbolic coverage.

**Blocked:** claiming full library verification until each primitive is tied to
exact Flat and universal symbolic semantics.

### P1.2 — Transaction/workflow specification harness

**Why:** real EUTxO security properties span scripts and transitions.

Model a protocol workflow with:

```text
state schema
action/redeemer variants
transition precondition
expected consumed state
expected produced state
value/mint relation
normal result
abnormal result
implementing validator branches
deployment profile assumptions
```

Generate a coverage matrix connecting each high-level transition to:

- pure helper obligations;
- validator branches;
- exact script artifacts;
- concrete full-context scenarios;
- adversarial mutations;
- external assumptions;
- progress/liquidity evidence, if any.

Do not initially attempt a monolithic whole-protocol theorem. Start by making
the gaps and connections explicit.

Acceptance criteria:

- a treasury action and batched-order action each map to all involved validator
  branches;
- duplicate satisfaction, wrong index, datum/value mismatch, and wrong
  parameter hash can be represented as focused mutations;
- local validity and protocol progress/fidelity are reported separately.

**Possible now:** schema, traceability, concrete/emulator scenarios, and partial
obligations.

**Blocked:** universal compositional protocol proof until checked summaries and
symbolic coverage exist.

### P1.3 — Dual budgets: on-chain cost and proof stability

**Why:** Plutuss gives users explicit control of UPLC. The useful DX is measured
feedback, not silent optimization.

Track per artifact and representative branch:

- Flat byte size;
- CEK CPU and memory under a pinned cost model;
- call/path attribution where available;
- SMT wall time and a deterministic solver resource count;
- query size, splits, retries, and cache behavior;
- variance across several fixed solver seeds for release-critical obligations.

Support explicit baseline policies:

```text
no script exceeds ledger limit
no fixture grows by > X bytes
no branch CPU/memory grows by > Y%
no proof exceeds resource threshold
no release-critical proof is seed-fragile
```

The tool may suggest explicit sharing, hoisting, query splits, or helper
contracts. It should show the diff and leave the choice to the user.

Acceptance criteria:

- cost comparisons name the exact artifacts and cost-model digest;
- proof-resource comparisons name solver configuration and query digest;
- budget changes never alter source automatically;
- an accepted baseline is explicit, reviewable, and version-controlled.

### P1.4 — Differential and conformance lane

Add a small, high-value parity suite:

- source/DSL evaluation versus Flat-decoded CEK for the supported intersection;
- Plutuss Flat round-trip versus Plutus conformance vectors;
- on-chain versus off-chain datum/CBOR encoders;
- symbolic violation model versus CEK outcome;
- development trace build versus release build;
- optional comparison against another ledger-compatible evaluator.

This lane supplies regression evidence but does not replace a proof of compiler
correctness.

Acceptance criteria:

- typed list/pair/Data verification paths hard-fail until P0.0 repairs the
  semantic defect; there is no "expected divergence" production mode;
- every fixed divergence receives one minimal regression fixture;
- no broad random corpus is added without a shrinking and triage strategy.

### P2.1 — Checked modular summaries and proof certificates

Once exact-artifact verification works, add content-addressed summaries:

```text
module/artifact digest
exported pre/post/error contracts
proof dependencies
assumptions
semantic/prelude/solver configuration
coverage frontier
certificate/result digest
```

Importing a summary must validate its artifact and dependency digests. A summary
with assumptions taints its clients. This enables scalable project verification
without re-solving every helper, but must not become an unchecked `assume`.

### P2.2 — Structural recursion, termination, and recursive data

Replace arbitrary fuel-only reasoning for supported recursive definitions with:

- explicit structural-decrease checks;
- user-selected termination metrics where structure is insufficient;
- bounded mode that remains visibly `inconclusive` beyond its bound;
- reusable recursive measures for lists, maps, and authenticated structures.

Merkle and batched-order fixtures are the proving ground. Do not generalize the
feature before those examples demonstrate usable diagnostics.

### P2.3 — Protocol composition and resource refinements

Only after checked summaries and workflow traceability are stable:

- compose state-transition invariants across multiple validators/policies;
- add resource/asset-flow refinements;
- express trace invariants and selected progress/liquidity obligations;
- relate high-level transition models to exact script artifacts.

This is a long-term research feature, not an appropriate prerequisite for the
first useful platform release.

## Assurance profiles

Profiles describe evidence coverage, not marketing tiers.

| Profile | Required evidence | Permitted headline |
| --- | --- | --- |
| `execute` | exact artifact builds; selected concrete CEK fixtures pass | "Concrete fixtures passed" |
| `replay` | `execute` plus every promoted counterexample is decoded/replayed; undecodable SAT results remain violation models | "Promoted counterexamples runtime-validated" |
| `evidence` | `replay` plus P0.5-bounded symbolic results and explicit gaps/assumptions for attested semantics | "Refinement evidence collected; listed gaps remain" |
| `artifact-verified` | Moist↔Scheme theorem/dependency/axiom attestation, P0.5 structured no-shell approved-solver evidence, exact Flat symbolic coverage, universal obligations, empty-domain/dependency checks, and no unapproved taint | "This artifact is verified for the listed obligations" |
| `protocol-evidence` | multiple artifact certificates plus workflow/fidelity mapping and declared progress evidence | "Protocol evidence covers the listed transitions/properties" |

The first three can be useful before universal coverage. The latter two must be
unavailable—not merely yellow—until their gates exist.

## Staged fixture and workflow matrix

The first wave has four fixtures:

| ID | Fixture | Refinement/compiler concern | Expected evidence |
| --- | --- | --- | --- |
| O1 | Typed Data-list/pair oracle | canonical `listData`/`mapData` behavior | official text/Flat, Moist/Scheme concrete/symbolic attestation |
| A1 | Refined `plus-one`, then one parameter edge | immutable builtin serialization and exact artifact identity | encode/decode/re-encode, CEK, ledger-language script identity |
| R1 | Partial AMM arithmetic helper | legal domain, fee/rounding relation, normal/error behavior | violation model, exact CEK, small budget baseline |
| B1 | Bounded recursive batch | supported case and unsupported continuation | explicit `inconclusive/symbolic-frontier` |

After the compiler spine passes, add two Cardano workflows:

| ID | Fixture | Workflow concern | Expected evidence |
| --- | --- | --- | --- |
| W1 | Treasury transition | threshold/time/value/datum relation | full context and transition mapping |
| W2 | Batched order | index association and double satisfaction | multi-script context and one exploit mutation |

Defer Merkle update/root relations until structural-recursion work begins. Its
on/off-chain and CBOR differential is valuable, but it is not a first-wave
acceptance fixture.

Adversarial mutations should be sparse and motivated:

- change an input/output or redeemer index;
- duplicate a satisfying input;
- preserve datum but change value, and vice versa;
- mint under an unauthorized policy or quantity;
- move the validity boundary by one unit;
- change constructor/list/pair encoding;
- reorder or alter one deployment parameter.

Add a new fixture only when it covers a new semantic boundary, reproduces a
real defect, or protects a difficult path.

## Suggested delivery milestones

### Milestone A — Semantic oracle repair

Deliver P0.0 and O1. Repair Moist first, port the exact change to Scheme, replace
incorrect provenance expectations, and record the cross-engine attestation.
Every affected verification path remains disabled until this passes.

### Milestone B — One artifact spine

Land the already-scoped immutable builtin serialization fix, then deliver A1
for one unparameterized artifact. Add one parameter edge only after the first
vertical passes. Emit the separate artifact/spec/build/evidence identities and
the minimal P0.3 report.

### Milestone C — Violation models and replay

Deliver the P0.5 structured runner and its two regressions, then checked
same-session `(get-value ...)` capture and staged decoding for the core kinds.
Perform exact CEK replay for R1. Preserve every partial or mismatched result as
a violation model. Use B1 to demonstrate truthful `symbolic-frontier`.

### Milestone D — Cardano workflow slice

Add the minimum domain library and explicit project/workflow schema needed for
W1 and W2.
Exercise whole `ScriptContext`, parameter dependencies, and exploit mutations.

### Milestone E — Exact-artifact universal path

Close remaining exact-Flat symbolic coverage gaps. Add empty-admitted-domain,
dependency, assumption, Moist↔Scheme theorem/axiom attestation, and structured
solver-runner evidence gates. Enable `verified` only for the supported, fully
covered artifact subset.

### Milestone F — Composition

Add the deferred Merkle fixture, checked summaries, structural recursion, and
then selected multi-validator transition certificates.

Each milestone should end with an adversarial review of:

- whether a status overstates evidence;
- whether the proved term is the deployed term;
- whether assumptions or unsupported semantics are hidden;
- whether every promoted counterexample replays;
- whether added tests protect difficult paths rather than inflate counts.

## Explicit non-goals

- No broad automatic optimizer. Offer cost evidence and explicit suggestions.
- No source-only `verified` badge.
- No source-origin flag that preserves the incorrect typed list/pair model.
- No hidden `assume`, silent unsupported-builtin fallback, or solver-unknown
  success.
- No hand-maintained parallel SMT model of contract behavior when the compiler
  can derive obligations from the executable artifact.
- No monolithic whole-protocol query as the first composition mechanism.
- No enormous generated test suite without shrinking, ownership, and a
  distinct semantic purpose.
- No claim that validity alone proves protocol liquidity or model fidelity.

## Strongest immediate architectural proposal

First repair the Moist semantic oracle and attest its exact Scheme port against
official conformance. Then define:

```text
artifact_id =
  H(ledger Plutus language tag/version,
    exact ledger script serialization in the script-hash domain)
```

Make `artifact_id` the executable-code foreign key for every other platform
record, while keeping `spec_id`, `build_manifest_id`, and `evidence_run_id`
separate. UPLC/Flat payload digests remain manifest fields; refinement schemas
and solver options do not redefine deployed code.

That single decision gives the remaining work a sound shape:

- source maps explain where an artifact obligation came from;
- manifests explain how the artifact was built;
- queries state which artifact semantics they model;
- CEK replay tests the same artifact;
- budgets measure the same artifact;
- blueprints and script hashes identify the same artifact;
- workflow matrices connect high-level transitions to exact artifacts;
- caches invalidate when the artifact or semantic environment changes.

If the compiler cannot produce or symbolically cover that artifact, the platform
still returns useful evidence—but it returns `inconclusive`, never a theorem
about a neighboring representation. If the oracle attestation is missing or
fails, affected paths hard-fail before artifact verification begins.
