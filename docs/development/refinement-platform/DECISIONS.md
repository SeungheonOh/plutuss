# Decision log

Status: active
Last updated: 2026-07-31

Entries marked **accepted** reflect an existing invariant, an explicit program
constraint, or a correction forced by reproduced behavior. Entries marked
**proposed** require technical-lead acceptance during implementation review.

## Index

| ID | Status | Decision |
| --- | --- | --- |
| D-001 | Accepted | Treat Moist as a correctable semantic/proof oracle, not an unquestionable executable oracle |
| D-002 | Accepted | Preserve a checked compiler boundary and fail closed |
| D-003 | Accepted | Preserve exact refined calls until summary composition is proved |
| D-004 | Accepted | Bind verification to the exact deployment artifact |
| D-005 | Accepted | Repair typed list/pair semantics before production coverage certification |
| D-006 | Accepted | Resolve immutable builtin names at the Flat encoder boundary |
| D-007 | Proposed | Deliver truthful outcomes/session manifests before broad Cardano workflow features |
| D-008 | Proposed | Use one treasury vertical slice before adding a general project framework |
| D-009 | Accepted | Use sparse differential and adversarial tests |
| D-010 | Accepted | Retain exact list/pair type metadata end to end; do not certify an erased-type subset |
| D-011 | Accepted | Bind W0.2 to deployed PV11/Variant-E semantics and the active cost model |
| D-012 | Accepted | Permit only an atomic, provisional official Flat builtin-mapping repair before authoritative Stage 0 |
| D-013 | Accepted | Compose refinement workflows by exact descriptor identity and report only independent-case evidence |
| D-014 | Accepted | Check explicit cross-case interface entailment with hygienic wiring and origin-aware evidence |
| D-015 | Accepted | Teach refinement progression with bounded decoded kernels while keeping ledger claims out of scope |
| D-016 | Accepted | Record external Batched-AMM checkpoints as bounded evidence input without importing platform credit |

## D-001 — Moist is a correctable semantic/proof oracle

Context: Plutuss ports the symbolic compiler and refinement proof boundary from
Moist. A proof is only as useful as the semantics it formalizes. The
`listData`/`mapData` differential shows that Moist currently disagrees with
official conformance and multiple concrete implementations.

Decision: ledger semantics and official conformance are authoritative.
Minimized differential evidence adjudicates implementation disagreements.
Correct Moist and its proofs first, then port the same change to Scheme.

Consequence: no local Scheme workaround or extra provenance flag may preserve
the wrong model merely to keep existing SMT tests green.

## D-002 — Preserve the checked, fail-closed compiler boundary

Context: the current symbolic compiler validates declarations, result kinds,
assertions, source provenance, prelude dependencies, and solver protocol before
queries reach the refinement layer.

Decision: unsupported or malformed inputs stay outside the trusted fragment.
Raw SMT construction, arbitrary solver output, unsupported builtins, and
unresolved paths cannot silently discharge an obligation.

Consequence: new developer tooling may improve diagnostics and manifests but
must not weaken sealed-query or builtin-policy boundaries.

## D-003 — Preserve exact calls until summaries are proved

Context: `refined-call` expands to ordinary UPLC application and therefore
preserves call-by-value behavior. Contract summaries could improve scale, but
an unproved summary may omit divergence, errors, effects, or artifact changes.

Decision: exact calls remain the default and only certified composition path.
A future summary must have an explicit proof-composition rule, stable callee
identity, dependency evidence, and exact artifact binding.

Consequence: formula duplication is an accepted current limitation.

## D-004 — Verify the deployment artifact

Context: verification and Flat deployment remain separate paths. Proposal 01
now lets a refined builtin term traverse the concrete Flat path, but no
artifact/session identity binds that bytevector to the checked symbolic claim.

Decision: the canonical checked unit includes UPLC version, language/ledger
version, normalized UPLC, Flat bytes digest, compiler revisions, contract
fingerprint, and parameter application. Encode/decode/CEK/symbolic parity is a
release gate.

Consequence: a successful check of a text/DSL term cannot authorize a different
Flat artifact.

## D-005 — Semantic parity precedes coverage certification

Context: Moist has extensive compositional coverage lemmas but lacks the
end-to-end production `evalSym` theorem. Independently, current compound
constant semantics erase generic types and `unConstrData` has the wrong ledger
result type.

Decision: repair and review the oracle first. Only then complete
`CompleteOutcomes` for the exact production path and generate a port
attestation.

Consequence: flipping `universal-symbolic-coverage-certified?` or extending
proofs against the current model is rejected.

## D-006 — Resolve builtins at the serialization boundary

Context: refinement snapshots replace mutable builtin descriptors with symbols
for immutability. Flat serialization currently requires a descriptor.

Decision: let the encoder accept either a valid `bdesc` or immutable
symbol/string name, resolve names through `builtin-lookup`, validate the result,
and reject unknown names with a structured error. Resolve before writing the
builtin node tag. The public failure is atomic—`flat-encode-program` returns no
bytevector—and uses stable `who` and phase diagnostics. Keep snapshots
immutable and do not mutate or prevalidate the full AST as a repair pass.

Acceptance evidence for this patch ends at refined concrete CEK ->
`name->debruijn (refined-function-term ...)` -> Flat encode/decode -> concrete
CEK, plus representation and byte parity. Descriptor, symbol, immutable string,
and mutable string encode identically; direct caller-string mutation cannot
alias returned bytes; unknown/invalid objects fail with stable diagnostics.
Checked Flat symbolic parity is explicitly deferred until W0.2 repairs Moist
typed list/pair semantics and the exact repair is ported to Scheme.

Explicit exclusions: no shared-resolver refactor, AST-wide prevalidation,
numeric aliases, builtin matrix, or unrelated product edits.

## D-007 — Make results truthful and reproducible first

Context: the platform currently overloads some result categories, retains raw
model text, permits a mutable shell solver command, and omits proof-relevant
configuration from caches and reports.

Proposal: after or alongside correctness prerequisite W0, make the first
independent DX slice a closed outcome vocabulary, immutable solver
configuration, reproducible session manifest, and config-sensitive cache.

Reason: this improves every later proof, witness, project command, and CI claim
without broadening semantic support.

## D-008 — One Cardano vertical slice before framework generalization

Context: production repositories show recurring typed Data, transaction
context, list/map traversal, state transition, partial arithmetic, and artifact
workflow needs. Porting a full DEX first would obscure trust-boundary failures.

Proposal: implement one small treasury authorization validator with a bounded
context view, exact malformed-Data behavior, Flat identity, manifest, and
decoded/replayed witness. Extract reusable schema/project APIs only from that
accepted slice.

## D-009 — Sparse tests at distinct trust boundaries

Context: the existing suites are already large. The user explicitly requires
conservative test growth.

Decision: add a case only for a distinct semantic constructor, error class, or
trust boundary. Prefer a table-driven list/pair oracle matrix, one refined
builtin serialization regression, one fake-solver/cache case, and one
decode/replay success plus mismatch over copied examples.

## D-010 — Retain exact compound type metadata

Context: the first W0.2 proposal specialized Data lists and pairs but retained
generic CEK type erasure. That leaves empty/tail/nested lists, generic
`mkCons`, `writeBits`, readback equality, and encoding unsound.

Decision: add exact element/component type parameters to generic `ConstList`,
`Pair`, and `ConstArray`, so `VCon Const` retains the
universe transitively without changing every proof shape. Carry matching
dynamic type tags through symbolic values and the Scheme port. Define and prove
one recursive `(Const, BuiltinType)` well-formedness invariant. Specialized
Data payloads are canonical optimizations, not substitutes for metadata.

Alternatives rejected: accepting generic empty lists in Data consumers; a
Data-only certified subset that knowingly retains erased generic types;
provenance flags; a detached type side table; and a root `TypedConst` wrapper
whose extra `VCon` proof churn buys no stronger recursive invariant.

Consequence: W0.2 is larger than the first proposal but supplies a stable basis
for real polymorphic list/pair contracts. It remains staged for review and
rollback, yet lands only as one paired Moist/Scheme semantic unit.

## D-011 — Bind deployed PV11 semantics and active costs

Context: standalone UPLC version, ledger language, protocol version, builtin
semantics, builtin availability, phase-1 limits, and cost model are distinct.
Mainnet protocol 11 deploys Plutus V3, Plutus Core 1.1.0,
`DefaultFunSemanticsVariantE`, all 101 official Flat builtin names, array constants,
and builtin-constant casing. The checker models 65 names and rejects 36.

Decision: W0.2 binds the exact deployed node/Plutus/evaluator revisions and a
synced-node observation of the active 350-entry Plutus-V3 cost vector. It
implements full recursively typed arrays, the exact five caseable constant
universes, and the supported Variant-E delta. A whole-AST checked preflight
runs before optimization or CEK, enforces recursive profile validity and
deployed phase-1 bounds, and rejects the nine released-but-unimplemented
Batch-6 names as `unsupported-by-compiler`. A named theorem proves successful
preflight implies profile validity for every subterm, with dependencies
restricted to a Stage-0-frozen Lean foundation-axiom allowlist.

Alternatives rejected: an unversioned “latest” profile, a provisional
third-party cost digest as authority, partial arrays, Machine-only validation,
and silently treating a ledger-live function as unavailable.

Consequence: the mechanically derived checker policy remains 65/36 only if
the complete array/casing/delta repair and proof gates pass. The nine
unimplemented Batch-6 functions remain explicit checker limitations.

## D-012 — Narrow controlled deviation for official Flat mappings

Context: original Proposal-02 Stage 0 requires an authoritative synchronized
mainnet-node cost capture. That evidence is unavailable, so Stage 0 is
incomplete and R-020 remains open. Independent comparison with the deployed
Plutus `Flat DefaultFun` instance found nine Scheme descriptor/codec
mismatches, eleven Moist encoder mismatches, and five Moist decoder
mismatches. Leaving those mappings wrong corrupts public raw Flat artifacts,
but repairing them is independent of cost-model values and typed-symbolic
semantics.

Decision: authorize only the scope ID
`official-flat-builtin-mapping-repair` under
`stage0/checkpoint-manifest.json`. Correct local mappings to the frozen
official 101-row order and add one table-driven oracle plus seven sparse
official-byte decode/name/re-encode rows. The Scheme and Moist repairs are one
atomic acceptance unit: both must pass their equality, sparse, build, and
existing-suite gates before either is accepted.

The record is `provisional-implementation-only`,
`originalStage0Complete = false`, `authoritativeCostEvidencePresent = false`,
and `releaseEligible = false`. It forbids semantic/proof expansion, costs,
budgets, restricting mode, coverage, compatibility, stable, production,
merge, publication, and release claims.

`(plutuss compile)` remains public legacy and non-refinement-certified. It is
not imported by the checked refinement facade, but it is used by examples and
tools and is therefore neither internal nor unreachable. It stays outside the
refinement/compatibility claim unless separately migrated to the common
checked preflight.

Alternatives rejected: treating Koios as node authority; fixing only one
repository; deriving expected tags from a local registry; renumbering official
tags; expanding unsupported builtins; calling the legacy compiler internal;
or using this exception to begin recursive typed semantics.

Consequences: this decision closes no risk and creates no release state.
Pre-repair evidence remains immutable; a separate paired attestation records
post-repair revisions and results. Any out-of-allowlist product path, changed
65/36 set, failed suite, or unequal official mapping rejects the entire wave.

## D-013 — Exact-identity workflow composition

Context: production Cardano applications split behavior across validators,
policies, order handlers, and state-transition gates. The refinement API could
verify one definition at a time, but it had no safe way to name shared
predicate inventories, validate their use across contract phases, execute a
whole workflow without short-circuiting, or emit complete machine-readable
evidence.

Decision: invariant bundles contain existing sealed predicate descriptor
identities. Composition is ordered and rejects empty/invalid inventories,
overlap, duplicate identities, and ambiguous public names throughout the
transitive bundle graph. A case binds bundles only to `requires`, `ensures`,
and `errors-when`; construction compares the bundle and the definition's
actual clause predicates both ways with `eq?`, deduplicating repeated uses only
for coverage. Clause arguments and multiplicity remain owned and verified by
the definition.

A workflow contains at least two uniquely named cases targeting distinct
definition descriptors. It verifies every case left to right through one
shared verifier. Aggregate precedence is:

```text
invalid > counterexample > dependency-failed >
inconclusive > vacuous > verified
```

The additive evidence view uses canonical S-expressions, preserves every child
status and obligation, distinguishes domain/frontier/violation model roles,
never serializes checked query objects, and labels retained violation models as
unreplayed. Workflow evidence explicitly states
`independent-case-aggregation` and `cross-case-properties-not-proved`.
Descriptor fingerprints are labeled diagnostic, FNV-1a, and
non-cryptographic; they are not solver-run, proof, result, artifact, or
security identities. Existing backend statuses and the human
`refinement-report` remain unchanged.

Alternatives rejected: matching by labels or fingerprints; allowing one
definition to masquerade as multiple workflow cases; treating `returns` as a
predicate phase; rewriting clauses from bundles; short-circuit verification;
claiming a cross-case theorem; emitting raw queries or JSON; inventing solver,
artifact, or replay provenance; and changing the backend, solver, cache, CLI,
or compiler semantics in this slice.

Consequences: multi-definition refinement work is easier to organize and audit,
but this is only independent-case composition. It proves no transaction-state
relationship between cases, binds no deployment artifact or solver session,
decodes no Cardano ledger types, replays no model, and does not unlock
`verified`. R-002 through R-010 and the W0/W1/W2/W3 release gates remain open.

Acceptance evidence: feature-only patch SHA-256
`33b4989885a8f716b03db4f3f51776c5e84044a4a8c9210c6073e43be39cadfb`
over the nine-path workflow slice; focused workflow checks 17/17; full
Refine/SMT suites and both refinement examples pass from the shared worktree;
research product-fit and adversarial release review both returned PASS. Exact
commands and file hashes are in `VALIDATION_LEDGER.md`.

## D-014 — Explicit interface entailment

Context: D-013 verifies workflow cases independently and intentionally proves
no relationship between them. Real multi-validator and state-transition
designs still need an explicit, auditable handoff from one declared output
interface to another declared input interface.

Decision: bind one sealed descriptor to an exact workflow, distinct exact
source and target cases, and a complete injective target-to-source variable
wiring with equal concrete non-`any` kinds and mandatory source-result flow.
For a total source, check both an inhabited declared source pre/post domain and
its implication to the wired target requirements through the existing
verifier. Synthesize wiring as lexical lambda/application, never textual
substitution, so nested target binders cannot capture source variables.

Preserve the existing six backend statuses and aggregate exact source, target,
and bridge results conservatively. Only aggregate `verified` establishes the
listed logical predicate entailment. Evidence is self-contained and records
obligation origins: a target-consequent SAT model is an unreplayed
`interface-gap-model`, while source-assumption totality or kind failure is an
`interface-assumption-invalid-model` and makes no entailment conclusion.
Neither role denotes Cardano execution, ledger continuity, artifact identity,
or concrete replay.

Alternatives rejected: predicate-name/fingerprint/descriptor matching as flow;
textual substitution; arbitrary expression or aliased wiring; vacuous success;
a seventh status; omitted endpoint evidence; treating any bridge SAT as a
target gap; source-body or ledger inference; and changing refinement
core/lower/backend/workflow semantics. Version 1 also excludes self-loop and
same-case preservation as a product boundary, not a soundness requirement.

Consequences: Plutuss can express one explicit cross-case refinement handoff
without inventing a second term language or overclaiming ledger behavior.
Production symbolic coverage remains unavailable, so otherwise discharged
bridges remain `inconclusive`. Artifact/session binding, model replay, typed
Cardano schemas, multi-hop flow, self-loops, and every stable/production/release
gate remain open; no risk is closed.

Acceptance evidence: accepted content-manifest SHA-256
`edfc887f4601b8a783800a9d8443d7961844b71af2fee1fd02ffa11c956f05f9`;
normalized text-diff SHA-256
`c8e7708b3e4238b9ae25ad5c922d2f6146e7845c09953b7a8f20e1a8f80f919b`;
shared canonical binary/full-index diff SHA-256
`5adf0f3388f5d25261d71929d0fff7a2ea02121e2c4d7c90340b743ad3262142`;
focused checks 4/4; full Refine/SMT suites and both examples pass; independent
product/API/evidence and adversarial reviews both returned PASS. Exact
commands, full path hashes, patch-identity distinctions, and protected
controls are in `VALIDATION_LEDGER.md`.

## D-015 — Decoded refinement example progression

Context: the local refinement, workflow, and interface APIs were executable but
the examples did not form a realistic teaching progression. R-008 still
prevents checked Cardano ledger inputs, so porting a DEX, CDP, Merkle, or
insurance protocol would mostly attach Cardano names to untyped arithmetic and
hide missing trust boundaries.

Decision: keep `example-refinement.ss` unchanged as the local
contract/compiler smoke. Evolve the workflow example into an explicitly
decoded treasury preparation/commit kernel with inclusive validity,
authorization, continuing-balance equality, and exact rejection. Add one
decoded batched-order example with route/index association, minimum-return and
expiry rejection, named workflow inventories, an inhabited honest interface,
and a complete injective same-kind result/batcher credential swap that yields
target-consequent `interface-gap-model` evidence. Each script reuses one
verifier and self-checks only its sparse concrete and evidence observations.
No unit test or runner is added.

Alternatives rejected: calling either kernel a validator or ledger model;
expecting `verified`; describing an `inconclusive` interface check as a proof;
using malformed wiring as the adversarial lesson; calling a raw SAT model a
runtime or transaction counterexample; adding a broad example/test matrix; and
adding CDP, Merkle, insurance, or standalone AMM examples before the typed
Cardano domain layer.

Consequences: the three examples now progress from local refinements, through
independent workflow cases and exact errors, to explicit interface checking and
origin-aware gap evidence. They improve discoverability but add no product
semantics. The Cardano-shaped files assume decoded/authenticated integer and
bytestring fields and prove no ledger, artifact, replay, proof-coverage,
stable, production, or release property. R-008 and every existing proof/release
risk remain open. The next protocol-example wave is not started and depends on
the W3 typed Cardano schema/entrypoint layer.

Acceptance evidence: exact four-path feature patch, 34,480 bytes, SHA-256
`2f9aac050bf25d3f6c936756697cdcc34790468bd73f64c9b4d57d20712a909a`.
Final hashes are README
`d76f7532336a451fd1fcc73d8fffca1ea3c1c72cc36108f39953946f25e89d63`,
refinement docs
`5500b2ca4aa28bfa3f8335624b670604331cdb939629a37ea94b203f3d3ae13e`,
treasury
`b42b354df6898d45d729eec48769ed1e7c2f6aae0cffd7f00d39e8c04bcfe946`,
and batched order
`3e0d45560b0dcb5651f77050f954d62373b35bb4a14959812425f93ce29bcb77`.
All three examples and unchanged full Refine/SMT suites passed in the shared
tree. Independent product and adversarial reviews accepted the final patch
after adversarial review stopped the unconditional phrase `interface proof`
and the source changed it to the bounded phrase `interface check`. Exact
commands, counts, scope controls, and review history are in
`VALIDATION_LEDGER.md`.

## D-016 — External Batched-AMM evidence intake

Context: the separate `/home/sho/io/plutuss-protocols` program now contains
independently accepted Batched-AMM batch-tail and native action-22 snapshot-CSE
checkpoints. They are useful concrete design and adversarial evidence, but they
were not implemented through this repository's refinement API, checked
compiler, typed Cardano schema workflow, artifact/session boundary, or replay
pipeline. Treating them as Plutuss product progress would erase that trust
boundary.

Decision: record the two external checkpoints as bounded evidence input only.
The batch-tail claim is exactly N=1 host classification plus inherited native
participant replay, with host execution credit false. The snapshot claim is
exactly `native-action22-cse-projection-v1`, with `semantic_match=false` and
runtime credit bound to the reviewed exporter, exact predecessor identity, and
two independent source-only rebuilds. Preserve their external files and hashes;
do not copy their source into Plutuss, count them as a W3/W4 deliverable, mark a
typed Cardano TODO complete, or promote any semantic, proof, deployment, or
release claim.

Alternatives rejected: calling the host classifier native on-chain
enforcement; calling the integer-transition projection typed semantic-v5
pool-datum parity; treating verifier-only success as standalone runtime
authority; treating external UPLC artifacts as the exact Plutuss checked
artifact; importing a broad AMM example before the W3 treasury slice; and
closing a platform risk from protocol evidence produced outside this product
boundary.

Consequences: the evidence can inform future schema, identity, transaction
composition, hostile-environment, manifest-recomputation, and two-copy replay
design. It does not change product bytes, tests, examples, or runners. W3 and
W4 remain open, as do R-002, R-004, R-008 and every proof, stable, production,
and release gate.

Acceptance evidence: combined native worklog SHA-256
`5f5ba41248ec3cd4549c5535208f0a1488262a086639c8f0585a6ac7bee14e99`.
Batch-tail review/preaudit SHA-256 values are
`4dd795d276fd5bc261cf5fb6d7cdcfc994b665c28e4e7fd28d1341fc2dc59c68`
and
`dd41b3ad310e1bb823773de72dfea99d4391ae35a170f567b2d7d30077d618ca`.
Snapshot review/preaudit SHA-256 values are
`76d9c149b0c0eb5647279abb06209e7f3c64b70a870454d6856b2e97fdf881ac`
and
`0a02ef48dd182852ee1590f0f2b1fedc3a7635bce68d8e7986557510cb2c1c57`;
its release closure and complete package aggregate are
`916b283deda2c57ae955ae2d492ee22da165202a793ac3b45cd53c9bde7cccd3`
and
`18ae1dc1bb950164bb07955f15a2ad4f721aa9114a20f98b323bacb582fb043f`.
The external and D-016 validation details are recorded in
`VALIDATION_LEDGER.md`.

## New decision template

```text
## D-NNN — Title

Context:
Decision or proposal:
Alternatives rejected:
Consequences:
Acceptance evidence:
```
