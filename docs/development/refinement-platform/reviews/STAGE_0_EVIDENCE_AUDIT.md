# Stage 0 evidence and manifest adversarial audit

Status: conditional implementation gate; authoritative cost evidence missing
Review scope: Proposal 02 Stage 0 only
Review date: 2026-07-30
Moist baseline: `7030ca37e315b3f270fd99035449a41de2e71331`
Plutuss baseline: `c8d57678c4c18854daf3ec4998d6eb0da6c8797e`

## Ruling

Stage 0 is not complete as originally specified because this environment has
no synced mainnet node, `cardano-cli`, or node socket. Repeated Koios responses
are useful corroboration, but they are not an authoritative local-node
observation.

This does not block isolated, non-publishable work on the denotational
recursive-type, Flat, CEK, symbolic, and proof repair. It does block:

- an authoritative Stage-0 status;
- merge or publication of W0.2 as a supported platform state;
- budget, cost, or restricting-mode conclusions;
- acceptance of the final compatibility manifest;
- closing R-020; and
- any stable, production, verified, or release claim.

The provisional checkpoint must say `implementation-only` and
`releaseEligible = false`. It must not call the known Koios digest
authoritative or hard-code it as an expected mainnet value. A later
synced-node observation is a mandatory replacement gate. If that observation
differs, every cost-dependent result is invalidated and rerun; denotational
work survives only if it did not embed or depend on the provisional vector.

## Deployment and source identities

Record distinct commit and tree identities instead of collapsing them:

| Role | Identity |
| --- | --- |
| cardano-node 11.0.1 annotated tag object | `704cd2e4c2ffa84cc2fb4a54ba98b849054baa9c` |
| cardano-node 11.0.1 peeled commit | `97036a66bcf8c89f687ae57a048eecc0389977ef` |
| node-linked Plutus 1.63 release commit | `f92b7d7d82622a26caf456a6be33859f697e2cfc` |
| Plutus `1.63.0.0` tag commit | `ac40fae4dea9dcad51b38a9c5c48148655cb13a2` |
| common Plutus source tree | `06ecf914b4a9ac66b3c8c932f7c65eaf60a01311` |

The two Plutus commits have the same parent and tree but different commit
metadata. `git diff --quiet` confirms content identity. The manifest therefore
uses the node-linked commit for deployment provenance, the tag commit for
release identity, and the common tree for semantic source identity. It must
never say that the commits themselves are identical.

Pin these semantic-source blobs from the common tree:

| Path | Git blob |
| --- | --- |
| `plutus-core/plutus-core/src/PlutusCore/Default/Universe.hs` | `6989b89fd4250573d5b8360b02ebefa911159b8e` |
| `plutus-ledger-api/src/PlutusLedgerApi/Common/Versions.hs` | `281be0622faa5ec861c7c2d690f0a84d7e2c52ac` |
| `plutus-ledger-api/src/PlutusLedgerApi/Common/ProtocolVersions.hs` | `f1ba418f6c9991abaeeb971cb922f3c0a5e3b249` |
| `plutus-ledger-api/src/PlutusLedgerApi/V3/EvaluationContext.hs` | `c6c4a3e60548e13f7084ec96a7a7db268b1e7315` |
| `plutus-ledger-api/src/PlutusLedgerApi/Common/SerialisedScript.hs` | `7987bec5bd711a2eb670b6387ac399c225b5d821` |

The later conformance candidate
`77f200046d16ba7d06f396193b0dd085a5bbbedb` has tree
`8f684b594efa16a8c553eaba3d1621b3d0e80b40`. It remains fixture input, not
semantic authority. Store the complete changed-file list and audited
expected-result disposition for its 322-file conformance delta.

## Required manifest fields

The machine-readable record needs the following logical fields. Exact JSON
spelling may vary once, then becomes schema-versioned and immutable.

### Record and authority

- schema name and integer version;
- record status: `provisional-implementation-only` or `authoritative`;
- `releaseEligible`, which is false for the provisional record;
- creation time in UTC and generating command revision;
- evidence authority per field, not one misleading record-wide label;
- explicit missing-authority reasons and release blockers; and
- canonical JSON rules, duplicate-key rejection, key ordering, UTF-8, decimal
  integers, and final-newline policy.

### Network and ledger profile

- network `mainnet`;
- van Rossem enactment transaction, epoch 644, slot 192,844,800, and enactment
  timestamp;
- protocol major 11;
- ledger language Plutus V3;
- ledger-admitted Plutus Core versions 1.0.0 and 1.1.0;
- Plutuss target Plutus Core 1.1.0;
- `DefaultFunSemanticsVariantE`;
- `defaultUniSize <= 32`;
- `Constr` field count `<= 1024`;
- exact official universe tags and type-application grammar;
- exact five caseable universes and branch rules; and
- exact non-caseable universes.

### Repository and evaluator provenance

- all node tag/commit and Plutus commit/tree/blob identities above;
- evaluator executable/container identity and counting/restricting mode;
- Moist commit and tree, dirty-state Boolean, remote identity, and parent;
- Plutuss baseline/parent, final external-attestation slot, dirty-state
  Boolean, and remote identity;
- `plutuz` submodule commit
  `33b812dbcf88f6851286e54cb93a4a443353f94c`;
- candidate conformance commit/tree, deployed-source commit/tree, delta digest,
  and per-fixture authority disposition;
- Lean, Lake, Chez, Z3, Zig, and native-library identities; and
- `lean-toolchain`, `lakefile.lean`, `lake-manifest.json`, and submodule
  digests.

The host/default Lean selected in the Plutuss directory is Lean 4.32.2 commit
`f3b06c705e6c85f5314019d5d3baab0fec5b580c`, with Lake 5.0.0 at that
revision. It is not the Moist proof toolchain. Moist's pinned
`lean-toolchain` selects Lean 4.24.0 commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and Lake
`5.0.0-src+797c613`; every build and axiom record must identify that actual
toolchain. Other observations are Chez 10.0.0, Z3 4.13.3, and Zig 0.15.2.
The Lake manifest currently pins Blaster `844622b7be5a87f754ec8ce2fecfe35f87d95fad` and sc-fvt
`22607eb8c5e907781c5e7a55c0d0d098773ed175`; record resolved revisions, not
only the `staging` input names in `lakefile.lean`.

### Active costs

- authority status and source kind;
- observation timestamp, mainnet tip hash, slot, block, epoch, and sync state;
- raw tip JSON and raw protocol-parameters JSON with SHA-256;
- exact ordered `.costModels.PlutusV3` vector and entry count 350;
- compact decimal JSON bytes and final-newline policy;
- SHA-256 of exactly those bytes;
- exact Plutus V3 `ParamName` order and its source/digest;
- mapping proof from every vector position to `ParamName`;
- node, CLI, evaluator, and container identities; and
- corroborating observations in a separate, explicitly non-authoritative
  array.

The two Koios observations and
`6b74a19b00bcca178a4c723c0ce871d41fc5c5a417d738798faea60930961b4e`
belong only in that corroboration array.

### Builtin and universe policy

- ordered 101-name ledger enumeration with name/index pairs and digest;
- ordered 65-name checked set and ordered 36-name rejected set;
- proof/check result that the sets are unique, disjoint, and their union is
  exactly the ledger enumeration;
- the five supported Batch-6 names;
- the nine live Batch-6 names reported as `unsupported-by-compiler`;
- exact rejected reason per unsupported name;
- recursive checked type allowlist;
- direct and nested BLS/Value exclusions;
- array tag 12 and Value tag 13;
- rejection of legacy array tag 9, naked proto tags 5/6/12, wrong-kinded
  applications, and trailing type tags; and
- digests of the concrete, symbolic, Flat, casing, policy, and result-kind
  implementations.

### Preflight and semantic surfaces

- exact fully-qualified Lean preflight definition;
- exact Scheme preflight procedure;
- source file, source digest, and normalized declaration/type digest for each;
- exact entrypoint inventory that invokes it;
- call-order evidence showing preflight precedes optimization, CEK, and
  symbolic evaluation;
- exact recursive type/canonicality/profile predicates and digests;
- exact phase-1 bound predicates and digests;
- exact named Lean completeness theorem and statement digest;
- the theorem's reported axiom dependencies;
- the compiler-reported source/declaration dependency closure;
- the complete Moist semantic file inventory;
- the complete Scheme semantic file inventory; and
- an explicit disposition for every lower-level or legacy bypass.

The manifest checker must reject a missing entrypoint, an unlisted semantic
file, a changed declaration statement, or a changed source digest. A theorem
name alone is insufficient because it can be changed to prove a weaker or
vacuous proposition.

### Proof and coverage record

- exact Lean version and resolved Lake dependency revisions;
- approved foundation allowlist, exactly
  `propext`, `Classical.choice`, and `Quot.sound`;
- sorted fully-qualified theorem-root list and digest;
- normalized statement/type digest for every root;
- exact `#print axioms` output for every root and digest;
- source/import/declaration dependency closure and digest;
- explicit zero counts for project axioms, `sorry`, `admit`, and `sorryAx`
  within that closure;
- `Test/SMT/AxiomAudit.lean` digest;
- `Moist/SMT/Soundness/Coverage.lean` digest;
- Scheme `universal-symbolic-coverage-certified? = #f`, its source digest, and
  `coverage-enabled = false`; and
- evidence that no W0.2 diff changes either coverage gate.

Do not scan the whole Moist repository and call the resulting false positives
the theorem audit. Unrelated experimental/on-chain test files currently
contain admitted declarations. Conversely, do not scan only changed files:
the exact transitive dependency closure of each accepted root is controlling.

### Test and compatibility evidence

- sparse-matrix schema, case IDs, fixture sources, expected-result authority,
  commands, exit status, and output digest;
- full build and existing-suite commands/results;
- concrete/reference differential command and evaluator identity;
- counting-mode versus restricting-mode classification;
- exact Flat byte vectors used by the canonicality row;
- Moist and Plutuss checkpoint commits/trees and semantic-surface digests;
- compatibility-checker revision and result;
- `coverage-enabled = false`; and
- explicit release blockers that remain.

The manifest excludes its own digest. Final Plutuss commit and artifact
identity belong in an external release attestation.

## Moist proof inventory

### Current baseline

`Test/SMT/AxiomAudit.lean` currently contains 132 guarded
`#print axioms` roots. At the pinned baseline:

```text
taskset -c 0-7 env LEAN_NUM_THREADS=8 lake env lean Test/SMT/AxiomAudit.lean
exit 0
approved union: [propext, Classical.choice, Quot.sound]
```

The root list must be extracted, sorted, committed as evidence, and hashed.
The current unsorted source-order extraction has 132 names and SHA-256
`bc2e0d2d9906f107dcf0cb346350a339ebb606b47404645a96351c63143b9113`.
That observation is a baseline only; the isolated implementation checkpoint
must regenerate it.

The controlling aggregate roots already include:

- `Moist.SMT.UPLC.Soundness.GroundBuiltin.evaluateStackArguments_eq_value_iff`;
- `Moist.SMT.UPLC.Soundness.GroundBuiltin.evaluateStackArguments_eq_error_iff`;
- `Moist.SMT.UPLC.Soundness.GroundBuiltin.evaluateStackArguments_eq_deferred_iff`;
- `Moist.SMT.UPLC.Soundness.constListBranches_complete_for_toCek`;
- `Moist.SMT.UPLC.Soundness.compactOutcomes_active_ok`;
- `Moist.SMT.UPLC.Soundness.compactOutcomes_active_error`;
- `Moist.SMT.UPLC.Soundness.compactOutcomes_active_timeout`;
- `Moist.SMT.UPLC.Soundness.compactOutcomes_complete`;
- `Moist.SMT.UPLC.Soundness.builtinOkSoundAllowed`;
- `Moist.SMT.UPLC.Soundness.builtinErrorSoundAllowed`;
- `Moist.SMT.UPLC.Soundness.evalBuiltinSym_active_ok`;
- `Moist.SMT.UPLC.Soundness.evalBuiltinSym_active_error`;
- `Moist.SMT.UPLC.Soundness.evalSym_activeOk_sound`;
- `Moist.SMT.UPLC.Soundness.evalSym_activeError_sound`;
- `Moist.SMT.UPLC.Soundness.evalSym_okResultKindCond_sound`;
- `Moist.SMT.UPLC.Soundness.SolverInputModel.expressionEvaluates`;
- `Moist.SMT.UPLC.Soundness.declarationsInputSafe_decodes`;
- `Moist.SMT.UPLC.Soundness.CertifiedZ3Model.environmentDecodes`;
- `Moist.SMT.UPLC.Soundness.GeneratedInput.representable`;
- `Moist.SMT.UPLC.Soundness.GeneratedInput.representable_resultKind`; and
- the checked/query soundness roots already enumerated in
  `Test/SMT/AxiomAudit.lean`.

### New roots that Stage 0 must name before implementation

Freeze one fully-qualified declaration name and statement schema for each
logical ID below. The names do not exist at the baseline and cannot be filled
in retrospectively:

1. executable recursive typed-constant validation is propositionally exact;
2. text construction produces a valid canonical typed constant;
3. Flat decode produces a valid canonical typed constant;
4. expected-type-directed encode/decode preserves type and exact bytes;
5. readback and typed equality preserve/distinguish recursive types;
6. every successful checked preflight entails whole-term profile validity;
7. preflight validity covers dead, delayed, and unreachable constants,
   builtins, `Constr` fields, and both phase-1 bounds;
8. symbolic encode/model decode preserves recursive type tags;
9. compaction preserves recursively typed value interpretation;
10. each changed compound builtin has named success, error, and
    well-typed-result preservation roots;
11. exact `unConstrData` success and failure;
12. array success, bounds failure, homogeneity failure, and type
    preservation;
13. `dropList` empty-result type preservation;
14. `mkCons` and `writeBits` type-mismatch failure;
15. unit, bool, integer, list, and pair constant-case success/error roots;
16. non-caseable Data/array/bytes/string constant-case error roots; and
17. top-level success/error simulation after the repair.

For existing changed builtins, retain and audit the individual pairs
`evalBuiltinSym_active_ok_<Builtin>` and
`evalBuiltinSym_active_error_<Builtin>` as well as the two aggregate
dispatchers. The affected names include:

```text
FstPair SndPair ChooseList MkCons HeadList TailList NullList
ConstrData MapData ListData UnConstrData UnMapData UnListData
MkPairData MkNilData MkNilPairData WriteBits DropList
IndexArray LengthOfArray ListToArray ExpModInteger
```

New constant-casing proofs must not hide only under the large mutual
simulation theorem. Give the five caseable families and the non-caseable error
path stable named roots so their statement and axiom digests can be reviewed
directly.

### Mandatory Moist source closure

At minimum the generated closure must include:

- `Moist/Plutus/Term.lean`, `DecidableEq.lean`, `Decode.lean`, `Encode.lean`,
  `Pretty.lean`, and `PrettyHuman.lean`;
- `Moist/CEK/Value.lean`, `UplcParser.lean`, `Machine.lean`,
  `Builtins.lean`, `Readback.lean`, and `DecidableEq.lean`;
- `Moist/SMT/Compiler/Validation.lean`, `GroundBuiltin.lean`;
- every file under `Moist/SMT/Compiler/UPLC` that defines declarations,
  values, projections, evaluation, prelude, compaction, queries, or result
  kinds;
- `Moist/SMT/Semantics.lean`, `Render.lean`, and `DagRender.lean`;
- `Moist/SMT/Soundness/Foundations.lean`,
  `InputRepresentability.lean`, `ResultKinds.lean`,
  `ListCertificates.lean`, `SolverInput.lean`, `Compaction.lean`,
  `GroundBuiltin.lean`, `BuiltinSuccess.lean`,
  `BuiltinFailureLemmas.lean`, `BuiltinFailureProofs.lean`,
  `Simulation.lean`, and every imported proof dependency; and
- the verified BigStep/ExactBigStep and other declaration dependencies
  reported for the accepted theorem roots.

A constructor grep is only a discovery aid. `Const.rec`, wildcard matches, and
derived cases can depend on the changed representation without containing a
constructor name. `lake build` plus the recorded theorem dependency closure is
the final inventory gate.

## Scheme entrypoint inventory

Every production path below must reach one whole-AST checked preflight before
symbolic evaluation:

- `src/plutuss/smt/compiler/checked.ss`:
  `compile-checked`, `compile-with-assertions-checked`,
  `compile-assertions-satisfiable-checked`,
  `compile-assertion-queries-checked`, both `compile-uplc-query-*` checked
  forms, both unresolved diagnostic forms, both asserted-term forms, and all
  result-program/result-satisfies forms;
- `src/plutuss/smt/compiler.ss`: all `smt-compile*`,
  `smt-compile-flat*`, query, and solver conveniences;
- `src/plutuss/refine/backend.ss`: `compile-query-at`,
  `compile-query-bundle`, `compile-unresolved-query-at`, and
  `compile-unresolved-query-bundle`; and
- all assertion terms and declaration-carried values, not only the target
  term.

Ingress and semantic digests must cover:

- `src/plutuss/flat.ss`;
- `src/plutuss/builtins.ss`, `machine.ss`, and `cost-table.ss`;
- `src/plutuss/smt/syntax.ss`;
- `src/plutuss/smt/compiler/value.ss`, `evaluation.ss`, `validation.ss`,
  `declarations.ss`, `prelude-forms.ss`, `prelude.ss`, `compaction.ss`,
  `query.ss`, and `checked.ss`;
- `src/plutuss/smt/compiler.ss` and `src/plutuss/smt.ss`; and
- `src/plutuss/refine/core.ss`, `lower.ss`, and `backend.ss`.

`src/plutuss/compile.ss` is a concrete bypass risk: it exports the older raw
`uplc-symbolic-compile`, `sym-eval`, `eval-sym`, builtin, projection, and
script paths without the checked production boundary. Stage 0 must choose and
record one disposition:

- migrate it to the same recursive typed representation and preflight;
- make it an explicitly unsupported internal/legacy surface unreachable from
  the public refinement/compiler facades; or
- remove the public production claim that includes it.

Silently omitting its digest or assuming callers will not import the library is
not acceptable. Low-level compiler sublibraries may remain proof-free
implementation modules, but the manifest claim must precisely name the
checked facades and prove that `(plutuss refine)` routes only through them.

## Reproducible commands

Run from clean isolated worktrees. Store command, tool identity, stdout,
stderr, exit status, elapsed time, and output digest.

```sh
git status --porcelain=v2
git rev-parse HEAD HEAD^{tree}
git submodule status
git config --get-regexp '^remote\..*\.url$'
```

```sh
lean --version
lake --version
chez --version
z3 --version
zig version
sha256sum lean-toolchain lakefile.lean lake-manifest.json
```

```sh
taskset -c 0-7 env LEAN_NUM_THREADS=8 lake build
taskset -c 0-7 env LEAN_NUM_THREADS=8 \
  lake env lean Test/SMT/AxiomAudit.lean
```

Extract the exact guarded root inventory without trusting a handwritten
count:

```sh
perl -0777 -ne \
  'while (/#print axioms\s+([A-Za-z0-9_.?]+)/g) { print "$1\n" }' \
  Test/SMT/AxiomAudit.lean
```

Review project admissions only over the recorded dependency closure. A match
requires source inspection because comments also contain these words:

```sh
rg -n '\b(axiom|sorry|admit|sorryAx)\b' <manifest-source-closure>
```

Verify the Plutus identity distinction:

```sh
git show -s --format='%H %T %P %aI %cI %s' \
  f92b7d7d82622a26caf456a6be33859f697e2cfc
git show -s --format='%H %T %P %aI %cI %s' \
  ac40fae4dea9dcad51b38a9c5c48148655cb13a2
git diff --quiet \
  f92b7d7d82622a26caf456a6be33859f697e2cfc \
  ac40fae4dea9dcad51b38a9c5c48148655cb13a2
```

Scheme baseline and later port gates:

```sh
chez --script Test/SMT/ported/builtin-policy.ss
Test/SMT/run.sh
Test/Refine/run.sh
chez --script example-refinement.ss
```

The future authoritative cost capture must run a version-pinned
`cardano-cli` against a synced mainnet node/socket and store both raw queries:

```sh
cardano-cli query tip --mainnet --socket-path <socket>
cardano-cli query protocol-parameters --mainnet \
  --socket-path <socket> --out-file <raw-protocol-parameters.json>
```

The capture tool must independently reject a non-mainnet or unsynced tip,
missing V3 model, non-350 vector, unknown canonicalization, wrong
`ParamName` order, and any attempt to promote third-party payloads into the
authoritative slot.

## Required adversarial attacks

The Stage-0 checker or checkpoint review must reject:

1. missing, duplicate, reordered, or wrong-index ledger builtin names even
   when the three counts remain 101/65/36;
2. an unsupported live builtin mislabeled ledger-unavailable;
3. a provisional Koios vector placed in the authoritative field;
4. a 350-entry vector with one changed or reordered entry;
5. a vector digest computed with a different whitespace/newline policy;
6. a node/tag commit substituted for another commit that happens to share a
   tree, or a shared tree described as shared commit identity;
7. a fixture expected result from the newer corpus silently overriding the
   deployed source revision;
8. a theorem root with the same name but changed/weakened statement;
9. a root whose axiom set gains any name outside the three-item foundation
   allowlist;
10. a project axiom or `sorryAx` hidden behind an intermediate definition;
11. a changed theorem/import dependency omitted from the source closure;
12. a preflight that checks only the executed path or runs after optimization;
13. malformed metadata in dead, delayed, alternative, assertion, consumer, or
    declaration-carried syntax;
14. universe size 33 or 1025 `Constr` fields anywhere in that full AST;
15. direct or nested BLS/Value typed constants at the checked boundary;
16. Moist tag 13 treated as unknown or Data instead of identified then
    rejected before payload decode;
17. Scheme raw concrete Value support accidentally removed;
18. array type encoded with tag 9;
19. naked proto tags, wrong-kinded applications, or valid type tags followed
    by ignored trailing tags;
20. recursive list/pair/array tags lost through tail, drop, projection,
    readback, compaction, model decode, or empty results;
21. the old Data-wrapped `unConstrData` result;
22. a public checked/refinement entrypoint that reaches symbolic evaluation
    without the common preflight;
23. the legacy `(plutuss compile)` bypass silently included in a production
    claim;
24. a W0.2 change to `Coverage.lean` or promotion of
    `universal-symbolic-coverage-certified?`;
25. a manifest containing or attempting to verify its own digest; and
26. a provisional record with `releaseEligible = true`.

## Checkpoint verdict

The evidence design is reviewable once the controlled provisional status,
identity correction, exact theorem-root registry, semantic-source closure,
legacy compiler disposition, and deterministic future node capture are
recorded. Until then Stage 0 is preparation, not a passed checkpoint.

## Artifact audit update

The current Stage-0 discovery artifacts were independently checked against
the pinned repositories:

- `axiom-roots.txt` is the exact `LC_ALL=C`-sorted, duplicate-free extraction
  of all 132 guarded baseline roots; its SHA-256 is
  `3d567bf6c6399b6609d5d20f2706e1f958fd74c104a5f11e8991d35bfb52c557`.
  It is a root-name inventory only, not statement, dependency-closure, or
  axiom-output evidence.
- `builtin-policy.json` contains 101 unique names at contiguous indices
  0 through 100, and its 65/36 partition is disjoint and exhaustive. The five
  supported and nine unsupported Batch-6 subsets are exact as sets. Its
  SHA-256 is
  `a0c93bee826ebff341ee7023564f98653ae15544420fc07098a374e413a6066a`.
  Versions 1 and 2 were superseded during review. Current schema version 3 is
  corrected to official `Flat DefaultFun`
  order, includes a nonempty reason for every policy entry, and records both
  local index projections and their failed equality gates. Deployed Flat
  assigns 92 and 93 to the two MSM builtins and 94 through 100 to Value/Coin,
  while the Scheme descriptor registry assigns Value/Coin to 92 through 98
  and MSM to 99 and 100. Scheme indices 0 through 91 match. Moist is not a
  complete fallback oracle: its encoder follows constructor order instead of
  stable Flat order for G1 tags 58 through 60 and G2 tags 65 through 67,
  although its decoder is correct for those six tags. Both its encoder and
  decoder incorrectly map `ScaleValue` to 96 while shifting
  Union/Contains/ValueData/UnValueData through 100. Moist does correctly map
  MSM and Insert/Lookup at 92 through 95. In total Scheme's shared descriptor
  registry has nine mismatches, Moist's encoder has eleven, and Moist's
  decoder has five. The checked differential
  artifacts are `builtin-official-flat-order.tsv` (SHA-256
  `9accd7f5f503618cec65ec10148e740fa859ff363f6d6f70938da1371097d408`)
  and `builtin-flat-order-differential.tsv` (SHA-256
  `bd0b61d35899e10bee5063d9428ca74e0a8bbad9b5bd342d78daacd641d9b333`);
  the latter separates the 11 Moist-encode mismatches from the five
  Moist-decode mismatches. Policy schema version 3 makes the same split and
  independently matches every row of the differential.
  Both implementations require repair against the official explicit Flat
  instance. The current policy artifact is accepted as a truthful pre-repair
  inventory, not as a passing compatibility record; all three false equality gates
  must become true after repair. The eventual manifest also needs exact
  source/blob digests rather than prose-only derivation references.
- `moist-compound-surface.tsv` has 138 unique paths and every recorded source
  hash matches the Moist baseline. Its SHA-256 is
  `e087dadef31bdd7d0c44a6e97ccb90ab2e3ce92bd0496a6373ef6e020b42d443`.
  It is a lexical discovery surface, not a complete semantic or theorem
  dependency closure. In particular it omits the proposal-mandated
  `Moist/SMT/DagRender.lean` and zero-direct-match compiler boundary modules
  such as `Checked.lean`, `InputChecked.lean`, `Operational.lean`,
  `OutputAnalysis.lean`, and `UPLC/Expressions.lean`.
- `moist-source-envelope.tsv` independently matches all 199 Lean files below
  `Moist/`, with exact SHA-256, worktree-blob, and byte-count fields; its
  SHA-256 is
  `6ebb071e1b3cf65a51c482ec0bfb0b3da5eb4d0b58ce6e6515480a8a6fe1ad57`.
  It is an acceptable conservative semantic/downstream source envelope.
- `moist-proof-import-closure.tsv` independently matches the exact recursive
  local import closure of the baseline `Test/SMT/AxiomAudit.lean`: 79 imported
  source files plus the audit root, all with matching hashes. Its SHA-256 is
  `52f24d30d18324f46a600263c7b0f9d7400479c084bb78a69d582db4bba1e275`.
  This is source/import evidence, not the still-required declaration-level
  dependency and normalized theorem-statement evidence. It must be regenerated
  after adding the new roots.
- `scheme-source-surface.tsv` exactly covers all 39 Scheme files below
  `src/plutuss/`; every content hash, worktree blob, `HEAD` blob, byte count,
  and dirty-state field independently matches. Its SHA-256 is
  `acfcadd2455d8a3f24e6f5a04d9b6ea95666557fcec23be8dba8d7f210b5b967`.
  The split worktree/`HEAD` fields correctly preserve the accepted
  Proposal-01 `flat.ss` patch without misdescribing it as the baseline blob.
- the committed Koios raw/vector files add exactly one repository LF. Removing
  it reproduces the metadata's raw/canonical hashes; the 350-entry vector
  equals the compact extraction from the committed epoch payload. Those
  artifacts remain third-party corroboration and are never authoritative
  cost evidence.

These successful structural checks do not change the checkpoint verdict.

## Controlled-deviation handoff verdict

Verdict: **REJECT pending minimum bookkeeping edits**.

The official Flat mapping, split current-state differential, policy-schema-v3,
and sparse byte fixtures are sufficient technical evidence to plan the narrow
mapping repair. They do not by themselves authorize product edits. The
governing documents still describe the original Stage-0 sequence, and there
is no machine checkpoint record that limits the exception.

Before the first isolated mapping repair, add one canonical machine record
with:

- `recordStatus = "provisional-implementation-only"`;
- `releaseEligible = false`;
- `originalStage0Complete = false`;
- `authoritativeCostEvidencePresent = false`;
- an authorized-scope ID of `official-flat-builtin-mapping-repair`;
- exact node, both Plutus commit aliases, common source tree, authoritative
  `Default/Builtins.hs` blob, Moist state, and Plutuss `HEAD` plus dirty
  worktree identities;
- every controlling evidence path, SHA-256, authority class, and
  pre-repair/post-repair status;
- the exact Scheme encode/decode, Moist-encode, and Moist-decode mismatch
  arrays;
- required post-repair equality gates, the 101-row frozen-order check, sparse
  official-byte decode/name/re-encode checks, unchanged 65/36 sets, and
  existing build/suite commands;
- explicit prohibition of cost, budget, restricting-mode, coverage,
  compatibility, stable, production, and release claims; and
- all missing-authority and later-stage blockers, including R-020.

The record excludes its own digest. Preserve the pre-repair artifacts instead
of silently overwriting their evidence.

The documentation minimum is one accepted controlled-deviation decision, one
validation-ledger entry, one ordered TODO checkpoint, a critical Flat-codec
risk entry, and corresponding Proposal-02 identity/defect/scope corrections.
It must also classify `(plutuss compile)` as a public legacy,
non-refinement-certified surface outside the checked production claim; it is
not internal or unreachable.

The planned theorem registry may remain a later blocker for this narrow
computational repair only if the checkpoint record calls it pending and
forbids the typed-semantic/proof stage. Before that later stage, the registry
must separately cover assertion/declaration acceptance, correct its T10 audit
wording, preserve partial builtin application, and add an official Flat
encode/decode roundtrip root.

### Conformance-delta storage ruling

Do not vendor the contents of all 322 changed files or a full duplicate patch.
The two pinned commits/trees are the content-addressed payload authority.
Before accepting the candidate corpus, retain:

- the actual 322-row `git diff --name-status -M` artifact;
- a per-path authority/disposition artifact;
- `git diff --numstat -M` evidence;
- exact commands, Git version, byte counts, and SHA-256 values; and
- optionally the SHA-256 of a canonical full binary diff without storing that
  diff in this repository.

A hash of a changed-file list that is neither stored nor otherwise inspectable
is insufficient. This corpus evidence is not a prerequisite for the isolated
Flat mapping repair, provided the controlled-deviation record leaves it open.
