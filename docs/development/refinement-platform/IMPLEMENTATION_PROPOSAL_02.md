# Implementation proposal 02: recursively typed compounds on current mainnet

Status: original Stage 0 incomplete; one provisional, nonrelease Flat-mapping
repair is separately authorized by `stage0/checkpoint-manifest.json`
Priority: P0 / W0.2
Scope: one staged-but-atomic Moist semantic repair and exact Scheme SMT port

The specialization-only design was rejected because it retained generic type
erasure. A later pre-code draft was stopped when review found that its
deployment profile predated the active mainnet hard fork. Neither design
authorizes product code.

This revision uses current-mainnet semantics and one coherent checked subset.
Implementation starts only after both reviewers accept it.

## Controlled Stage-0 deviation

The original Stage-0 requirement for an authoritative synchronized-mainnet-node
cost capture is unmet. `recordStatus` is
`provisional-implementation-only`, `originalStage0Complete` is false,
`authoritativeCostEvidencePresent` is false, and `releaseEligible` is false.
R-020 remains open.

D-012 authorizes only `official-flat-builtin-mapping-repair`: correct the
local Scheme and Moist encoder/decoder mappings to the already deployed
official Flat tags and add one frozen table-driven 101-row oracle plus seven
sparse byte rows. It does not authorize recursive typed constants, preflight,
symbolic semantics, proofs, costs, budgets, restricting mode, coverage,
compatibility, stable, production, merge, publication, or release claims.
The exact paths, evidence hashes, paired acceptance rule, and commands are
machine-bound in the checkpoint manifest.

## Claim enabled

Every accepted list, pair, or array constant retains its exact recursive UPLC
universe type through:

```text
text / Flat
  -> Term.Constant
  -> CEK VCon and builtin casing
  -> builtin unlifting and results
  -> readback / typed equality / Flat encode
  -> symbolic values / SMT / model decode
  -> exact Scheme SMT port
```

One executable and propositional invariant governs every ingress, result, and
conversion. Empty, tail-produced, nested, and array values cannot lose their
element/component types. The repaired oracle also returns the official
`unConstrData : data -> pair integer (list data)` result.

This proposal does **not** add a new builtin to the checked compiler, certify
complete symbolic-outcome coverage, enable universal verification, change any
official Flat tag or builtin index, or redesign source refinement syntax. It
does correct local nonconforming mappings to the existing official Flat tags,
including the separate narrow D-012 repair, and corrects Moist's
nonconforming array type tag to the existing official tag.

## Exact production profile

Stage 0 records this profile as immutable machine-readable evidence:

- network: Cardano mainnet after the van Rossem hard fork;
- protocol: 11.0, enacted 2026-07-18 21:44:51 UTC at epoch 644,
  slot 192,844,800;
- hard-fork transaction:
  `fdd468da5cc4ac8431dcd7e2b3211666c73bc229f85879469f67f1d9d51d344d`;
- ledger language: Plutus V3;
- ledger-admitted Plutus Core versions: 1.0.0 and 1.1.0;
- Plutuss compiler target: Plutus Core 1.1.0;
- builtin semantics: `DefaultFunSemanticsVariantE`;
- ledger builtin frontier: Batches 1 through 6, all 101 names in the explicit
  official `Flat DefaultFun` mapping;
- deployed phase-1 bounds: `defaultUniSize <= 32` for every constant type and
  at most 1024 fields in every `Constr`;
- cardano-node 11.0.1 annotated tag object
  `704cd2e4c2ffa84cc2fb4a54ba98b849054baa9c`, peeled commit
  `97036a66bcf8c89f687ae57a048eecc0389977ef`;
- node-release-page Plutus source commit
  `f92b7d7d82622a26caf456a6be33859f697e2cfc`;
- Plutus 1.63.0.0 release-tag commit
  `ac40fae4dea9dcad51b38a9c5c48148655cb13a2`;
- common semantic source tree
  `06ecf914b4a9ac66b3c8c932f7c65eaf60a01311`; the two Plutus commit
  objects are distinct but share this tree and have an empty content diff;
- Plutuss baseline
  `c8d57678c4c18854daf3ec4998d6eb0da6c8797e`;
- Moist baseline
  `7030ca37e315b3f270fd99035449a41de2e71331`; and
- reference conformance corpus snapshot
  `77f200046d16ba7d06f396193b0dd085a5bbbedb`, which differs from the deployed
  Plutus revision in 322 conformance files and is not semantic authority until
  that delta is audited.

Primary sources:

- [mainnet hard-fork record](https://cardano.org/hardforks/);
- [enactment time and slot](https://intersectmbo.org/news/cardano-upgrade-van-rossem-hard-fork);
- [cardano-node 11.0.1](https://github.com/IntersectMBO/cardano-node/releases/tag/11.0.1);
- [deployed builtin/version mapping](https://github.com/IntersectMBO/plutus/blob/1.63.0.0/plutus-ledger-api/src/PlutusLedgerApi/Common/Versions.hs);
- [protocol-to-semantics mapping](https://github.com/IntersectMBO/plutus/blob/1.63.0.0/plutus-ledger-api/src/PlutusLedgerApi/Common/ProtocolVersions.hs);
- [Plutus V3 Variant-E/casing gate](https://github.com/IntersectMBO/plutus/blob/1.63.0.0/plutus-ledger-api/src/PlutusLedgerApi/V3/EvaluationContext.hs); and
- [builtin case universe](https://github.com/IntersectMBO/plutus/blob/1.63.0.0/plutus-core/plutus-core/src/PlutusCore/Default/Universe.hs);
- [universe-size definition](https://github.com/IntersectMBO/plutus/blob/1.63.0.0/plutus-core/plutus-core/src/PlutusCore/Default/Universe.hs#L151-L154);
- [official Apply/ProtoArray tags](https://github.com/IntersectMBO/plutus/blob/1.63.0.0/plutus-core/plutus-core/src/PlutusCore/Default/Universe.hs#L957-L970);
- [PV11 maximum bounds](https://github.com/IntersectMBO/plutus/blob/1.63.0.0/plutus-ledger-api/src/PlutusLedgerApi/Common/Versions.hs#L364-L373); and
- [phase-1 script decoder checks](https://github.com/IntersectMBO/plutus/blob/1.63.0.0/plutus-ledger-api/src/PlutusLedgerApi/Common/SerialisedScript.hs#L195-L238).

The common Plutus source tree, both release aliases, and deployed evaluator
are semantic authority. The newer
conformance snapshot is only a candidate fixture corpus: its current diff is
322 files changed, 2,468 insertions, and 1,440 deletions. Stage 0 uses expected
results from the deployed tree or records and reviews that exact delta, then
evaluates selected fixtures with the deployed evaluator/profile/cost model. A
newer expected-result change cannot override deployed semantics. Plutuss,
Moist, and `plutuz` are differentials, not competing oracles.

The exact raw Git-order delta, per-path quarantine disposition, numstat, and
reproducibility metadata are stored in
`stage0/conformance-delta-name-status.tsv`,
`stage0/conformance-delta-numstat.tsv`, and
`stage0/conformance-delta-metadata.json`. The 77f contents are not vendored.
The separately frozen 432-file W0.2 fixture set has zero intersection with the
322 changed paths; the deployed Value `empty` control remains pinned to its
ac40 blobs.

### Active cost-model binding

Protocol version and semantics variant are insufficient for budget claims.
Authoritative Stage 0 queries a synced mainnet node and records:

- `query tip` block hash and slot;
- exact `query protocol-parameters --mainnet` JSON;
- the ordered 350-entry `.costModels.PlutusV3` vector;
- canonicalization bytes: compact decimal JSON with the exact newline policy;
- SHA-256 of those bytes;
- node, CLI, evaluator, and container/executable digests;
- counting/restricting mode; and
- the `V3.ParamName` ordering at Plutus 1.63.0.0.

The June 18 mainnet cost update is documented in the
[Intersect update](https://www.intersectmbo.org/news/intersect-weekly-update-116-june-19-2026).
An independent Koios observation at epoch 646 saw 350 entries and compact
vector/no-final-LF SHA-256
`6b74a19b00bcca178a4c723c0ce871d41fc5c5a417d738798faea60930961b4e`.
That digest is provisional third-party corroboration, not an authoritative
release fact and must never be hard-coded as the Stage-0 result.

No synchronized node, socket, `cardano-node`, or `cardano-cli` is available in
the current environment. Therefore this section is an open replacement gate,
not completed evidence. A later version-pinned, same-session node capture must
reject a non-mainnet or unsynchronized tip; any mismatch invalidates every
cost-dependent result.

### Ledger availability versus checker support

All 14 Batch-6 functions are live on this profile. The existing checker
supports five:

- `expModInteger`;
- `dropList`;
- `lengthOfArray`;
- `listToArray`; and
- `indexArray`.

The other nine are ledger-available but remain deliberately
`unsupported-by-compiler`:

- `bls12_381_G1_multiScalarMul`;
- `bls12_381_G2_multiScalarMul`; and
- `insertCoin`, `lookupCoin`, `unionValue`, `valueContains`, `valueData`,
  `unValueData`, and `scaleValue`.

W0.2 adds none of those nine. With the full repairs below, the expected
mechanically derived checker policy remains 65 supported / 36 unsupported.
Stage 0 must derive both sets from the exact 101-name ledger enumeration and
the checked policy; a count-only edit is not evidence. “Ledger unavailable”
and “checker unsupported” are distinct public reasons.

Stage 0 also inventories every Variant-C-to-E denotation, error, and cost
change affecting the 65 candidates. A mismatching supported family must be
repaired and proved or the proposal must be re-reviewed with a smaller
fail-closed policy.

## Reproduced semantic defects

### Nonconforming Flat builtin mappings

The authoritative mapping is the explicit `Flat DefaultFun` encode/decode
instance in Plutus blob
`af7d7b465cd6754237eaa7674b0a30c830b57bfe`, not constructor declaration
order and not either local registry.

- Scheme derives both Flat directions from descriptor registration order and
  is wrong at all tags 92–100.
- Moist encoding is wrong at 58–60, 65–67, and 96–100.
- Moist decoding is independently wrong at 96–100.

The mismatches are exactly 9/11/5. They do not alter the official 101 names or
the checked 65/36 name sets. The affected functions are checker-unsupported,
but both public raw codecs remain ledger-incompatible and cannot serve as
artifact oracles. The D-012 wave changes only local mappings; it never
renumbers an official tag.

### Generic type erasure

Moist `Term.Constant` stores `(Const, BuiltinType)`, but Machine enters
`VCon c`. Generic `ConstList`, `Pair`, and `ConstArray` omit their
parameters. `constType` later guesses Data-shaped types during readback and
encoding.

That makes the following unsound or source-dependent:

- empty, tail-produced, and nested generic lists;
- generic `mkCons` head checking;
- empty wrong-typed `writeBits`;
- pair projection result types;
- arrays and `listToArray`;
- Flat/text parity for `listData` and `mapData`;
- constant casing fields and residual list values;
- readback/conformance equality; and
- Flat encoding.

### Incorrect `unConstrData`

Official success returns:

```text
Pair integer (list data) (Integer tag, ConstDataList fields)
```

Moist instead returns `PairData (Data.I tag, Data.List fields)`. The focused
official baseline is 1/2: the failure fixture passes and
`unConstrData-01` mismatches. The Scheme concrete runtime is already correct;
the Scheme SMT exact/symbolic port mirrors Moist's wrong result.

### Type-blind comparison and incomplete encoding

`Readback.termEq` ignores the explicit constant type. `Encode` infers compound
types and lacks a complete `ConstArray` payload branch. A conformance pass can
therefore miss a wrong type, and array encoding can silently fall through.
Machine, Readback, typed equality, and Encode are mandatory implementation
scope.

Moist's array universe type codec is also byte-wrong: both encode and decode
use `[7,9]`, but deployed Plutus assigns atom tag 9 to BLS G1 and ProtoArray
tag 12. The only accepted array type encoding is
`[7,12] ++ encodeType(elementType)`. W0.2 corrects both directions to tag 12
and rejects legacy `[7,9,...]`; it does not reinterpret those bytes as an
array or alter an official tag.

### Value is aliased to Data at text ingress

`Moist/CEK/UplcParser.lean` currently parses textual `value` as `TypeData`,
after which the Data parser can construct `Data.Map`. `BuiltinType` and Flat
type decoding also omit official universe tag 13. This alias defeats recursive
Value exclusion.

W0.2 adds an identifiable tag-only `TypeValue`/universe-tag-13 representation
to type parsing and Flat type decoding solely so profile validation can reject
it. Text and Flat reject direct or nested Value types before payload decoding
or CEK; no Value is coerced to Data. This adds no Value payload constructor,
encoder, builtin semantics, model semantics, or checker support.

## Recursively type-tagged concrete representation

Use the lower-churn full-metadata design:

```text
ConstList  (elementType : BuiltinType) (items : List Const)
Pair       (leftType rightType : BuiltinType) (left × right : Const × Const)
ConstArray (elementType : BuiltinType) (items : List Const)
```

`ConstDataList`, `ConstPairDataList`, and `PairData` remain fixed-type
canonical specializations. `VCon Const` retains its proof shape and now carries
the universe transitively. This is “recursively type-tagged,” not
“intrinsically typed”: malformed children remain representable in the host
datatype and must be rejected by the invariant.

A root `TypedConst` wrapper was considered and rejected. It can be sound, but
changes every `VCon` theorem while child extraction still needs parent types.
A provenance flag or detached type side table is also rejected.

Define:

```text
validTypedConstant(profile, c, ty) :=
  ty == constType(c)
  and c.wellTyped
  and c.canonical
  and profileAllowsTypeRecursively(profile, ty)
```

Requirements:

- `constType` is exact from constructor tags/parameters, never child contents;
- atomic constructors match their exact atomic types;
- the checked type allowlist admits integer, bytestring, string, unit, bool,
  data, list, pair, and array subject to recursive validity and the deployed
  universe-size bound;
- BLS G1, BLS G2, BLS MLResult, and PV11 Value types are
  profile-disallowed, including at every nested position;
- the tag-only Value type is identifiable at text/Flat ingress and never
  aliases to Data or reaches payload decoding;
- every generic list/array child has exact element type and is recursively
  valid;
- pair children have exact recorded component types and are recursively valid;
- `list data`, `pair data data`, and `list (pair data data)` use their
  specialization for empty and nonempty values;
- text and Flat use the same total type-directed canonicalizer;
- a mismatch fails; `filterMap`, child dropping, coercion, or provenance modes
  are forbidden; and
- Moist's payload-less BLS singletons and any Value constant are rejected by
  the recursive profile rule until real payload, codec, equality, model, and
  proof semantics exist.

Every parser, decoder, hand-built Term entry, CEK constant entry, builtin
result, readback, encoder, symbolic conversion, compaction, and model decoder
uses this predicate or a proved equivalent. Successful builtin theorems prove
preservation.

## Error taxonomy

The phase boundary is normative:

| Condition | Required result |
| --- | --- |
| malformed, noncanonical, top-level type mismatch, recursively disallowed BLS/Value type, or fake singleton payload | pre-CEK `invalid typed constant/profile` |
| ledger-live builtin omitted from checker semantics | pre-CEK `unsupported-by-compiler` |
| incompatible UPLC/ledger/profile or stale compatibility evidence | pre-CEK profile/compatibility failure |
| constant type whose deployed universe size exceeds 32, or `Constr` with more than 1024 fields | pre-CEK phase-1 bounds failure |
| well-formed constant supplied to an incompatible builtin | CEK evaluation failure |
| supported builtin domain error, array index out of bounds, or invalid constant-case branch/type | CEK evaluation failure |
| restricting budget exhausted | resource failure, separate from denotation |
| symbolic compiler cannot represent a supported path | explicit proof/frontier failure, never a type/domain error |

One normative full-AST checked preflight runs before optimization, CEK, or
symbolic compilation. It traverses every constant, builtin, and `Constr`,
including dead, delayed, and otherwise unreachable subterms, and enforces the
profile, recursive typed-constant invariant, builtin policy, and both phase-1
bounds. `Machine.step` and encoder checks are defense in depth; they cannot
replace this preflight because evaluation and optimization need not visit the
whole source term.

Malformed metadata must fail before CEK and before any public encoder returns
bytes. A well-formed but wrong builtin argument is not reclassified as invalid
metadata. Symbolic outcomes mirror the same distinction and must never turn a
type/domain failure into fuel/frontier.

## Mandatory concrete flow

### Ingress, Machine, equality, and encoding

- The checked entrypoint runs the full-AST preflight before optimization or
  evaluation; no dead-code elimination may hide a profile or phase-1 error.
- Text and Flat retain the written/decoded universe type, canonicalize
  recursively, and enforce the universe-size and `Constr` bounds before
  exposing a checked term or bytes. Flat type parsing is kind-correct and
  consumes the entire terminated tag vector; it never normalizes malformed or
  trailing tags into an accepted type.
- `Machine.step` revalidates hand-built `Term.Constant (c, ty)` before `VCon`
  as defense in depth.
- Readback uses exact `constType c`.
- `Const` equality compares recursive type tags and payload; term/conformance
  equality also compares the explicit top-level type.
- Flat encoding is expected-type-directed, revalidates before exposing bytes,
  implements lists, pairs, and arrays including empty/nested values, and does
  preserve official Flat tags; array types use ProtoArray tag 12, never the
  legacy BLS-G1 tag 9.
- Decode/readback/re-encode preserves exact type and byte identity.
- Pretty, size/cost inputs, discharge, GroundBuiltin, and Onchain/MIR
  translations retain the constructor metadata.

Mandatory Moist files:

- `Moist/Plutus/Term.lean`, `DecidableEq.lean`, `Decode.lean`,
  `Encode.lean`, `Pretty.lean`, and `PrettyHuman.lean`;
- `Moist/CEK/Value.lean`, `UplcParser.lean`, `Machine.lean`,
  `Builtins.lean`, `Readback.lean`, and `DecidableEq.lean`; and
- all GroundBuiltin, Eval, Onchain, MIR, conformance, size, and readback users
  discovered by the Stage-0 constructor/dependency inventory.

`Value.lean` may remain structurally unchanged because type tags live in
`Const`; it is still an audit/build target.

### Complete compound consumers

The frozen inventory begins with:

- pairs: `fstPair`, `sndPair`, `mkPairData`, and `unConstrData`;
- lists: `chooseList`, `mkCons`, `headList`, `tailList`, `nullList`,
  `constrData`, `listData`, `mapData`, `unMapData`, `unListData`,
  `mkNilData`, `mkNilPairData`, `writeBits`, and `dropList`;
- arrays: `indexArray`, `lengthOfArray`, and `listToArray`; and
- PV11 builtin-constant `Case`.

Required behavior:

- polymorphic list operations preserve exact `list t`, including an empty
  tail/drop result;
- `mkCons` requires `constType head == t`;
- `writeBits` requires exact `list integer` even when empty;
- pair projections return their recorded component types;
- Data consumers require exact types; `constrData` takes Integer tag and
  `list data` fields;
- `unConstrData` returns generic
  `Pair integer (list data) (Integer tag, ConstDataList fields)`;
- `ConstPairDataList` participates in ordinary list operations and casing;
- `dropList` preserves its exact list type and deployed cannot-fail
  denotation;
- `listToArray` returns `array t` from `list t`, including empty input;
- `indexArray` returns exact `t` or ledger evaluation failure when out of
  bounds; and
- `lengthOfArray` returns Integer.

The Variant-E `expModInteger` implementation/cost/error behavior remains
supported but is an oracle/proof audit, not a compound representation change.

### PV11 constant casing

UPLC 1.1.0 casing is implemented exactly for five universe families:

| Type | Branch rule |
| --- | --- |
| unit | exactly one branch |
| bool | one branch accepts False only; two are `[False, True]` |
| integer | `i` selects branch `i` iff `0 <= i < branchCount` |
| list `t` | one branch is cons-only; two are `[cons, nil]`; cons receives typed head then tail |
| pair `a b` | exactly one branch receiving typed left then right |

Generic lists/pairs, `ConstDataList`, `ConstPairDataList`, and `PairData` obey
those rules. At the ledger level, Data, array, Value, BLS, bytestring, and
string are non-caseable and fail during evaluation. Under the checked W0.2
profile, BLS and Value constants are rejected recursively before CEK; admitted
Data, array, bytestring, and string constants reach the precise CEK
constant-case error. Ordinary SOP `VConstr` `Case` remains unchanged.

`Machine.constToTagAndFields` is a production consumer, not an experimental
helper.

## Full arrays are mandatory

Arrays are live on current mainnet. Preserving the existing checker claim
requires all of:

- recursively type-tagged, homogeneous `ConstArray t`;
- text and Flat decode **and encode**;
- canonical/well-typed validation;
- CEK, readback, equality, size/cost input, and model conversion;
- symbolic type tags, projections, result kinds, and homogeneity constraints;
- exact `indexArray`, `lengthOfArray`, and `listToArray`;
- Scheme parity; and
- concrete/symbolic preservation, success, error, and simulation proofs.

No array may infer `array data`, silently fall through encoding, or lose its
type when empty/nested. If this gate fails, W0.2 rolls back; it does not land a
partial array model or silently change the checker count.

## Symbolic and proof boundary

A Lean-only sidecar is insufficient for `SymVal.dyn`. Add a validated recursive
SMT type datatype (for example `CType`) and make:

- generic `VList`, `VPair`, and `VArray` carry type tags;
- specialized Data constructors expose their fixed type;
- generic list/array validity assert child-type homogeneity, not merely child
  value validity;
- `valueType`, projections, equality, compaction, render, query, solver input,
  and model decode retain/check tags;
- `asConstList` return element type plus values; pair/array projections do the
  equivalent;
- `mkCons`, `writeBits`, Data consumers, drop, arrays, and casing guard exact
  type compatibility; and
- symbolic non-caseable constants and wrong builtin arguments produce the
  same CEK error category.

Mandatory Moist scope:

- `Moist/SMT/Compiler/UPLC/SymbolicValue.lean`, `Projection.lean`,
  `Evaluation.lean`, `Prelude.lean`, `Compaction.lean`, and `Query.lean`;
- compiler Validation, Declarations, GroundBuiltin, result-kind, render,
  solver-input, and model-conversion modules;
- `Moist/SMT/Semantics.lean`, `Render.lean`, and `DagRender.lean`; and
- Soundness `Foundations`, `InputRepresentability`, `ResultKinds`,
  `ListCertificates`, `SolverInput`, `Compaction`, `BuiltinSuccess`,
  `BuiltinFailureLemmas`, `BuiltinFailureProofs`, and `Simulation`, plus the
  compiler-reported dependency closure.

Prove and name:

1. text/Flat construction yields valid typed canonical constants;
2. encode/decode/readback retains type and bytes;
3. each supported compound builtin preserves well-typedness/result type;
4. `mkCons`/`writeBits` type-mismatch failure;
5. exact `unConstrData` success/failure;
6. array success/bounds/type failures;
7. `dropList` type preservation;
8. all five casing families plus non-caseable errors;
9. symbolic encode/model decode preserves tags; and
10. success/error simulation against the corrected CEK.

Add a named theorem equivalent to:

```text
checkedPreflight term = ok ->
  wholeTermProfileValid profile term
```

`wholeTermProfileValid` quantifies over every subterm and entails recursive
constant validity, builtin-policy membership, universe-size bounds, and
`Constr` field bounds. This is the completeness bridge for dead, delayed, and
unreachable code; `Machine.step`, sparse attacks, and local validators are not
substitutes.

Run `#print axioms` for every new invariant/preservation/success/error/
simulation/preflight root. Stage 0 freezes the exact approved Lean foundation
axiom allowlist, and every named theorem's reported dependencies must be a
subset of it. Reject project axioms, `sorry`, `admit`, or `sorryAx`.
`Coverage.lean`, the universal certification flag, and production coverage
claims are frozen and may not change.

## Exact Scheme SMT port

The concrete Scheme runtime already retains `(type . value)` and has correct
`unConstrData`; it is a differential authority. Audit `builtins.ss`,
`machine.ss`, and `flat.ss`, changing them only for a narrowly reproduced
metadata/array parity defect.

The port must update:

- `src/plutuss/smt/syntax.ss`;
- `src/plutuss/smt/compiler/value.ss`, `evaluation.ss`,
  `prelude-forms.ss`, `prelude.ss`, `validation.ss`, `compaction.ss`, and
  `query.ss`;
- declarations, checked/compiler aggregation, result kinds, render, input and
  model conversion;
- `src/plutuss/smt.ss`; and
- `src/plutuss/compile.ss` only in a future separately reviewed migration.

`(plutuss compile)` is currently a public legacy, non-refinement-certified
surface used by examples and tools. Static routing shows `(plutuss refine)`
imports `refine/core`, `refine/syntax`, and `refine/backend`, while the backend
routes through `(plutuss smt compiler)` and checked query functions; it does
not import or re-export `(plutuss compile)`. The legacy surface is outside
W0.2 refinement/compatibility claims, is not described as internal or
unreachable, and remains non-certified until a future migration places it
behind the same whole-AST preflight.

`src/plutuss/flat.ss` must parse only kind-correct official universe
applications and require `dec-constant!` to consume the entire terminated type
tag vector. Naked proto-list/proto-pair/proto-array tags 5/6/12, a legacy
`[7,9,...]` array header, and any otherwise-valid type followed by trailing
tags are noncanonical input and fail before normalization. Lists, pairs, and
arrays accept only their complete applied headers, including
`[7,12] ++ encodeType(elementType)` for arrays.

Scheme mirrors canonicalization, recursive type tags, child homogeneity,
arrays with official tag 12, drop, casing, `mkCons`, `writeBits`, and exact
`unConstrData`. Its raw concrete runtime already implements Value parsing and
codecs; preserve that behavior. Only checked symbolic entrypoints and their
whole-AST preflight reject direct/nested Value, without aliasing it to Data.
The Moist tag-only `TypeValue` workaround is not imposed on Scheme concrete
values. The port keeps the two MSM and seven Value/Coin Batch-6 families
explicitly `unsupported-by-compiler`. No compatibility flag preserves the old
provenance/type behavior.

## Staged-but-atomic execution

All work occurs in isolated worktrees with rollback checkpoint commits. No
checkpoint is merged or published as a supported platform state.

0. **Controlled Flat mapping repair:** under D-012 and the checkpoint
   manifest, correct only the paired Scheme/Moist mappings and frozen sparse
   oracle paths. Both repository states must pass together; neither is an
   independently accepted compatibility state. This does not advance the
   semantic stages below.

1. **Profile/inventory:** pin all revisions and authoritative evaluator; capture
   active cost evidence and both phase-1 limits; audit the 322-file
   conformance-corpus delta; freeze the Variant-C-to-E delta, 101-name
   ledger/checker intersection, type allowlist, full-AST preflight surface,
   compound/casing consumer list, dependency closure, and theorem roots.
   Inventory stale Batch labels/comments in `Term.lean` and every surfaced
   policy report; freeze an explicit approved Lean foundation-axiom allowlist;
   later migration corrects labels without changing official tags or builtin
   indices. Bookkeeping only.
2. **Concrete typed core:** migrate recursive list/pair/array constructors,
   canonical/WF validation, parser/Flat, Machine, casing, readback, equality,
   and complete encoding.
3. **Concrete oracle:** migrate every consumer; correct `unConstrData`; finish
   arrays, `dropList`, and Variant-E `expModInteger`; run official fixtures.
4. **Symbolic/proofs:** add recursive type tags, arrays/casing, result kinds,
   model conversion, preservation/simulation proofs, and named axiom audits.
5. **Exact Scheme port:** port only the reviewed Moist checkpoint and run the
   full differential/compatibility gates.
6. **Atomic acceptance:** independent source/diff review and adversarial
   validation accept both pinned repository states before either is the
   platform oracle.

## Sparse falsification matrix

Extend existing table-driven suites. Do not add a Cartesian builtin matrix.

1. Empty/nonempty canonical `list data`, `pair data data`, and
   `list (pair data data)` through text/Flat and their observing consumers.
2. `list integer [1] -> tailList -> empty list integer`, including typed
   readback and byte re-encode.
3. One nested `list (list integer) [[]]` roundtrip.
4. Generic `mkCons` matching success and one wrong head against an empty
   integer list.
5. `writeBits` distinguishes empty `list integer` from empty `list bool`.
6. Official `listData`, `mapData`, `unConstrData-01`, and
   `unConstrData-fail`, with direct result type/kind assertions.
7. One malformed top-level type/payload and one heterogeneous child are
   rejected before CEK/encoding/model conversion; a compact disallowed-type
   table covers nested fake BLS, proves `(con value ...)` is never
   canonicalized as Data, and rejects an empty `list value`. Direct and nested
   Flat universe-tag-13 headers must be identified as `TypeValue` and rejected
   by the Moist profile before payload decode, not as an unknown tag or Data.
   An existing Scheme concrete Value success fixture is the preservation
   control; its checked symbolic preflight rejects the same Value type.
8. Empty, nonempty, and one nested array preserve exact official Flat type
   bytes with `[7,12] ++ encodeType(elementType)`; the legacy `[7,9,...]` form
   is rejected. The same compact Flat-canonicality table rejects naked proto
   tags 5/6/12 and a valid type with one trailing tag, then covers
   `listToArray` type preservation, one `indexArray` success and one
   out-of-bounds failure, `lengthOfArray`, and heterogeneous rejection.
9. `dropList` preserves the list type when producing empty; a huge-count value
   is checked in counting mode and its saturated budget separately.
10. One Variant-E `expModInteger` success and one domain failure.
11. Typed term equality distinguishes identical empty payloads with different
    types.
12. One compact casing table covers unit, bool, integer in/out of range, list
    cons/nil (including specialized lists), pair/PairData, and one
    non-caseable Data error; SOP `VConstr` remains a control.
13. One policy row confirms all 101 ledger names, the mechanically derived
    65/36 checker split, five implemented Batch-6 names, and nine
    released-but-unimplemented Batch-6 names.
14. One compact phase-1 boundary row accepts and rejects immediately around
    both deployed limits: largest realizable admitted universe size 31 versus
    first over-limit size 33, and `Constr` field count 1024/1025. (Closed
    fully applied default-universe types have odd size, so size 32 is not
    realizable.) Put the over-limit forms in dead or delayed code to prove the
    whole-AST preflight runs before optimization and CEK.

Each row covers a distinct representation, result kind, domain/error, or trust
boundary. Replace wrong existing expectations rather than duplicate them.

## Compatibility record

Add a machine-readable manifest/checker binding:

- exact mainnet observation and deployed node/Plutus/evaluator revisions;
- UPLC target, Variant E, Batch-6 availability, and active cost-model evidence;
- both phase-1 bounds and the full-AST preflight implementation digest;
- the named whole-term preflight theorem and frozen Lean foundation-axiom
  allowlist;
- Moist/reference-corpus commits, audited conformance delta, and Plutuss
  baseline/parent;
- recursive constant/type-tag schema, canonical/WF/type-allowlist digests,
  including nested BLS/Value exclusion;
- Variant-E delta and frozen consumer inventory;
- separate ledger-availability and checker-policy digests/counts;
- concrete, Flat, symbolic, result-kind, prelude, casing, array, and
  model-decoder digests;
- named theorem roots and `#print axioms` results;
- sparse matrix digest; and
- `coverage-enabled = false`.

Exclude the manifest's own digest. The final Plutuss commit and built artifact
digest belong in an external release attestation, avoiding self-reference.
Mixed revisions, stale costs, policy drift, type-schema drift, or a coverage
change fail the checker.

## Acceptance gates

### Moist-first

- Stage-0 profile/cost/delta/inventory evidence is independently reviewed.
- Before any semantic stage, the official 101-row Flat order matches Scheme
  encode/decode, Moist encode, and Moist decode exactly; the seven frozen
  official-byte rows decode to the expected name and re-encode byte-identically.
- The deployed evaluator remains authoritative; every fixture taken from the
  reference conformance corpus is unchanged or covered by the audited delta.
- Full `lake build` succeeds.
- Official list/map/unConstr, array, drop, expMod, and casing fixtures match
  exact values, types, and error categories.
- Text/Flat/readback/encode parity passes for the sparse compounds.
- Every successful compound result satisfies `validTypedConstant`.
- The whole-AST preflight rejects malformed/noncanonical/disallowed metadata,
  checker-unsupported builtins, and over-limit types/constructors before
  optimization or CEK, even in dead/delayed code; well-formed wrong builtin
  arguments fail in CEK.
- The mechanically derived checker policy is 65/36; the nine unimplemented
  Batch-6 names are reported as checker-unsupported, not ledger-unavailable.
- Cost claims bind the authoritative mainnet observation, not the provisional
  corroborating digest.
- Named axiom output is clean and `Coverage.lean` is unchanged.
- The named preflight theorem proves successful preflight entails validity of
  every subterm, builtin, constant type, and phase-1 bound, with dependencies
  contained in the frozen foundation allowlist.

### Exact port

- The official mapping repair is accepted atomically across both repositories,
  with unchanged 65/36 and 5/9 policy sets.
- Scheme matches the accepted Moist revision for every value, type, error,
  casing, array, and result-kind row.
- Concrete Plutuss and the authoritative evaluator match official fixtures and
  exact Flat bytes.
- Focused typed-constant, provenance, recursive, ground, symbolic, policy,
  casing, array, and manifest-negative tests pass.
- Full SMT, Refine, example, and available conformance suites pass.
- The compatibility checker accepts only the reviewed paired states.

### Reject the wave if it

- infers compound type from contents;
- stores type only in provenance or a side table;
- accepts malformed/noncanonical/disallowed metadata into CEK;
- accepts a BLS or Value type directly or nested in a checked constant;
- aliases textual or Flat universe tag 13 Value to Data; or, in Moist checked
  ingress (which lacks real Value semantics), begins decoding its payload
  before profile rejection. Scheme raw concrete Value decoding remains exempt;
  its checked symbolic path must still reject Value in preflight;
- accepts a naked proto type, wrong-kinded application, legacy array tag 9, or
  trailing type tag; or normalizes malformed Flat bytes into a different
  accepted artifact;
- relies on evaluated-path or `Machine.step` validation instead of a
  pre-optimization whole-AST preflight;
- lacks the named whole-term preflight completeness theorem or exceeds the
  frozen foundation-axiom allowlist;
- accepts universe size 33 or a 1025-field `Constr`, including in dead,
  delayed, or unreachable code;
- classifies a well-formed builtin type/domain error as metadata invalid or
  symbolic frontier;
- accepts wrong-typed empty `mkCons`, `writeBits`, Data, map, or array input;
- compares terms while ignoring recursive/top-level types;
- returns the old Data-wrapped `unConstrData`;
- lacks complete empty/nested array encoding, preserves legacy array tag 9,
  emits anything except official ProtoArray tag 12, or changes another
  official Flat tag;
- leaves any of the 9 Scheme, 11 Moist-encode, or five Moist-decode Flat
  mismatches, derives the oracle from a local registry, or accepts only one
  repository half of the paired mapping repair;
- mishandles specialized lists/pairs during PV11 casing;
- calls a live but unimplemented Batch-6 builtin ledger-unavailable;
- adds any of the nine unimplemented families;
- hard-codes a count or provisional cost digest instead of deriving evidence;
- treats the newer conformance corpus as co-authority without auditing its
  322-file delta from the deployed Plutus revision;
- changes unrelated semantics, optimizer behavior, refinement syntax, or the
  coverage gate;
- adds an axiom/admission; or
- proliferates shallow tests.

## Rollback

Each stage is reviewable, but W0.2 is one atomic release unit. A failed
Variant-E delta, recursive invariant, array encoder, casing path, proof/axiom
gate, cost binding, Scheme parity, or compatibility check rolls back the wave.
There is no partial array mode, provenance compatibility mode, or silent
checker-count reduction.

Proposal 01 remains independently accepted. W0.2 closes only the compound
type/oracle/current-profile defects. Exact deployment sessions, production
coverage certification, witness replay, and the nine unimplemented Batch-6
families remain later work.
