# Stage-0 production-profile evidence

Status: independent research evidence, not a release manifest
Observation date: 2026-07-30 UTC
Reviewer: `/root/research_lead`

## Scope and conclusion

This note independently checks the production-profile assumptions required by
Implementation Proposal 02. It does not authorize product code, replace the
Stage-0 compatibility manifest, or promote a third-party observation to ledger
authority.

The pinned PV11 semantics, builtin frontier, 65/36 checked split, phase-1
bounds, constant-casing rules, and deployed conformance fixtures are
independently reproducible.

The semantic design remains conditionally acceptable. The regenerated
Stage-0 builtin policy now pins the deployed `Flat DefaultFun` order and
truthfully reports local mismatches. It is a pre-repair current-state
inventory, not a compatibility pass or release attestation.

After the local Flat corrections, two external release conditions remain:

1. this environment has no Cardano node, CLI, or mainnet socket, so the active
   cost vector still needs an authoritative query from a synced mainnet node;
2. selected fixtures still need execution with the pinned deployed evaluator
   and that authoritative cost snapshot.

The Koios result below is reproducible corroboration only.

## Authoritative-node availability

The following read-only checks found:

- no `cardano-cli` on `PATH`;
- no `cardano-node` on `PATH`;
- no `CARDANO_NODE_SOCKET_PATH`;
- no node socket below `/home/sho/io`, `/run`, or `/var/run`; and
- no alternate executable below `/home/sho` or `/nix/store` at the searched
  depth.

Consequently, this review could not run:

```sh
cardano-cli query tip --mainnet
cardano-cli query protocol-parameters --mainnet
```

That is an evidence limitation, not permission to use a provider digest as the
release fact.

## Provisional current-mainnet corroboration

Two independent provider observations were made. Observation A was the
research reproduction at 06:03 UTC and was not persisted as the Stage-0 raw
artifact set. Observation B was a second capture at 06:11 UTC and is the
capture represented by the repository artifacts under `stage0/`. The tip
advanced between them. The epoch-parameter response and canonical PlutusV3
vector were byte-identical.

### Observation A — independent reproduction, not persisted

Read-only Koios requests:

```sh
curl --fail --silent --show-error --compressed \
  -D /tmp/plutuss-stage0-koios-tip.headers \
  -o /tmp/plutuss-stage0-koios-tip.json \
  'https://api.koios.rest/api/v1/tip'

curl --fail --silent --show-error --compressed \
  -D /tmp/plutuss-stage0-koios-epoch.headers \
  -o /tmp/plutuss-stage0-koios-epoch.json \
  'https://api.koios.rest/api/v1/epoch_params?_epoch_no=646'
```

Observation A:

| Field | Value |
| --- | --- |
| HTTP observation time | 2026-07-30 06:03:12–13 UTC |
| tip block hash | `ecc933e64825cda8499a94f0ac0e587f7ce9d311ef94599d830cf2cb2aebd1c8` |
| tip block number | 13,743,224 |
| tip absolute slot | 193,825,099 |
| tip block time | 2026-07-30 06:03:10 UTC |
| epoch | 646 |
| protocol | 11.0 |
| PlutusV3 vector entries | 350 |

Observation-A decompressed response hashes, with no repository-added final LF:

```text
tip JSON:
38801217fc1fc27e7f9626f8cd20f555af91b8171d601107a4fdab8e0df2eaf2

epoch-parameter JSON:
ca516bc181a8c2fd6ada046f466812a8b06c151c0da62d3048bb960c4d466571
```

The independently reproduced vector recipe was:

```sh
jq -c '.[0].cost_models.PlutusV3' \
  /tmp/plutuss-stage0-koios-epoch.json \
  > /tmp/plutuss-stage0-koios-v3.compact.no-lf.tmp
truncate -s -1 /tmp/plutuss-stage0-koios-v3.compact.no-lf.tmp
wc -c /tmp/plutuss-stage0-koios-v3.compact.no-lf.tmp
sha256sum /tmp/plutuss-stage0-koios-v3.compact.no-lf.tmp
```

It produced a 1,589-byte compact decimal JSON array, with no final LF:

```text
6b74a19b00bcca178a4c723c0ce871d41fc5c5a417d738798faea60930961b4e
```

### Observation B — persisted provisional artifact set

The Stage-0 artifact capture ran from 2026-07-30 06:11:11 through 06:11:12
UTC. Its tip was:

| Field | Value |
| --- | --- |
| tip block hash | `87b97f727de6cfbe91104668dd234c53c4abc02ff14345e9fe8f935a8103739c` |
| tip block number | 13,743,250 |
| tip absolute slot | 193,825,572 |
| tip block time | 2026-07-30 06:11:03 UTC |
| epoch | 646 |
| protocol | 11.0 |
| PlutusV3 vector entries | 350 |

The persisted raw/vector files deliberately end in one LF for repository
hygiene. Removing exactly that LF reconstructs the source bytes. Both forms
are pinned here:

| Artifact | On-disk SHA-256, with LF | Source SHA-256, no LF |
| --- | --- | --- |
| `koios-tip.raw.json` | `b615497b1a1ae069b6dc8aee445b38ce87e7dc8a6c149eeeaa5f59189723e0d3` | `9010402d18b6e4c8b7f15c8300d96fc0008dae7f24a41a615a03825106f2e19e` |
| `koios-epoch-646-params.raw.json` | `5e6c54d16dc679ea5efd6612d3ed344e9954f718d729e145a01ab0d46a94fbbc` | `ca516bc181a8c2fd6ada046f466812a8b06c151c0da62d3048bb960c4d466571` |
| `koios-plutus-v3-vector.compact.json` | `4f68dad04920c6d02a14c119c0bc2babebe3a4d858fdd57312b87239b6001e64` | `6b74a19b00bcca178a4c723c0ce871d41fc5c5a417d738798faea60930961b4e` |

Observation A and observation B therefore have the same no-LF
epoch-parameter hash
`ca516bc181a8c2fd6ada046f466812a8b06c151c0da62d3048bb960c4d466571`
and the same no-LF compact-vector hash
`6b74a19b00bcca178a4c723c0ce871d41fc5c5a417d738798faea60930961b4e`.
Only their tip observations differ.

These matching captures remain provisional because Koios is not the synced
node controlled by the release process.

The 350 ordered `V3.ParamName` constructors were extracted from deployed
Plutus and paired positionally with the provider vector. Canonical indexed
TSV recipes (`index<TAB>name` and `index<TAB>name<TAB>value`, final LF)
produced:

```text
ParamName list, one constructor per LF:
93548915bf607a384b4a4f6eaf605eb9911c872949449ae438b66146b196cb51

indexed ParamName TSV:
30205c1b1208e8d174d2e06270821c2318adaf1a133b7dc92c718143bd3c7047

indexed ParamName/value TSV:
00012da7a07ccef67815384c0375b157c157ad4df81c33742a59ad5fcd7b3974
```

The first and last rows were:

```text
0	AddInteger'cpu'arguments'intercept	100788
349	ScaleValue'memory'arguments'slope	21
```

The persisted `plutus-v3-paramname-order.tsv` is a different, self-describing
artifact: one three-column header followed by exactly 350 contiguous
`index<TAB>param_name<TAB>provisional_koios_value` rows, all ending in LF. It
has 351 lines, 15,473 bytes, and SHA-256:

```text
110b90106afea9d887049806cb186520a521fbfdffc7353d4ccc8a5f855f39eb
```

## Hard-fork and release identity

Primary records:

- Cardano hard-fork record: protocol 11.0, epoch 644, transaction
  `fdd468da5cc4ac8431dcd7e2b3211666c73bc229f85879469f67f1d9d51d344d`;
- Intersect enactment record: 2026-07-18 21:44:51 UTC, slot 192,844,800;
- cardano-node 11.0.1 release: first release supporting the PV11 intra-era
  hard fork and listing `plutus-core` and `plutus-ledger-api` 1.63.0.0.

Pinned Git identities:

```text
cardano-node 11.0.1 annotated tag object:
704cd2e4c2ffa84cc2fb4a54ba98b849054baa9c

cardano-node peeled commit:
97036a66bcf8c89f687ae57a048eecc0389977ef

cardano-node tree:
689e229f4de7cfe724dcaa684f362aff8cb6176b

Plutus release-page source commit:
f92b7d7d82622a26caf456a6be33859f697e2cfc

Plutus 1.63.0.0 release-tag commit:
ac40fae4dea9dcad51b38a9c5c48148655cb13a2

shared Plutus source tree:
06ecf914b4a9ac66b3c8c932f7c65eaf60a01311
```

The release-page commit and release-tag commit are different commit objects
with an identical tree; `git diff --quiet f92b7d7..ac40fae` succeeds. Semantic
evidence should therefore bind the shared tree and record both commit aliases,
instead of describing only one commit object as uniquely deployed.

Baseline identities:

```text
Plutuss commit:
c8d57678c4c18854daf3ec4998d6eb0da6c8797e
Plutuss tree:
7d3524a76351e1202dbe4ebcf5f57df12895ed7b

Moist commit:
7030ca37e315b3f270fd99035449a41de2e71331
Moist tree:
26197106ca453a5c5061989e11477c67fd2bdfa0
```

### Moist lexical discovery inventory

`stage0/moist-compound-surface.tsv` is a heuristic source-discovery inventory,
not a compiler dependency closure. It contains one header and 138 unique
source-path rows. Each row records a source hash, a manually assigned role,
and counts/names found by lexical searches for the selected compound-constant,
CEK, symbolic-value, and boundary identifiers.

Its current artifact identity is:

```text
rows excluding header: 138
bytes: 23641
SHA-256: e087dadef31bdd7d0c44a6e97ccb90ab2e3ce92bd0496a6373ef6e020b42d443
```

Lexical discovery cannot include a semantically relevant module with no
selected token hit. This artifact consequently omits the proposal-mandated
`Moist/SMT/DagRender.lean` and can omit zero-hit boundary/dependency modules
such as checked-input, operational, output-analysis, and UPLC-expression
modules. It must be used only as a review seed. The release manifest still
needs a compiler-reported import/declaration dependency closure for the
accepted theorem and executable roots, with all mandatory proposal modules
checked explicitly.

`stage0/scheme-source-surface.tsv` takes a different conservative approach: it
lists all 39 Scheme files below `src/plutuss/`. Its content SHA-256 and byte
count are:

```text
rows excluding header: 39
bytes: 9187
SHA-256: acfcadd2455d8a3f24e6f5a04d9b6ea95666557fcec23be8dba8d7f210b5b967
```

The corrected artifact separates `worktree_blob` from `head_blob` and records
working state. Modified `src/plutuss/flat.ss` therefore preserves both the
accepted Proposal-01 worktree identity and the distinct baseline blob without
calling either one the other.

## Deployed semantic profile

The shared Plutus 1.63 source tree establishes:

- Plutus V3 is available from Chang and remains available at PV11;
- V3 admits UPLC 1.0.0 and 1.1.0;
- all six builtin batches are available to V3 at PV11;
- V3 maps from semantics Variant C to
  `DefaultFunSemanticsVariantE` at PV11;
- builtin-constant casing is enabled for V3 at PV11;
- constant types require `defaultUniSize <= 32`; and
- every SOP `Constr` has at most 1,024 fields.

Semantic source blob identities:

```text
Versions.hs:
281be0622faa5ec861c7c2d690f0a84d7e2c52ac

ProtocolVersions.hs:
f1ba418f6c9991abaeeb971cb922f3c0a5e3b249

V3/EvaluationContext.hs:
c6c4a3e60548e13f7084ec96a7a7db268b1e7315

Default/Universe.hs:
6989b89fd4250573d5b8360b02ebefa911159b8e

SerialisedScript.hs:
7987bec5bd711a2eb670b6387ac399c225b5d821

Default/Builtins.hs:
af7d7b465cd6754237eaa7674b0a30c830b57bfe

V3/ParamName.hs:
a8c1dbc60dc191d8815171a09da3abee68f15bff
```

### Constant casing

The deployed `CaseBuiltin DefaultUni` implementation gives:

| Constant | Deployed rule |
| --- | --- |
| unit | exactly one branch |
| bool | one branch accepts only `False`; two are false/true |
| integer | selects `i` exactly when `0 <= i < branchCount` |
| list | one cons-only branch, or cons/nil branches |
| pair | exactly one branch receiving left then right |

Data, arrays, Value, BLS, bytestring, and string are not caseable constants.
The checked W0.2 profile additionally rejects BLS and Value types before CEK.

### Boundary parity

`defaultUniSize` assigns one to an atomic universe entry and
`size(f a) = size(f) + size(a) + 1`. Every closed, fully applied constant type
therefore has odd size. The realizable boundary fixtures are size 31 accepted
and size 33 rejected, while the normative ledger limit remains `<= 32`.
`Constr` uses the direct 1,024/1,025 boundary.

## Capability derivation

The deployed batch source mechanically yields:

| Batch component | Distinct names |
| --- | ---: |
| Batch 1 | 51 |
| Batch 2 | 1 |
| Batch 3 | 2 |
| Batch 4a | 19 |
| Batch 4b | 2 |
| Batch 5 | 12 |
| Batch 6 | 14 |
| Union | 101 |

The normalized official names were lower-initial forms of the deployed
`DefaultFun` constructors. The checked allowlists were independently extracted
from Plutuss Scheme and Moist Lean.

```text
ledger names:      101
Scheme supported:   65
Moist supported:    65
Scheme/Lean delta:   0
unsupported:        36
supported-not-ledger: 0
```

Canonical sorted one-name-per-LF hashes:

```text
official ledger 101:
98ba0ee2692b86274737279f65de1d8b261480c7a18d926f8c58e28eca99b984

supported 65 (Scheme and Moist independently):
0a9089cd77ceb42bf21b19a16b69c9ba281885d9e8f594874e7dd1a940180344

unsupported 36:
62609555d8513f33a9bac4fb1b22405b624efa22b49035e565ef3afcb163d982

Batch-6 names:
a90183f0d0b14548e445f47a5f23f87e69a731f740a37862a9f7748223155f6a
```

Batch 6 intersects the checked set exactly as specified:

```text
supported:
dropList
expModInteger
indexArray
lengthOfArray
listToArray

unsupported-by-compiler:
bls12_381_G1_multiScalarMul
bls12_381_G2_multiScalarMul
insertCoin
lookupCoin
scaleValue
unValueData
unionValue
valueContains
valueData
```

### Ordered Flat-tag correction

The stable tag authority is the explicit `Flat DefaultFun` `encode`/`decode`
instance in deployed `PlutusCore/Default/Builtins.hs`, blob
`af7d7b465cd6754237eaa7674b0a30c830b57bfe`. Constructor declaration and
derived `Enum` order are not tag authority: the stable Flat mapping already
differs from declaration order for BLS functions at 58–60 and 65–67.

The exact deployed mapping, rendered as `index<TAB>name` with one final LF per
row, is:

```text
0	addInteger
1	subtractInteger
2	multiplyInteger
3	divideInteger
4	quotientInteger
5	remainderInteger
6	modInteger
7	equalsInteger
8	lessThanInteger
9	lessThanEqualsInteger
10	appendByteString
11	consByteString
12	sliceByteString
13	lengthOfByteString
14	indexByteString
15	equalsByteString
16	lessThanByteString
17	lessThanEqualsByteString
18	sha2_256
19	sha3_256
20	blake2b_256
21	verifyEd25519Signature
22	appendString
23	equalsString
24	encodeUtf8
25	decodeUtf8
26	ifThenElse
27	chooseUnit
28	trace
29	fstPair
30	sndPair
31	chooseList
32	mkCons
33	headList
34	tailList
35	nullList
36	chooseData
37	constrData
38	mapData
39	listData
40	iData
41	bData
42	unConstrData
43	unMapData
44	unListData
45	unIData
46	unBData
47	equalsData
48	mkPairData
49	mkNilData
50	mkNilPairData
51	serialiseData
52	verifyEcdsaSecp256k1Signature
53	verifySchnorrSecp256k1Signature
54	bls12_381_G1_add
55	bls12_381_G1_neg
56	bls12_381_G1_scalarMul
57	bls12_381_G1_equal
58	bls12_381_G1_compress
59	bls12_381_G1_uncompress
60	bls12_381_G1_hashToGroup
61	bls12_381_G2_add
62	bls12_381_G2_neg
63	bls12_381_G2_scalarMul
64	bls12_381_G2_equal
65	bls12_381_G2_compress
66	bls12_381_G2_uncompress
67	bls12_381_G2_hashToGroup
68	bls12_381_millerLoop
69	bls12_381_mulMlResult
70	bls12_381_finalVerify
71	keccak_256
72	blake2b_224
73	integerToByteString
74	byteStringToInteger
75	andByteString
76	orByteString
77	xorByteString
78	complementByteString
79	readBit
80	writeBits
81	replicateByte
82	shiftByteString
83	rotateByteString
84	countSetBits
85	findFirstSetBit
86	ripemd_160
87	expModInteger
88	dropList
89	lengthOfArray
90	listToArray
91	indexArray
92	bls12_381_G1_multiScalarMul
93	bls12_381_G2_multiScalarMul
94	insertCoin
95	lookupCoin
96	unionValue
97	valueContains
98	valueData
99	unValueData
100	scaleValue
```

This 101-line, 1,789-byte inventory has SHA-256:

```text
54ae4c341773b700fdf929befdebcf7b7aff8e754704173dd9437dcc180b92fe
```

The superseded v1 `stage0/builtin-policy.json`, SHA-256
`7828b9e86d1970c37546ce9860ca4c993decbe21f071a02c9fbf3326d38e8352`,
was stale and rejected. Its extracted `index<TAB>name` inventory had SHA-256
`9b93fc38bbad9d76d8d4817f54fe4abcf6c1ccf713cb12685a4f37fd64761b38`
and byte-matched the Scheme registry order.

The superseded v2 policy, SHA-256
`0c9f798186390a0b78c7bffed684e13b2f449a9bf2a23f38c2b22149b45b8f22`,
corrected the authority to the official 101-row `54ae4c…` order and set both
aggregate local equality gates to false, but represented Moist encode/decode
through one encoder-derived field.

The current schema-v3 policy, SHA-256
`a0c93bee826ebff341ee7023564f98653ae15544420fc07098a374e413a6066a`,
retains the official order and separately records Scheme encode/decode, Moist
encode, and Moist decode indices and match flags. Its exact false-index sets
are 92–100 for Scheme, 58–60 plus 65–67 plus 96–100 for Moist encode, and
96–100 for Moist decode. Its `record_status` is
`current-state-audit-with-required-repairs`. It is a truthful pre-repair
inventory, not evidence that either local codec is compatible.

The Scheme registry differs at all nine entries 92–100:

| Tag | Deployed Flat | Scheme registry / v1 policy | Moist encode/decode |
| ---: | --- | --- | --- |
| 92 | `bls12_381_G1_multiScalarMul` | `insertCoin` | `bls12_381_G1_multiScalarMul` |
| 93 | `bls12_381_G2_multiScalarMul` | `lookupCoin` | `bls12_381_G2_multiScalarMul` |
| 94 | `insertCoin` | `unionValue` | `insertCoin` |
| 95 | `lookupCoin` | `valueContains` | `lookupCoin` |
| 96 | `unionValue` | `valueData` | `scaleValue` |
| 97 | `valueContains` | `unValueData` | `unionValue` |
| 98 | `valueData` | `scaleValue` | `valueContains` |
| 99 | `unValueData` | `bls12_381_G1_multiScalarMul` | `valueData` |
| 100 | `scaleValue` | `bls12_381_G2_multiScalarMul` | `unValueData` |

In Scheme, `src/plutuss/builtins.ss` assigns descriptor indices by registration
order; `src/plutuss/flat.ss` writes `bdesc-index` and decodes by indexing
`builtins-vector`. Thus both directions are self-consistent locally but
ledger-incompatible for all nine tags.

Moist is not a complete correction oracle. `Moist/Plutus/Encode.lean` and
`Decode.lean` are both wrong at 96–100. In addition, the Moist encoder alone
is wrong at the older BLS tags 58–60 and 65–67:

| Tags | Deployed and Moist decode | Moist encode |
| --- | --- | --- |
| 58–60 | G1 compress, uncompress, hash-to-group | G1 hash-to-group, compress, uncompress |
| 65–67 | G2 compress, uncompress, hash-to-group | G2 hash-to-group, compress, uncompress |

After normalizing only Moist's `SerializeData` constructor spelling to the
official textual `serialiseData`, the full encoder inventory has SHA-256
`f969ce6e65df7cfc6b79242f813400eed0965084354485df2745137ef3e4851e`
(11 tag mismatches), while the decoder inventory has SHA-256
`7f71465307ccaaba36f5a8d482a3e366aedb7c902b4cedd0f7e2e93f89579960`
(5 tag mismatches).

The v2 schema limitation is closed in v3: `moist_encode_index`/`match` and
`moist_decode_index`/`match` now make the BLS encode-only asymmetry explicit.

This does not change the 101/65/36 set counts. All nine Batch-6 functions and
the six older affected BLS functions are checker-unsupported, so the 65-name
checked symbolic/refinement artifact set does not use a mismatched tag.
However, the public Scheme concrete Flat codec accepts and implements the nine
Batch-6 functions, so its raw artifacts are corrupted across the ledger
boundary. The v1 Stage-0 policy was directly affected; v2 corrected authority,
and v3 now records the official order plus both local directions without
deriving authority from either local enumeration.

The `ac40` and vendored conformance trees each contain 127 affected-family
programs: 24 G1 MSM, 24 G2 MSM, 15 `insertCoin`, 2 `lookupCoin`, 9
`unionValue`, 12 `valueContains`, 6 `valueData`, 28 `unValueData`, and 7
`scaleValue`. They are all textual `.uplc` fixtures; the corpus contains no
`.flat` fixture. Consequently the conformance runs above cannot expose the tag
defect. The existing refinement artifact test serializes `addInteger` only and
also cannot expose it.

One surfaced-name drift was found: the official name is `serialiseData`.
Scheme uses that spelling. Moist's tag and parser mapping are correct, but
`Pretty.lean`, `PrettyHuman.lean`, and MIR rendering emit `serializeData`.
Because this builtin is checker-unsupported, counts do not change; Stage 0
must nevertheless use the official name in policy evidence and inventory the
noncanonical renderer spelling.

### Variant-C-to-E candidates

Variant E turns on the bounded/ensurable builtin paths and switches three
string implementations. Static source extraction finds 32 supported
denotation/error/cost candidates:

```text
addInteger
andByteString
appendByteString
appendString
byteStringToInteger
complementByteString
consByteString
constrData
countSetBits
decodeUtf8
divideInteger
encodeUtf8
equalsByteString
equalsString
findFirstSetBit
indexByteString
lessThanByteString
lessThanEqualsByteString
lessThanEqualsInteger
lessThanInteger
modInteger
multiplyInteger
orByteString
quotientInteger
readBit
remainderInteger
rotateByteString
shiftByteString
sliceByteString
subtractInteger
writeBits
xorByteString
```

Sorted one-name-per-LF digest:

```text
58a84617b15394132e22a3391429cd9acc7074e5a749291db51fcb59a0547868
```

This is an inventory seed, not a substitute for the proposal's required
fixture-by-fixture denotation, error, and cost review across all 65 candidates.

## Conformance authority and delta

Pinned trees:

```text
Plutus 1.63 conformance subtree:
afaaf59d3bd6cdb7ba1443a84e7f5bafbe40be05

77f200 conformance subtree:
f146c0593e9a156635df24bc5e9f6b50c1652cdf
```

Exact command:

```sh
git -C /tmp/plutuss-pv11-audit.ipRumd/plutus \
  diff --shortstat \
  ac40fae4dea9dcad51b38a9c5c48148655cb13a2..\
77f200046d16ba7d06f396193b0dd085a5bbbedb \
  -- plutus-conformance
```

Result:

```text
322 files changed, 2468 insertions(+), 1440 deletions(-)
```

Name-status classification:

```text
17 added
5 deleted
281 modified
19 renamed
```

The raw Git-emission-order `git diff --name-status` evidence has SHA-256:

```text
772b02ece49826fbfe61d83dc86297b69dd294626fe605379b48fc6bdcf1e030
```

Whole-line `LC_ALL=C sort` instead has SHA-256
`ac1e9f160e1b0e6857025d3414bd4f0a918de9144069448a0a9f301013d6461c`;
the two identities are not interchangeable.

All 322 paths classify into:

- BLS12-381 fixture families;
- Value constant fixtures;
- the checker-unsupported `valueContains` family; or
- `plutus-conformance/agda/Spec.hs` and
  `plutus-conformance/plutus-conformance.cabal`.

There is no change to a fixture family in the checked 65-name subset.

### W0.2 authoritative fixture inventory

The deployed `ac40` tree, not the newer snapshot, is the expected-result
authority. A sorted `git ls-tree` inventory was frozen for:

- `listData`, `mapData`, and `unConstrData`;
- `dropList` and `expModInteger`;
- `indexArray`, `lengthOfArray`, and `listToArray`;
- array constants; and
- all five builtin-constant case families.

It contains 144 programs, 144 expected results, and 144 expected budgets.
None of the 432 files changes at `77f200`.

The sorted `mode type blob<TAB>path` inventory digest is:

```text
bb90ba44ae56bd4297e01a8c19b04420485c5973024ba7bc8ec151ceaf75ca72
```

Program counts:

| Family | Programs |
| --- | ---: |
| listData | 1 |
| mapData | 1 |
| unConstrData | 2 |
| dropList | 16 |
| expModInteger | 86 |
| indexArray | 3 |
| lengthOfArray | 2 |
| listToArray | 2 |
| array constants | 5 |
| builtin-constant case | 26 |

The deployed `unConstrData-01` expected blob
`e1269449876c9df6eb94f69f0292881a98a824da` is:

```text
(program
  1.0.0
  (con (pair integer (list data)) (1278, [B #ff31, I -7972, List [List []]]))
)
```

The failure expected blob is
`ccc477ffed6858ba063f66277ffe0b2b535597f8` and contains
`evaluation failure`.

For the Scheme concrete Value-preservation control, pin the deployed fixture
`builtin/constant/value/empty/empty` rather than silently substituting its
newer renamed counterpart. Its deployed blobs are:

```text
program:  7d7c99a0689612682f9c9fcc18c197c0d5e5c49f
expected: f3491084cfa5b98ad7dbde1d6799abe905552c38
budget:   d9531fb66be6b5334c3c8d69a286e743f747b31d
```

The program and expected value are `(program 1.0.0 (con value []))`.

## Read-only executable baseline

This baseline was run after notifying the implementation agent that no other
build was active. It made no product-source edit. Captured log hashes below
include `/usr/bin/time -p` output and are observation identifiers, not
cross-host semantic gates.

Toolchain:

```text
Lean 4.24.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
Lake 5.0.0-src+797c613
Zig 0.15.2
Chez Scheme 10.0.0
Z3 4.13.3
```

### Moist build and official-fixture baseline

Working directory: `/home/sho/io/wip/moist`.

| Command | Exit | Elapsed | Outcome | Captured-log SHA-256 |
| --- | ---: | ---: | --- | --- |
| `lake build` | 0 | 0.64 s | 423 jobs completed; linter warnings only | `7496ed32e2d39ff83df76a95e85a63008c687894dc3546cc521c284b8ae1d769` |
| `lake exe conformance …/builtin/semantics/listData` | 0 | 0.66 s | result and budget 1/1 | `21ee7593c6cbdea0e064d43fd25a50608e2fca828ebbb27bbbc7341a85d5d615` |
| `.lake/build/bin/conformance …/builtin/semantics/mapData` | 1 | <0.01 s | known-red baseline: evaluation failure, 0/1 | `140b6eaff6ea8771fa5a26b884086327b9dd8c4a431901096b2f209afaad7dcd` |
| `.lake/build/bin/conformance …/builtin/semantics/unConstrData` | 1 | <0.01 s | known-red baseline: wrong success shape, 1/2 | `5f96ecf5b26c7ba17728a3aba4f59551fd07fbbe5d2f3c9901894cdf11e43562` |
| `.lake/build/bin/conformance …/builtin/constant/array` | 0 | <0.01 s | result and budget 5/5 | `c97b5846b1bbad877f09942a42ca1b8a2de514c27fd9cf04fd29e0424ff4527d` |
| `.lake/build/bin/conformance …/term/constant-case` | 0 | <0.01 s | result and budget 26/26 | `7e55ad8413340d7f7d77abb5c324187aba6b2dfecc28e1314640d900c054d3d2` |
| `.lake/build/bin/conformance …/uplc/evaluation` | 1 | 0.31 s | diagnostic full baseline: results 714/1003; budgets 670/714 | `e4ee9e35e7b78f940f3428fe75deb923057b9cb8fef991ae09d49cb3dcfd0abb` |

The full runner reports 289 evaluation mismatches and 44 budget mismatches.
These include broad unsupported/incomplete crypto, BLS, Value, cost, and
phase-boundary families as well as the focused `mapData` and `unConstrData`
defects. It is a successfully captured known-red baseline, not a passing
release gate.

### Plutuss focused fixtures, suites, and examples

Working directory: `/home/sho/io/plutuss`.

The Scheme concrete runner used:

```sh
/home/sho/.local/bin/chez --script tools/conf.ss FILTER
```

| Official fixture filter | Exit | Elapsed | Result plus budget | Captured-log SHA-256 |
| --- | ---: | ---: | ---: | --- |
| `/builtin/semantics/listData` | 0 | 0.72 s | 1/1 | `3bc822a6566b7c616da42c850bc532d34af19f697a535dbcdd2980bbb7d2976e` |
| `/builtin/semantics/mapData` | 0 | 0.74 s | 1/1 | `3b1cd872f168c4a6c545d1a8e690db10bc398c5e1d27fe261ede0a47f1e69d1d` |
| `/builtin/semantics/unConstrData` | 0 | 0.73 s | 2/2 | `4955ab8597172314a8168f9f8d54fa20af8ded08a6b0933c277c15373f36334f` |
| `/builtin/constant/array` | 0 | 0.73 s | 5/5 | `3934ea77e53017c49aba54109c28f36c1e832a8c9b185299ec81445e9829b8cc` |
| `/term/constant-case` | 0 | 0.74 s | 26/26 | `a1567765e45011148264620be47c2be05cca9ee2f5b101707d42dfd1974e8bf1` |

The checked compiler and refinement suites were:

| Command | Exit | Elapsed | Outcome | Captured-log SHA-256 |
| --- | ---: | ---: | --- | --- |
| `Test/SMT/run.sh` | 0 | 16.68 s | all 15 groups pass | `84304a0d1f651054106fc77d965e3669c03a8e756d2bde8f1d459c160eb9c72b` |
| `Test/Refine/run.sh` | 0 | 7.22 s | all 8 groups pass | `425fc27cc164a74f3800e3e4e468f8bad3f8375fdb4114a545b9cb0b92c6e832` |

All executable examples exited zero:

| Example | Elapsed | Outcome | Captured-log SHA-256 |
| --- | ---: | --- | --- |
| `example-symbolic.ss` | 0.54 s | 15/15 pass | `78a4700b2bc8a80137dfbe01f1c89570bed04f1717a4bc4be318d3ca98cb5211` |
| `example-advanced-symbolic.ss` | 0.50 s | 12/12 pass | `37ae8d8e6ef628bc8f137db8976b8f98d2ff673adc675c37f5385ce89d091b28` |
| `prove-sum.ss` | 2.54 s | bounded and inductive demonstrations complete | `6fd8656945a4cee4d26748e75f7de47d0e2cb83b2025ec9f86ab56c9e2009c7b` |
| `example-find.ss` | 0.36 s | 4/4 pass | `6fe31b78b158dff8cc23a304b76e792dfad095012128c328977a37c01459c70b` |
| `example-refinement.ss` | 1.51 s | expected inconclusive coverage gates and broken-identity SAT diagnostic | `cca98f28a65cc463356aab74b5f0882e1527ec07b48b6c2c716c8de758db02c0` |

An exit-zero refinement example does not close the production symbolic-coverage
gate: it explicitly reports `proof-unavailable`, and its broken identity is a
model-level violation rather than a decoded/replayed counterexample.

## Final Stage-0 recommendation

**Accept the regenerated v3 policy only as a truthful pre-repair inventory;
reject any compatibility or release pass.** The 65/36 semantic scope remains
unchanged, but the manifest/policy gate must:

- bind both Plutus commit aliases and their shared semantic tree;
- keep the ordered 101-name authority derived directly from the deployed
  `Flat DefaultFun` instance, including official `serialiseData`, and pinned
  by the `54ae4c…` inventory above;
- record, rather than conceal, the nine Scheme, eleven Moist-encode, and five
  Moist-decode tag mismatches;
- add one table-driven official-name/tag differential across all 101 entries;
- retain the exact 65/36 and 5/9 Batch-6 sets above;
- use deployed `ac40` fixture blobs as authority;
- do not call the Koios vector authoritative;
- replace the provisional cost section with a synced-node tip, exact protocol
  JSON, canonical vector bytes, and executable identities before release; and
- execute the frozen fixture inventory with the deployed Variant-E evaluator
  and authoritative cost model before accepting W0.2.

The supported W0.2 semantic implementation can proceed only with its
whole-AST fail-closed rule ensuring every unsupported builtin is rejected
before Flat artifact emission. Scheme's public raw Flat codec remains
release-blocked until its 92–100 mappings are corrected. Moist cannot serve as
the Flat oracle until both its older BLS encoder permutation and its 96–100
encoder/decoder mappings are corrected and independently compared with the
deployed instance.
