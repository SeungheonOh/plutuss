# Validation ledger

Status: baseline and review evidence
Evidence through: 2026-07-31

This ledger records observations, including failures. “Pass” means the command
completed for the stated baseline; it is not a release claim.

## Environment

```text
Chez Scheme 10.0.0
Z3 4.13.3
Plutuss-directory host/default Lean 4.32.2, commit f3b06c705e6c85f5314019d5d3baab0fec5b580c
Plutuss-directory host/default Lake 5.0.0-src+f3b06c7
Moist pinned `lake env lean` 4.24.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
Moist pinned Lake 5.0.0-src+797c613
Zig 0.15.2
```

All Moist build and axiom evidence is bound to the pinned 4.24.0 toolchain,
not the host/default 4.32.2 selection observed from the Plutuss directory.

Repository state before documentation:

```text
Plutuss c8d5767, branch uplc-smt-compiler
Moist   7030ca3, branch sho/smtcompattempt3
Plutuss pre-existing untracked file: Jul30Prompt.md
```

At the initial baseline, `Jul30Prompt.md` was not read, edited, staged, or
removed. It was later read under explicit technical-lead direction to design
Proposal 04 and perform the final requirement audit. It remains unmodified,
untracked user work with SHA-256
`5882fea2a3d24d60c800382f3d9092e2ab60a3efa707be1614b8401bba3eaaaa`.

## Plutuss symbolic compiler suite

Command:

```sh
Test/SMT/run.sh
```

Result: **PASS**, elapsed 16.56 seconds.

Observed groups:

| Group | Assertions |
| --- | ---: |
| Constant provenance | 47 |
| Constant provenance matrix | 60 |
| Structural prelude | 209 |
| Builtin policy | 652 |
| Checked boundary | 66 |
| Prelude DAG | 44 |
| Recursive constants | 13 |
| Query assertions | 50 |
| Strict solver protocol | 15 |
| Declaration order | 3 |
| General observations | 45 |
| Ground builtin matrix | 545 |
| Symbolic builtin matrix | 521 |

The passing provenance tests include expectations now known to disagree with
concrete Cardano behavior. Their pass is evidence of a stable regression in the
wrong model, not evidence of semantic correctness.

## Plutuss refinement suite

Command:

```sh
Test/Refine/run.sh
```

Result: **PASS**, elapsed 6.59 seconds.

Observed focused groups include 42 frontend checks, 13 accepted and 13 rejected
exact-Z3 cases, 14 all-kind cases, 17 semantic checks, plus aggregate,
cache, and retry coverage.

## Refinement example

Command:

```sh
chez --script example-refinement.ss
```

Result: **PASS** as an executable example.

Observed behavior:

- identity: inconclusive only at the production symbolic-coverage gate;
- exact/inlined identity: same;
- broken identity: SAT model-level violation.

No model was decoded or concretely replayed.

## Moist proof build

Command:

```sh
flock /tmp/moist-lean-build.lock \
  taskset -c 0-7 env LEAN_NUM_THREADS=8 lake build
```

Working directory: `/home/sho/io/wip/moist`

Result: **PASS**, 423 jobs, approximately 3.54 seconds on replayed build.
Lean reported linter warnings. A source scan found no `sorry`, `axiom`, or
`admit` under the SMT proof tree. No theorem was found that proves
`CompleteOutcomes m (evalSym fuel rho term)` for every accepted production
input.

## plutuz build and official fixture checks

Commands:

```sh
zig build
./zig-out/bin/plutuz \
  /home/sho/io/plutuss/plutus/plutus-conformance/test-cases/uplc/evaluation/builtin/semantics/listData/listData.uplc
./zig-out/bin/plutuz \
  /home/sho/io/plutuss/plutus/plutus-conformance/test-cases/uplc/evaluation/builtin/semantics/mapData/mapData.uplc
```

Working directory: `/home/sho/io/wip/moist/plutuz`

Result: **PASS**. `listData` returns Data List and `mapData` returns Data Map.

## Moist official-fixture differential

Commands:

```sh
lake exe conformance \
  /home/sho/io/plutuss/plutus/plutus-conformance/test-cases/uplc/evaluation/builtin/semantics/listData

lake exe conformance \
  /home/sho/io/plutuss/plutus/plutus-conformance/test-cases/uplc/evaluation/builtin/semantics/mapData
```

Working directory: `/home/sho/io/wip/moist`

Results:

```text
listData: 1/1 pass
mapData:  0/1 pass
FAIL [root] mapData: evaluation failed (expected success)
```

Interpretation: `listData` text succeeds because the Moist parser specializes
the literal to `ConstDataList`. The Flat decoder emits generic `ConstList`, and
the symbolic provenance test predicts an error for the same typed constant.
`mapData` confirms the deeper defect even in text: Moist does not accept the
official typed `(list (pair data data))` fixture.

## Refined builtin Flat serialization reproduction

Minimal refined definition:

```scheme
(define/refined (plus-one (x integer))
  #:requires ()
  #:returns (result integer)
  #:ensures ()
  #:total
  [(builtin addInteger) x (con integer 1)])
```

Observed:

```text
refined-apply with 41 => 42
flat-encode-program after name->debruijn =>
  Exception in bdesc-index: addInteger is not of type bdesc
```

Root boundary:

- `refine/core.ss` snapshots builtin descriptors to immutable symbols;
- `flat.ss` assumes the builtin node contains a descriptor and calls
  `bdesc-index`.

## Concrete list-Data Flat differential

Program:

```text
[(builtin listData) (con (list data) [I 1])]
```

Observed Flat bytes:

```text
010100374e97ae1101010001
```

Observed behavior:

| Path | Result |
| --- | --- |
| Plutuss concrete CEK before encode | success: Data `List [I 1]` |
| Plutuss Flat encode/decode | byte-identical roundtrip |
| Plutuss concrete CEK after decode | success: Data `List [I 1]` |
| plutuz official fixture | success |
| Plutuss checked symbolic text normalization | success path |
| Plutuss checked symbolic Flat normalization | error path |

`Test/SMT/constant-provenance.ss` explicitly expects the last disagreement.
That expectation must be corrected with the Moist oracle and Scheme port.

## Vendored official Plutus conformance baseline

Vendored Plutus sparse clone: `77f2000` from 2026-07-10.
Cases discovered: 1003.

Direct command:

```sh
taskset -c 0-7 chez --script tools/conf.ss
```

Direct result: runner aborts on a true foreign-library exception because
`condition/report-string` is unbound under Chez 10.

With a temporary top-level exception-formatting compatibility shim supplied to
Chez without editing repository sources:

```text
TOTAL=1003
result-pass=960
full-pass=960
failures=43
```

Failure classification:

- 38 ECDSA/Schnorr secp256k1 vectors: host lacks `libsecp256k1.so`; the actual
  foreign failure is `no entry for "secp256k1_context_create"`.
- 5 updated invalid Value-literal cases: Plutuss accepts input the current
  conformance suite expects to reject.

The repository's 999/999 documentation is stale for the vendored suite.

## 2026-07-29 — Proposal 01 local implementation validation

Baseline revision: Plutuss `c8d5767` with an uncommitted bounded patch.

Product diff:

- `src/plutuss/flat.ss`: one private resolver for the existing `bdesc`,
  symbol, and string representations; unknown/invalid values raise with
  `flat-encode-program` attribution. Resolution occurs before the builtin node
  tag is written.
- `Test/Refine/artifact-parity.ss`: one compact eight-check regression.
- `Test/Refine/run.sh`: one harness entry.

No shared resolver, AST-wide prevalidation, alias/case-fold/numeric
representation, builtin-policy/semantic change, snapshot change, or unrelated
product edit was introduced.

Focused command:

```sh
CHEZSCHEMELIBDIRS="$PWD/src" \
  chez --script Test/Refine/artifact-parity.ss
```

Result: **PASS**, 8 checks, approximately 0.32 seconds.

The regression covers:

- `uplc-eval` of `refined-apply plus-one 41` returning 42;
- immutable snapshot-symbol representation;
- identical `bdesc`, symbol, immutable-string, and mutable-string bytes;
- `name->debruijn (refined-function-term plus-one)` Flat encode/decode;
- decoded `machine-run` application returning 42;
- byte-identical decode/re-encode;
- encoder preservation of a direct mutable caller string plus returned-byte
  no-alias behavior; and
- stable `flat-encode-program` assertion `who`, message/phase, and irritants for
  unknown symbol/string and an invalid object, with no returned bytevector.

Required suite commands and results:

```text
Test/Refine/run.sh                 PASS, 7.85 s
Test/SMT/run.sh                    PASS, 17.27 s
chez --script example-refinement.ss
                                    PASS, 1.32 s
```

The refinement suite includes the new 8-check regression. The SMT suite's
existing groups all remain green. The example retains its expected
proof-unavailable coverage gates and broken-identity model-level violation.

Diff checks:

```text
git diff --check                                      PASS
new-file trailing-whitespace check                    PASS
authorized product-path status/diff inspection        PASS
```

The protected pre-existing `Jul30Prompt.md` remains unmodified.

Post-code review found one test-only omission: the regression encoded a mutable
caller string but did not first retain evidence that the encoder itself left
that input unchanged. The existing check now captures input preservation before
the deliberate caller mutation and combines it with the no-alias assertions;
no new test case or product-code change was added. Focused validation remained
8/8 passing (0.32 seconds), and `Test/Refine/run.sh` passed again (7.15
seconds).

Final post-code verdict: **ACCEPT**. The independent adversarial sweep covered
the complete diff and source order, stable condition contract, caller-input
preservation/no-alias behavior, all 101 builtin descriptor/name
parity/index/roundtrips (519 claims), invalid and deep-term attacks, full
Refine/SMT suites, the example, and the original reproduction. Proposal 01
mitigates only the builtin serializer sub-defect; R-002's exact artifact
binding and every semantic/symbolic gate remain open.

## 2026-07-30 — Proposal 02 pre-code rejection and redesign evidence

The first Proposal 02 design was **REJECTED AS WRITTEN** before product
implementation. It proposed Data-specialized canonicalization plus an
unaudited one-name policy reduction, but did not retain generic compound types
through CEK, readback, equality, encoding, or dynamic SMT values.

Source review established:

- generic Moist `ConstList`, `Pair`, and `ConstArray` omit their type
  parameters;
- `Machine.step` discards the type from `Term.Constant` on entry to `VCon`;
- `Readback.termEq` compares constant payloads while ignoring `BuiltinType`;
- `Encode` infers generic types and has no complete array value branch;
- generic `mkCons` does not enforce head/element type equality;
- `writeBits` can accept a wrong-typed empty generic list; and
- the Scheme concrete runtime retains `(type . value)` correctly, but the SMT
  exact/symbolic port loses equivalent metadata.

Focused official `unConstrData` evidence:

```text
Moist conformance: 1/2
unConstrData-fail: pass
unConstrData-01: mismatch
actual:   PairData (Data.I tag, Data.List fields)
expected: Pair Integer (ConstDataList fields)
type:     pair integer (list data)
```

The first policy draft was superseded after the mainnet profile changed before
implementation. Current evidence pins protocol 11, Plutus V3, Plutus Core
1.1.0, `DefaultFunSemanticsVariantE`, and all 101 official Flat builtin names. The
checker implements 65 and rejects 36: `expModInteger`, `dropList`, and all
three array operations stay in scope for complete repair; both MSM and seven
Value/Coin Batch-6 functions are ledger-live but
`unsupported-by-compiler`.

The current profile also deploys builtin-constant casing for bool, unit,
integer, list, and pair, plus phase-1 limits of recursive universe size 32 and
1024 `Constr` fields. W0.2 therefore requires complete recursively typed
arrays, exact casing, and a whole-AST preflight before optimization or CEK,
including dead/delayed/unreachable terms. Its checked type allowlist admits
the implemented scalar/Data/list/pair/array universe and recursively rejects
BLS and Value types.

Source review also found that Moist encodes/decodes array universe types with
legacy atom tag 9, which is BLS G1 in deployed Plutus. W0.2 must use the
official ProtoArray tag 12 in both directions and reject the legacy bytes.
Moist must likewise add a tag-only Value type and reject it before payload
decode rather than aliasing it to Data. Scheme's raw concrete Value
parser/codec/CEK remains unchanged; only its checked symbolic preflight rejects
Value. A named theorem must prove successful preflight entails complete
profile validity for every subterm, under a Stage-0-frozen Lean
foundation-axiom allowlist.

Scheme Flat review additionally found that naked proto list/pair tags and
trailing type tags can be accepted and normalized. W0.2 must require
kind-correct complete applications and total terminated-vector consumption,
folding naked proto, legacy array, and trailing-tag rejection into the existing
compact Flat canonicality row.

The node-release-page commit
`f92b7d7d82622a26caf456a6be33859f697e2cfc`, release-tag commit
`ac40fae4dea9dcad51b38a9c5c48148655cb13a2`, and shared semantic tree
`06ecf914b4a9ac66b3c8c932f7c65eaf60a01311` jointly bind deployed
provenance; the commit objects are distinct while their tree/content is
identical. The
separately pinned `77f200046d16ba7d06f396193b0dd085a5bbbedb`
conformance corpus differs in 322 files (2,468 insertions, 1,440 deletions);
Stage 0 must use deployed expected results or audit that exact delta and run
selected fixtures with the deployed evaluator/profile/cost model.

The five huge-count `dropList` restricting-run failures are not recorded as
denotational failures. Those fixtures have ordinary expected values and
saturated budgets; future semantic comparison must run in counting mode and
check `.budget.expected` separately.

The current pre-code design uses exact type parameters on generic compound
constructors, recursive executable/propositional well-formedness, dynamic SMT
type tags, typed equality/encoding, full arrays and casing, the official
`unConstrData` result, phase-1 bounds, current-mainnet cost binding, and atomic
Moist/Scheme compatibility evidence. No W0.2 product code has been changed.

### Revised current-mainnet pre-code verdict

Research verdict: **ACCEPT**. The reviewer explicitly rechecked the
PV11/Variant-E/deployed-evaluator profile, all-101 versus 65/36 distinction,
active-cost evidence policy, conformance-corpus delta, official array and
Value universe tags, casing, `unConstrData`, phase-1 boundaries, preflight
proof/axiom gate, exact Scheme boundary, and sparse test economy.

Adversarial verdict: **ACCEPT FOR IMPLEMENTATION, NOT RELEASE**. The reviewer
rejected malformed Flat normalization, evaluated-path-only validation,
partial arrays/casing, Value-to-Data aliasing, unsupported-family expansion,
unfrozen proof assumptions, and corpus/cost overclaiming. The final design
resolves those pre-code blockers.

Documentation validation after both gates:

```text
pre-fork profile/count contradiction search     no matches
required current-profile/gate assertion search  all present
local Markdown target check                      pass
new-document trailing-whitespace check           pass
git diff --check -- documentation path           pass
```

This authorizes Proposal 02 Stage 0 only. It closes no risk and makes no
stable, production, compatibility, coverage, or release claim. Stage 0 and
every semantic/port checkpoint still require independent review and
adversarial validation.

## 2026-07-30 — Exact-identity refinement workflow checkpoint

Base revision: Plutuss
`c8d57678c4c18854daf3ec4998d6eb0da6c8797e` on
`uplc-smt-compiler`.

Implementation was developed and reviewed in isolated worktree
`/home/sho/io/plutuss-refinement-workflow`, branch
`codex/refinement-workflow`, then applied as a feature-only delta to the shared
worktree. The shared tree's pre-existing Proposal 01/official-Flat paths and
unrelated `Jul30Prompt.md`/program-ledger work were preserved.

### Feature-only scope

An alternate index initialized from the base revision contained exactly:

```text
M  README.md
M  Test/Refine/run.sh
A  Test/Refine/workflow-z3.ss
M  docs/REFINEMENT_TYPES.md
A  example-refinement-workflow.ss
M  src/plutuss.ss
M  src/plutuss/refine.ss
M  src/plutuss/refine/diagnostics.ss
A  src/plutuss/refine/workflow.ss
```

Only the `Test/Refine/workflow-z3.ss` runner line belongs to this feature.
The adjacent `artifact-parity.ss` line/file belongs to the inherited Proposal
01 seed and is excluded from the workflow patch.

Feature-only binary/full-index diff:

```text
SHA-256 33b4989885a8f716b03db4f3f51776c5e84044a4a8c9210c6073e43be39cadfb
bytes   73541
stat    9 paths, 1701 insertions, 12 deletions
```

Final shared path hashes:

```text
README.md
  0ea0b72f5e4ee6229c59f6c30dfc423abc89189e9182018c9996bb5c7fa8cde7
Test/Refine/run.sh
  ead4f3649bcf4ff4edb0314f98361b109c29ac6b445efeceb69afe398dd0a29c
Test/Refine/workflow-z3.ss
  0b0fc8c10100428bf3daa7ef7e364d5c3fef2a7dac909159ac6e225748b0d710
docs/REFINEMENT_TYPES.md
  18b4a7610a3ae3046c100f3198e2ade469fb5f7535d7a07de7eac60b030d6bd1
example-refinement-workflow.ss
  536fb791833477f49cddcd9229c523bac06ae57ff509ebe1391e0c223c878320
src/plutuss.ss
  029ccd642bf73621956990212e3e3d2fb4d59091763b12f9aeaa4429869e1106
src/plutuss/refine.ss
  cc67adde4276e97f151d593540ed4ab8546b137af14219ad67d22d160635eaa2
src/plutuss/refine/diagnostics.ss
  286e1fcece5ced0a00e6c0024084eda41f2a02b2c06deebd877b2168c19ef54d
src/plutuss/refine/workflow.ss
  0ad8e1f44a2f0d77e417514e76d83e0ac2a04885553fa9a1ad2eec8fafbdefbb
```

The `run.sh` hash includes both its pre-existing Proposal 01 runner entry and
the new workflow entry; the feature-only diff hash above isolates the latter.
All other eight feature paths match the independently accepted isolated
candidate byte for byte.

### Semantics and diagnostic boundaries

- Bundles are sealed, immutable, named inventories of exact predicate
  identities. Ordered composition rejects empty input, overlap, duplicates,
  and transitive same-name/different-identity ambiguity.
- Cases validate exact two-way `eq?` coverage of the bound definition's
  `requires`, `ensures`, and optional `errors-when` predicate identities.
  Repeated clauses are deduplicated only for coverage; applications and
  arguments remain backend obligations.
- Workflows require at least two unique case names and definition identities,
  execute every case left to right with one shared verifier, and aggregate by
  `invalid > counterexample > dependency-failed > inconclusive > vacuous >
  verified`.
- Canonical evidence exposes every case/obligation/model/limitation, model
  roles, ordered child statuses/counts, independent-case scope, and
  non-cryptographic fingerprint kind. It serializes no checked query object
  and invents no solver, artifact, proof, or replay provenance.
- Existing backend statuses, `refinement-report`, compiler, solver, cache, CLI,
  lowering, syntax, and core descriptor semantics are unchanged.

### Focused and full validation from the shared tree

```sh
CHEZSCHEMELIBDIRS="$PWD/src" \
  /home/sho/.local/bin/chez --script Test/Refine/workflow-z3.ss
```

Result: **PASS**, 17 checks. The single focused file covers exact identity and
phase coverage, transitive ambiguity rejection, canonical phase order,
distinct definitions, all-case aggregation, the accepted precedence, complete
query-free evidence, byte-stable serialization of one sealed result, a broken
treasury body that omits the batch bound, and mixed
`invalid`/`counterexample` evidence that preserves the unreplayed violation
model. It selects violation evidence only when expected is `unsat`, actual is
`sat`, and kind is non-fuel; the input-domain SAT witness is separately labeled
`domain-witness-model`.

```text
bash Test/Refine/run.sh
  PASS: aggregate facade; frontend 42/42; artifact parity 8/8;
        workflow 17/17; exact Z3; all kinds 14/14; semantics 17/17;
        cache; solver retry

bash Test/SMT/run.sh
  PASS: every group; builtin policy 679/679; ground 545/545;
        symbolic 521/521

chez --script example-refinement.ss
  PASS: expected inconclusive sound cases and broken-identity violation

chez --script example-refinement-workflow.ss
  PASS: aggregate inconclusive; concrete (3,2,4,8) authorized;
        concrete (3,2,9,8) denied

git diff --check
  PASS
```

### Independent review

Research product-fit review: **PASS** after canonical phase ordering and
truthful ledger-agnostic/Cardano non-goal wording.

Adversarial release review: initial diagnostics/test **REJECT** because a mixed
aggregate could mask a retained violation model and the test selected the
first arbitrary SAT obligation. After adding aggregate origin/scope and child
statuses, obligation model roles, violation-aware replay, explicit
non-cryptographic fingerprint facts, no-cross-case limitation, and the exact
non-fuel violation selector, the reviewer returned **PASS** on source hashes
`0ad8e1f...`, `286e1fc...`, and `0b0fc8c...`, focused 17/17, and full Refine.
Final shared content matches those accepted hashes.

### Non-goals and remaining limitations

This checkpoint proves independent definitions only. It does not prove a
cross-case state transition, provide typed Datum/Redeemer/ScriptContext/Value
schemas, validate signer/value/output/token rules, bind or roundtrip the
deployment artifact for each result, identify/reproduce the solver session,
decode/recheck/replay a model, certify symbolic outcome coverage, or enable a
stable/production/release claim. No risk is closed.

Next implementation feature: **TBD by technical-lead decision**. This ledger
does not authorize a follow-on change.

## 2026-07-30 — Explicit interface-entailment checkpoint

Base: accepted D-013 shared workflow state over Plutuss
`c8d57678c4c18854daf3ec4998d6eb0da6c8797e`.

Proposal 03 was implemented and reviewed in isolated worktree
`/home/sho/io/plutuss-interface-entailment`, then applied as an eight-path
incremental delta to the shared tree. The accepted content manifest is the
common authority:

```text
edfc887f4601b8a783800a9d8443d7961844b71af2fee1fd02ffa11c956f05f9
```

Two patch serializations describe the same accepted content and are not
contradictory:

- normalized eight-diff text stream: 1,717 lines / 68,215 bytes, SHA-256
  `c8e7708b3e4238b9ae25ad5c922d2f6146e7845c09953b7a8f20e1a8f80f919b`;
- shared canonical binary/full-index tree diff: 69,790 bytes, SHA-256
  `5adf0f3388f5d25261d71929d0fff7a2ea02121e2c4d7c90340b743ad3262142`.

The exact normalized command, run from
`/home/sho/io/plutuss-interface-entailment`, was:

```sh
( diff -u --label a/README.md --label b/README.md \
    /home/sho/io/plutuss-refinement-workflow/README.md README.md || true
  diff -u --label a/Test/Refine/run.sh --label b/Test/Refine/run.sh \
    <(sed '/Test\/Refine\/artifact-parity\.ss/d' \
      /home/sho/io/plutuss-refinement-workflow/Test/Refine/run.sh) \
    Test/Refine/run.sh || true
  diff -u --label /dev/null \
    --label b/Test/Refine/interface-entailment-z3.ss \
    /dev/null Test/Refine/interface-entailment-z3.ss || true
  diff -u --label a/docs/REFINEMENT_TYPES.md \
    --label b/docs/REFINEMENT_TYPES.md \
    /home/sho/io/plutuss-refinement-workflow/docs/REFINEMENT_TYPES.md \
    docs/REFINEMENT_TYPES.md || true
  diff -u --label a/src/plutuss.ss --label b/src/plutuss.ss \
    /home/sho/io/plutuss-refinement-workflow/src/plutuss.ss \
    src/plutuss.ss || true
  diff -u --label a/src/plutuss/refine.ss \
    --label b/src/plutuss/refine.ss \
    /home/sho/io/plutuss-refinement-workflow/src/plutuss/refine.ss \
    src/plutuss/refine.ss || true
  diff -u --label a/src/plutuss/refine/diagnostics.ss \
    --label b/src/plutuss/refine/diagnostics.ss \
    /home/sho/io/plutuss-refinement-workflow/src/plutuss/refine/diagnostics.ss \
    src/plutuss/refine/diagnostics.ss || true
  diff -u --label /dev/null \
    --label b/src/plutuss/refine/interface-entailment.ss \
    /dev/null src/plutuss/refine/interface-entailment.ss || true
) | sha256sum
```

The same parenthesized stream piped to `wc -lc` produced `1717 68215`.
The canonical stream was:

```sh
git diff --binary --full-index \
  f279bce55e7d776e29b17d5bb7dc2df14f5b05c8 \
  27127ca13de7956a8ede24bf537a3913c11c17ec |
  sha256sum
```

The first tree is `c8d57678...` plus the accepted nine-path workflow seed with
the workflow-only runner. The second is the accepted Proposal-03 tree. The
same stream piped to `wc -c` produced `69790`.

### Final shared path hashes

```text
README.md
  9531ad2bc11fa5b3d7f4c3f640ea1ba0602bc739df3079b666a75b1126416aae
Test/Refine/run.sh
  c76718539946de9a680e63d5182e33ed4503ab02b2dbd3d2e6a7c70efd79a82e
Test/Refine/interface-entailment-z3.ss
  793264427957904ec53c319185b702412f19e2733ca8df8949c7975abd0e0382
docs/REFINEMENT_TYPES.md
  c6d12639199d017620bd58dbcefe7419e07e83b5e99131b9a4c21df8f12f5f9e
src/plutuss.ss
  e3cb00b4521ea90096c25a743bd81aedf46df16d703c7982c61b534fbc0e0311
src/plutuss/refine.ss
  9a0d1516cad844d7635e2de0aaa9468ad73b9588226d0350eeec6f0e0e7f39c1
src/plutuss/refine/diagnostics.ss
  0b2e7e81e425d5f3a0ef4b12dbe106bf030258d642542771f2fc24391ff0153d
src/plutuss/refine/interface-entailment.ss
  4e8dc5a20b55225ef47015cc8047e35191dfd56d6fb285b3b745ce063957c6ef
```

The shared runner adds only the interface test. Removing that line produces
the accepted D-013 runner SHA-256
`ead4f3649bcf4ff4edb0314f98361b109c29ac6b445efeceb69afe398dd0a29c`.
Protected predecessor controls remained:

```text
src/plutuss/flat.ss
  1c9a8b9bedadc0b3c72a517a4c63a8cf39635a2eefd2692c930a32184ffae7ae
src/plutuss/builtins.ss
  4ac1b6b186d6945b85c4dafc9e01088ad9decdf8e0d56a1ceba992eac16e6214
Test/SMT/ported/builtin-policy.ss
  d1f1d3ea081e722d6e49f92e910a47bf7bc4708d11a1beb6141f530703ffa837
Test/Refine/artifact-parity.ss
  dc3fea09ee660167d46a477e03ddb514c4df6d813f3867a16e37c6b1dfc15dd2
```

`Jul30Prompt.md` remains untouched inherited user work. Refinement
core/syntax/lower/backend/workflow semantics were unchanged; the shared
workflow module remains
`0ad8e1f44a2f0d77e417514e76d83e0ac2a04885553fa9a1ad2eec8fafbdefbb`.

### Accepted semantics and stop-lines

- The descriptor binds exact distinct workflow cases and complete injective
  variable wiring with equal concrete kinds and mandatory source-result flow.
- The bridge checks non-vacuity and the declared source-interface implication
  through the existing verifier. Source, target, and bridge must all be
  `verified` before the aggregate claim is established.
- The first design was stopped because textual free-name substitution could
  capture a source variable beneath a nested target lambda. Accepted synthesis
  wraps each original target argument with `uplc-lambda*` and applies wired
  source variables outside those binders with `uplc-apply*`.
- The first product candidate was stopped because every non-fuel bridge SAT
  was labeled a target interface gap. Accepted evidence records exact
  obligation origins: target-consequent SAT is `interface-gap-model`; copied
  source-assumption totality/kind SAT is
  `interface-assumption-invalid-model` and makes no entailment conclusion.
  Unknown origins remain unclassified and fail closed.
- Evidence retains complete source, target, and bridge subtrees, non-vacuity,
  exact wiring/kinds, component statuses, model roles, limitations, and no
  executable query. Existing definition/workflow evidence bytes and legacy
  human reports are unchanged.
- Version 1 intentionally requires distinct endpoints. Self-loop or same-case
  invariant preservation is an unsupported product boundary, not a soundness
  requirement.

### Shared validation

```text
CHEZSCHEMELIBDIRS="$PWD/src" \
  chez --script Test/Refine/interface-entailment-z3.ss
  PASS: four sparse checks

Test/Refine/run.sh
  PASS: aggregate facade; frontend 42/42; artifact parity 8/8;
        workflow 17/17; interface 4/4; exact; all kinds 14/14;
        semantics 17/17; cache; solver retry

Test/SMT/run.sh
  PASS: every row; builtin policy 679/679; checked boundary 66/66;
        structural prelude 209/209; ground 545/545; symbolic 521/521

CHEZSCHEMELIBDIRS="$PWD/src" chez --script example-refinement.ss
  PASS: expected coverage-gated inconclusive results and broken violation

CHEZSCHEMELIBDIRS="$PWD/src" \
  chez --script example-refinement-workflow.ss
  PASS: workflow inconclusive; concrete decisions authorized, denied

git diff --check
  PASS
```

Focused evidence inspection confirmed:

```text
old/result target gap
  interface-gap-model
  declared-source-interface-does-not-entail-target-precondition

partial copied source assumption with always-true target
  interface-assumption-invalid-model
  source-interface-assumption-is-ill-defined-no-entailment-conclusion
  origin source-interface-assumption
  contains interface-gap-model: false
```

The workflow evidence field remains a regular `(key value)` pair, and the
bridge definition subtree contains name, fingerprint, backend status,
evidence kind, claim, replay status, limitations, and every obligation.

### Independent review and remaining limits

Independent product/API/evidence review: **PASS** after the antecedent versus
consequent classifier, regular evidence schema, complete bridge subtree, and
conditional proof wording were corrected.

Adversarial review: **PASS** after rejecting textual substitution, exercising
nested-binder collision, old/result swapping, vacuity and wiring attacks, and
independently auditing the final origin-aware classifier.

This checkpoint closes no risk or proof/release gate. Production symbolic
coverage remains unavailable, so otherwise discharged bridges remain
`inconclusive`. The feature proves no Cardano execution, UTxO continuity,
value/token conservation, `ScriptContext` fact, artifact/session identity,
model replay, liveness, whole protocol, stable platform, or release claim.

## 2026-07-30 — Decoded refinement example checkpoint

Base: accepted D-014 shared interface-entailment state. Proposal 04 design
SHA-256:

```text
0e86251785005f1d550f4967a97323f5d1c73f8f96db0204bdc6b5bb35ea3174
```

The implementation was prepared and reviewed in
`/home/sho/io/plutuss-refinement-examples`, reconstructed against the accepted
interface seed, and integrated into the shared tree.

### Exact feature scope and identity

The feature-only patch is exactly 1,006 lines / 34,480 bytes with SHA-256:

```text
2f9aac050bf25d3f6c936756697cdcc34790468bd73f64c9b4d57d20712a909a
```

It contains exactly four paths:

```text
M README.md
M docs/REFINEMENT_TYPES.md
A example-refinement-batched-order.ss
M example-refinement-workflow.ss
```

`git apply --check /tmp/plutuss-proposal04-feature.patch` passed against the
accepted interface worktree. Final shared target hashes are:

```text
README.md
  d76f7532336a451fd1fcc73d8fffca1ea3c1c72cc36108f39953946f25e89d63
docs/REFINEMENT_TYPES.md
  5500b2ca4aa28bfa3f8335624b670604331cdb939629a37ea94b203f3d3ae13e
example-refinement-workflow.ss
  b42b354df6898d45d729eec48769ed1e7c2f6aae0cffd7f00d39e8c04bcfe946
example-refinement-batched-order.ss
  3e0d45560b0dcb5651f77050f954d62373b35bb4a14959812425f93ce29bcb77
```

Protected controls remained:

```text
example-refinement.ss
  45a927d760d710d4c8259c6c0a213fb0ec8e744095593f159c30d7609608cda2
Test/Refine/run.sh
  c76718539946de9a680e63d5182e33ed4503ab02b2dbd3d2e6a7c70efd79a82e
Test/SMT/run.sh
  3993abad4012aa23afd122632d3fa92385492c5de05a57c1a5b33a9cf410015b
```

No refinement, workflow, interface, diagnostics, compiler, solver, CEK, Flat,
facade, test, or runner implementation changed. The dossier closeout is a
separate documentation-only record and is not part of the feature patch.

### Accepted progression and observed behavior

- The unchanged generic example covers local `requires`/`ensures`, a genuine
  broken postcondition, exact refined calls, and concrete CEK application.
- The treasury example covers a total decoded balance preparation,
  phase-exact named inventories, two independently verified workflow cases,
  inclusive authorization/time boundaries, exact balance/auth/time rejection,
  and concrete CEK success/error paths.
- The batched-order example covers decoded order/redeemer index association,
  pool/batcher credential roles, minimum-return and expiry rejection, composed
  inventories, an inhabited honest interface, and a complete injective
  result-using same-kind credential swap.
- Honest interface non-vacuity is `sat`; sound cases and the honest bridge are
  coverage-gated `inconclusive`. The swapped bridge is backend
  `counterexample` with a SAT obligation whose origin is
  `target-interface-consequent`, evidence role `interface-gap-model`, and
  replay status `not-run`.

A direct post-integration obligation audit loaded both Cardano-shaped scripts
and inspected every non-OK child/bridge obligation. The two treasury cases,
two batched-order cases, and honest bridge each had exactly one:
`(soundness-gate proof-unavailable)`. No frontier, solver, dependency, kind, or
semantic failure was hidden by the common `inconclusive` status.

Running all three shared examples together passed in 5.11 seconds:

```text
chez --script example-refinement.ss
  PASS: identity and exact-call inconclusive at the coverage gate;
        broken identity counterexample retained

chez --script example-refinement-workflow.ss
  treasury workflow: inconclusive (two independent cases)
  treasury concrete checks:
    prepare=750, boundary=Unit, balance/approval/time=error

chez --script example-refinement-batched-order.ss
  batched order:
    workflow=inconclusive honest=inconclusive swapped=counterexample
  concrete checks:
    exact boundaries=Unit, minimum/expiry=error
  credential swap evidence:
    interface-gap-model, replay=not-run
```

### Full shared regression gates

Independent shared-tree reruns produced:

```text
Test/Refine/run.sh
  PASS in 13.52 s:
    aggregate facade
    frontend 42/42
    artifact parity 8/8
    workflow 17/17
    interface entailment 4/4
    exact 13 good / 13 bad obligations
    all kinds 14/14
    semantics 17/17
    cache
    solver retry

Test/SMT/run.sh
  PASS in 19.06 s:
    syntax smoke and aggregate facade
    constant provenance 47/47
    provenance matrix 60/60
    structural prelude 209/209
    builtin policy 679/679
    checked boundary 66/66
    prelude DAG 44/44
    recursive constant identity 13/13
    query assertions 50/50
    solver strictness 15/15
    solver API order 3/3
    general observations 45/45
    ground builtins 545/545
    symbolic builtins 521/521
```

No test was added. Bounded product-path and final dossier `git diff --check`
both passed.

### Independent reviews and wording stop-line

The frozen design received adversarial pre-code PASS at the exact Proposal-04
hash. Treasury product/docs and adversarial reviews independently passed the
exact `b42b354d...` source.

The first batched-order candidate, SHA-256
`e96bf29ebc712027880aff8c0ca409dcd40986fb4a939c2bba0beb424dc5308c`,
was stopped because its comment unconditionally said `interface proof` while
the honest result is coverage-gated `inconclusive`. The accepted
`3e0d4556...` source says `interface check ... covers only logical
entailment`. Product review rechecked the exact revised hash and confirmed that
the README/docs additions contain no equivalent unconditional proof wording.

Final product/docs/suite-coherence review: **PASS**. It accepted the progression
from local contract, to independent workflow and exact errors, to explicit
interface checking and origin-aware semantic gap without counting repeated
workflow setup as new test coverage.

Final adversarial/reconstruction review: **PASS**. It reproduced the four-path
patch and target hashes, ran all examples and both full suites, confirmed the
target-consequent evidence origin and strict CEK-error guard scope, and found
no product, ledger, runtime, or proof overclaim. Shared-tree integration parity
then reproduced every accepted target hash and all three example results.

### Remaining limits and deferred examples

This checkpoint closes no risk or proof/release gate. The Cardano-shaped files
assume already decoded/authenticated integer and bytestring fields. They
provide no Datum, Redeemer, `ScriptContext`, `Value`, codec, transaction,
continuing-output, signer, state-token, artifact/session, budget, or
decode/recheck/replay boundary. Workflow aggregation proves no result handoff,
and only aggregate `verified` would establish an honest interface implication.
R-008 and all production-coverage, artifact, replay, stable, production, and
release gates remain open.

No next protocol-example wave is started. CDP liquidation awaits oracle and
asset/state semantics; Merkle examples await typed Data/CBOR and structural
recursion; insurance awaits oracle/time/token/Value context; and standalone
AMM pricing awaits typed assets, fees, rounding, and pool-state Value. All
depend on the W3 typed Cardano domain layer rather than another decoded-scalar
example.

## 2026-07-31 — External Batched-AMM evidence intake

Claim under test: whether two independently accepted checkpoints in
`/home/sho/io/plutuss-protocols` can be recorded as bounded design evidence
without importing their implementation or granting Plutuss W3/W4, product,
semantic, proof, or release credit.

### Exact external identities

The shared native evidence record is:

| Record | SHA-256 |
|---|---|
| `protocols/batched-amm/0.1.0-native-v1.ADVERSARIAL_WORKLOG.md` | `5f5ba41248ec3cd4549c5535208f0a1488262a086639c8f0585a6ac7bee14e99` |

The accepted batch-tail boundary is:

| Batch-tail record | SHA-256 |
|---|---|
| `0.1.0-native-v1-batch-tail-v1.ADVERSARIAL_REVIEW.md` | `4dd795d276fd5bc261cf5fb6d7cdcfc994b665c28e4e7fd28d1341fc2dc59c68` |
| `BATCH_TAIL_ADVERSARIAL_PREAUDIT.md` | `dd41b3ad310e1bb823773de72dfea99d4391ae35a170f567b2d7d30077d618ca` |
| `SOURCE_MANIFEST.sha256` | `ccb088e019c67a7f26b0fb4dbdf54030e373eb5c606eca4a6996736505803ecb` |
| `SOURCE_LOCK.sha256` | `a4cf908b6e4557c44d06b69da9a2f862e70ab1f83ac8c7c5cecd753afc5d1ee5` |
| `Evidence/manifest-v1.tsv` | `697f8faf30274c887d439cca44badf2b95cb194ba7a40534c779ff679dd9755a` |
| classifier | `145dbd09df76f9b6a03c5d8b0881a4be4764832c8baa23d45cf3cfbaaa6a3374` |
| exporter | `6f93147993cb7b637ce7ac5ec89f5eaad12f5e5e5f166526e88c52b0bfee9e2b` |
| focused test | `e8e54cc4108f1e59ab7080d23f8a8a5d9d9e0435fe26445ce4ce5c7a38aab2ce` |

The accepted snapshot-CSE boundary is:

| Snapshot-CSE record | SHA-256 |
|---|---|
| `0.1.0-native-v1-snapshot-cse-v1.ADVERSARIAL_REVIEW.md` | `76d9c149b0c0eb5647279abb06209e7f3c64b70a870454d6856b2e97fdf881ac` |
| `SNAPSHOT_SUCCESSOR_ADVERSARIAL_PREAUDIT.md` | `0a02ef48dd182852ee1590f0f2b1fedc3a7635bce68d8e7986557510cb2c1c57` |
| 107-row release closure | `916b283deda2c57ae955ae2d492ee22da165202a793ac3b45cd53c9bde7cccd3` |
| acyclic closure pin | `b3274e4c7d3df8e1703749e65c247a398d31e470b5165d8521bd163b5ffddc8e` |
| 109-file content aggregate | `18ae1dc1bb950164bb07955f15a2ad4f721aa9114a20f98b323bacb582fb043f` |
| mode/type/path topology aggregate | `ab4e6e44a48f100574743ea0271f1ff73963ddd0d4e863a2d69db8752470f615` |
| compiler | `b7286c313a1ebc321fc44e34a9e212db6441d1e429dd3c4e5c68dea7e3776b54` |
| fixtures | `46fd049383f52aebdd49d29dca1ac4e64b18fd6f1f7789d548d17aa1d29ea805` |
| exporter | `e4a24d4d0df1cd16a7c8c10dcd5dd2dafed0d13cf4f3a895e2a041eaa08d66e7` |
| public runner | `7bb696ceb9d4e4705fee91c37c3e8fb6ffdf2f1010e87e1778072051eb3c1820` |
| verifier | `14edb52410a2a2e2d02a69357d9ecabeb36afa59246b558b7c57a01486d07502` |
| `manifest.sexp` | `099c4c7cd3fd0a12f50c0101417a4273af6fc13d8e037a7b47f3aca59046f12c` |
| `manifest.tsv` | `946380a2e6f383aad89998289cc1f873d5e92d4347c4d873f67c39ce563a0fcd` |
| lifecycle/build-order evidence | `2c41252235e4852dd79ff6e0ec2b6daa59b1c0141a7a476b041f829c4342cb99` |

### Public commands and observed results

The accepted batch-tail public release command was:

```sh
cd /home/sho/io/plutuss-protocols/protocols/batched-amm/0.1.0-native-v1-batch-tail-v1-WIP
BASH_ENV=/dev/fd/9 ENV=/dev/fd/9 ./run.sh \
  9<<<'printf "%s\n" BASH_ENV_INJECTED >&2; exit 91'
```

It exited zero without executing the hostile preload. Results were 4/4
authority-bound actions 5, 7, 22, and 25; eight spending inputs, eight
references, thirteen outputs, and zero residual; 18/18 focused hostile tests;
host execution credit false; structural inherited execution credit false; and
two byte-identical full copies. Each full copy replayed all 88 native-v3 rows
(50 accept and 38 reject), 31 lifecycle triples, and 22 negative contexts.

The snapshot successor public build and verification commands were executed
from the accepted native predecessor root:

```sh
cd /home/sho/io/plutuss-protocols/protocols/batched-amm/0.1.0-native-v1
../0.1.0-native-v1-snapshot-cse-v1-WIP/tools/run-export-native-v2.sh
../0.1.0-native-v1-snapshot-cse-v1-WIP/tools/verify-native-action22-cse-projection-v1.sh
```

Both exited zero. The runner rebuilt 15 base and 15 applied artifacts and
reported 58 relation rows. The CSE/projection lane passed 61/61 assertions,
nine scalar vectors, and 20 non-no-op mutations: twelve rejected and eight
changed the exact commitment/preimage. Five hostile role/credential joins
rejected. The exact action-22 participants were Snapshot Minting, CP Spending,
and Order Spending; action 23 used Snapshot Minting and Snapshot Spending. All
five accepted over one shared TxInfo/redeemer body per action. The action-22
created snapshot and action-23 consumed output were byte-identical as Data,
address, Value, datum, token, reference-script option, and canonical CBOR; both
burn roles rejected a distinct donor. Post-build evidence passed 21/21 checks.

An independent audit recomputed every path, size, Flat/wrapper/AST digest,
wrapper formula, Cardano V3 script hash, stage/role identity, and manifest
field. All 30 Flat files decoded as UPLC 1.1.0 and reproduced their node counts.
Two independently created roots, each containing exactly 13 retained source,
marker, and closure-pin files before the build, independently produced the
same 109-file content aggregate, topology aggregate, and release closure. An
artifact/manifest/self-described-closure laundering attempt still rejected at
exit 79 against the acyclic pin. Hostile `PATH`, `BASH_ENV`, `ENV`, `SHELLOPTS`,
and `BASHOPTS` did not execute; predecessor-target and wrong-cwd launches
rejected at exits 71 and 64. The exact 357-file accepted predecessor remained
unchanged.

### Bounded disposition and platform effect

Independent external review: **PASS, bounded** for exactly the two claims
above. D-016 accepts their records as design evidence only.

The batch-tail classifier is host-side, always has execution credit false, and
proves no native N>1 behavior. The snapshot candidate is accepted only as
`native-action22-cse-projection-v1`, with `semantic_match=false`: native datum
field 13 is an integer, not the typed semantic-v5 hash32. The acceptance grants
no credit for the five frozen semantic-v5 differential outcomes, an independent
complete-preimage/CSE-helper mutation oracle, verifier-only runtime authority,
the structural inherited lane (`runtime-credit #f`), the full inherited runtime
suite, or arbitrary Value shapes.

No Plutuss product file or test changed for this evidence. It provides no
accepted Plutuss schema/codec, validator entrypoint, checked artifact/session
binding, model decode/recheck/replay, proof, phase-1 transaction, deployed
credential parity, global sequencing, budget/cost-model result, economic
safety, audit, or production readiness. W3, W4, R-002, R-004, R-008, and all
stable/production/release gates remain open.

## Controlled Flat-mapping checkpoint

The original Stage-0 checkpoint is incomplete: this environment has no
synchronized mainnet node, node socket, `cardano-node`, or `cardano-cli`.
The epoch-646 Koios 350-entry vector with canonical no-final-LF SHA-256
`6b74a19b00bcca178a4c723c0ce871d41fc5c5a417d738798faea60930961b4e`
is corroboration only. R-020 remains open.

Deployment provenance is intentionally three-part:

```text
node release-page Plutus commit  f92b7d7d82622a26caf456a6be33859f697e2cfc
Plutus 1.63 release-tag commit   ac40fae4dea9dcad51b38a9c5c48148655cb13a2
shared semantic source tree      06ecf914b4a9ac66b3c8c932f7c65eaf60a01311
```

The commit objects are distinct, but share a parent/tree and have an empty
content diff. The explicit official `Flat DefaultFun` mapping in blob
`af7d7b465cd6754237eaa7674b0a30c830b57bfe` is builtin-tag authority.

Mechanical comparison produced:

```text
official 101-row order data SHA-256       54ae4c341773b700fdf929befdebcf7b7aff8e754704173dd9437dcc180b92fe
policy schema v3 SHA-256                  a0c93bee826ebff341ee7023564f98653ae15544420fc07098a374e413a6066a
split differential SHA-256                bd0b61d35899e10bee5063d9428ca74e0a8bbad9b5bd342d78daacd641d9b333
sparse byte-fixture SHA-256                d40d8ed44d7f959d43a8cba5722fbd1f18fc155783b2a0d2797b10c3b5bb6fa2
Scheme encode/decode mismatches            92-100 (9)
Moist encoder mismatches                   58-60, 65-67, 96-100 (11)
Moist decoder mismatches                   96-100 (5)
```

The exact ac40-to-77f corpus delta is now inspectable rather than digest-only:
322 raw Git-order name-status rows, per-path category/quarantine disposition,
and 322 numstat rows. Raw name-status SHA-256 is
`772b02ece49826fbfe61d83dc86297b69dd294626fe605379b48fc6bdcf1e030`;
whole-line sorted SHA-256 is separately
`ac1e9f160e1b0e6857025d3414bd4f0a918de9144069448a0a9f301013d6461c`.
Raw numstat SHA-256 is
`af8cc141299e4c2786a4cabe06908441ff32ca016469d736f154d1c1fd70c1d1`;
it sums to 2,468 insertions and 1,440 deletions. All candidate
rows are quarantined or infrastructure-only. The independently frozen
432-file W0.2 fixture set has no changed path, and the deployed Value `empty`
fixture remains a separate ac40 control.

D-012 and `stage0/checkpoint-manifest.json` authorize only the paired
`official-flat-builtin-mapping-repair`. The record is
`provisional-implementation-only`, has `originalStage0Complete = false`,
`authoritativeCostEvidencePresent = false`, and `releaseEligible = false`.
The allowed code and test paths are exact. Required post-repair evidence is:

- equality with all 101 frozen official rows in Scheme encode/decode, Moist
  encode, and Moist decode;
- the seven official byte vectors decode to the expected name and re-encode
  byte-identically;
- unchanged 65/36 and 5/9 policy sets;
- `lake build`, the focused Lean oracle, the focused Scheme oracle,
  `Test/SMT/run.sh`, and `Test/Refine/run.sh`; and
- one atomic paired attestation; neither repository half is independently
  accepted.

`(plutuss compile)` is public legacy and used by examples/tools. Static import
routing confirms `(plutuss refine)` reaches checked compiler functions through
`refine/backend.ss` and does not import or re-export the legacy library.
Accordingly the legacy surface is non-refinement-certified and outside the
compatibility claim; it is not internal or unreachable.

Checkpoint status: **pending focused independent re-gate**. No product mapping
repair is authorized until that review accepts the manifest. No cost, budget,
restricting-mode, typed-semantic/proof, coverage, compatibility, stable,
production, merge/publication, or release claim follows from this record.

## Controlled Flat-mapping repair — paired post-repair gate

Status: executable gates passed; paired worktree state awaits independent
post-repair review. The authorizing checkpoint SHA-256 was
`ca668d5a2ffb0dd45dc2a9ab6432d97a84f6c6b5f7f9ff2f30d5ce7b7eb617b0`.
Its only subsequent scope correction makes the focused Moist module build
explicit before direct Lean execution and states truthfully that default
`lake build` does not compile an otherwise-unimported test module.

The first direct focused Lean run failed because stale `Encode`/`Decode`
artifacts preceded compilation of the new module. No source or test change was
made in response. Independent diagnosis found the current source mappings and
frozen oracle equal; rebuilding the explicit module refreshed the artifacts,
after which the exact focused command passed.

| Repository | Command | Exit | Observed result | Duration | Log SHA-256 |
|---|---|---:|---|---:|---|
| Moist | `lake build Test.Plutus.FlatBuiltinOrder` | 0 | 425 jobs; focused module compiled | 0.53 s | `784c36d51001ff3b623bbbd8f1a93923fc7c3b1c3cf71c0fb9c326cf9d29f15b` |
| Moist | `lake env lean Test/Plutus/FlatBuiltinOrder.lean` | 0 | all compile-time 101-row and seven-byte assertions passed | 0.54 s | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Moist | `lake build` | 0 | full existing default build, 423 jobs | 0.42 s | `1561f5b06d7a25de21ac4be6744023ed8f71e8cd4b4fc7e3b8c290b33edc70aa` |
| Plutuss | `CHEZSCHEMELIBDIRS="$PWD/src" /home/sho/.local/bin/chez --script Test/SMT/ported/builtin-policy.ss` | 0 | 679 checks, zero failures | 0.38 s | `bf5fa6ffb30e51200b9e399504caa20f44b9cf227ddfaadcdef08cbd6800a3f1` |
| Plutuss | `Test/SMT/run.sh` | 0 | every existing row passed | 16.46 s | `eccce00a9ba88ca8d1760913c6f6562a63da60eff6b7a4203d1686e0a515628e` |
| Plutuss | `Test/Refine/run.sh` | 0 | every existing row passed | 7.04 s | `2979f420c81c4c5515dff4ccbc32da711df6c70c9a3417157930ce62d1412ed9` |

The independent official-order tests report zero Scheme descriptor/codec,
Moist encoder, and Moist decoder mismatches across all 101 tags. All seven
frozen official programs decode to the expected builtin and re-encode
byte-identically. The checked policy remains 65 supported / 36 unsupported,
with Batch 6 remaining 5 / 9.

Post-repair evidence is additive; the accepted pre-repair evidence remains
immutable:

- `stage0/builtin-policy-post-repair.json`:
  `cc5339acd33e741300a8d76046ea6b30435073efbf164ffd6f31fb644d8cce51`;
- `stage0/builtin-flat-order-differential-post-repair.tsv`:
  `a3013a8f17fe7392ee3e7d1c55a2311c3f1ba04f7264d20b697afc5b2c9214f1`.

The Plutuss allowlisted product patch is 7,471 bytes / 155 lines with
SHA-256 `332e8bd27dfd722a7391185bbe960377b821c962cabd11c481936b71c900fc0c`.
The repository-relative Moist allowlisted patch is 6,642 bytes / 228 lines
with SHA-256
`b239c9512d08540328c7c770ab8749035d4818756a037defc4763e608d884bfe`.
Both pass `git diff --check`. The paired attestation binds individual
post-repair file hashes, unchanged repository heads/trees, worktree status,
commands, results, and these patch digests.

This narrow gate does not complete original Stage 0 or W0.2. R-020 and R-023
remain open, authoritative cost evidence remains absent, and no cost, budget,
restricting-mode, semantic/proof, coverage, compatibility, stable,
production, merge/publication, or release claim follows.

## Validation still required

- An authoritative compact text/DSL/Flat/CEK/SMT matrix for typed
  empty/tail/nested lists/pairs, `mkCons`/`writeBits` mismatch,
  `listData`/`mapData`/`unConstrData`, malformed metadata, full arrays,
  constant casing, checker policy, and phase-1 boundaries after the oracle
  fix.
- Full Moist theorem/axiom audit after semantic repair.
- Exact Scheme-versus-Moist compiler differential after the port.
- Refined builtin checked symbolic parity with the accepted typed-constant
  oracle and already reviewed concrete artifact.
- Fake solver, solver-config cache invalidation, bounded output, and
  single-session model tests.
- Typed model decode, assumption recheck, and exact CEK replay.
- One complete Cardano treasury vertical slice, followed by AMM/CDP fixtures.
- Clean-checkout CI/setup verification.

## Adversarial pre-code gate for implementation proposal 01

Verdict: **accept with required changes**. Product implementation has not
started.

The revised proposal now requires:

- descriptor resolution and validation before the builtin node tag is written;
- concrete `uplc-eval` of `refined-apply` and decoded `machine-run`, both
  producing 42 for the focused `plus-one 41` case;
- one compact regression covering snapshot-symbol encoding,
  descriptor/symbol/immutable-string/mutable-string byte equality, decoded
  concrete application, byte-identical re-encode, and atomic unknown/invalid
  failures;
- a direct caller-owned mutable-string encoder/no-alias attack; and
- stable `flat-encode-program` `who` plus condition/phase assertions.

The patch must be rejected if it adds AST-wide prevalidation, a shared
resolver, numeric or other aliases, a builtin matrix, snapshot weakening, or
product edits outside `src/plutuss/flat.ss` and the single focused test/harness
entry.

## Ledger update template

```text
### YYYY-MM-DD — Wave / revision

Claim under test:
Commands:
Observed result:
Independent reviewer:
Adversarial result:
Risks closed or opened:
Artifacts/digests:
```
