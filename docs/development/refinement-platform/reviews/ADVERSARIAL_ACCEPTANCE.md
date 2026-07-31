# Adversarial baseline and acceptance rubric

Status: baseline review
Scope: Plutuss refinement workflow and the ported Moist symbolic compiler
Plutuss snapshot: `c8d5767` (`uplc-smt-compiler`)
Moist snapshot: `7030ca3` (`sho/smtcompattempt3`)
Local toolchain observed: Chez Scheme 10.0.0, Z3 4.13.3
Role: release-claim, architecture, soundness, security, and developer-experience gate

## Executive verdict

The long-term goal is feasible only as a sequence of narrow, evidence-backed
milestones. The current repository is a useful symbolic counterexample-search
prototype with unusually careful fail-closed boundaries. It is not yet a
stable refinement-type platform for production Cardano contracts.

Three facts prevent that claim today:

1. The verifier deliberately cannot produce `verified` or `vacuous`.
   `universal-symbolic-coverage-certified?` is false because Moist does not yet
   prove `CompleteOutcomes` for production `evalSym`.
2. The source term that is checked is not yet tied reliably to the artifact
   that would be deployed. A refined term containing a builtin cannot currently
   be Flat-encoded, and the symbolic Flat adapter has at least one observable
   disagreement with the concrete Plutuss CEK.
3. The workflow has no production release chain: no CI workflow, pinned solver
   manifest, Plutuss-to-Moist version coupling, real-contract fixture, machine-
   readable proof report, package/release metadata, or replayed counterexample.

The next implementation should close one coherent vertical slice. It should
not attempt to port a complete DEX, invent a new high-level language, add
unproved summaries, or broaden builtin coverage before the semantic boundary
is trustworthy.

## Release claims and truth-preserving terminology

The UI, API, documentation, and CI must use terms with the meanings below.
Diagnostic detail does not repair an overstated top-level status.

| Outcome | Required meaning |
| --- | --- |
| `invalid` | The source, schema, contract, or generated query is malformed. A structured reason and source path/span are present. |
| `unsupported` | The input is valid UPLC/Cardano data but outside the certified compiler fragment. It is not reported as runtime error or fuel exhaustion. |
| `solver-failed` | Process, protocol, resource, or model acquisition failed. |
| `solver-unknown` | The solver explicitly returned `unknown`, with reason/config retained when available. |
| `frontier` | Symbolic evaluation emitted a conservative unresolved path. This says nothing by itself about CEK divergence or timeout. |
| `proof-gap` | Executable checks discharged, but a required metatheorem or port attestation is unavailable. |
| `violation-model` | SMT returned SAT for a definite violation query. This is a model-level candidate, not yet an executable Cardano counterexample. |
| `counterexample` | Inputs were decoded from the model and replayed through the concrete CEK for the exact checked/deployed artifact, reproducing the violation. |
| `no-modeled-violation` | A counterexample query was UNSAT but at least one universal proof gate is absent. This is not `verified`. |
| `vacuous` | The admitted concrete input domain is proved empty through the complete trusted boundary. |
| `verified` | The input domain is nonempty and every required universal, frontier, representation, compiler-port, artifact-parity, and solver boundary gate is discharged. |

If explicit axioms are introduced later, a result must carry a versioned
assumption profile. Plain `verified` must never silently include cryptographic,
summary, termination, or ledger assumptions.

The current `counterexample` status is too strong because reports retain only
raw model text and do not decode or replay it. Until replay lands, expose it as
`violation-model` or clearly mark it “candidate, not replayed.”

## Release tiers

### Research preview

A preview may:

- support only a documented builtin subset;
- reject crypto, signatures, BLS, `serialiseData`, and Value builtins;
- support only exact calls and fuel-bounded recursion;
- reject relational `#:may-error` postconditions;
- report raw SAT candidates without replay;
- accept only Plutuss DSL-authored validators.

It must still fail closed, use the truth-preserving outcomes above, disclose
that universal verification is unavailable, and never imply ledger artifact
equivalence that has not been checked.

### Stable refinement core

A stable core requires all P0 gates below, replayable counterexamples, an exact
artifact manifest, deterministic/reproducible solver configuration, structured
diagnostics, CI, and the three minimal Cardano fixture families in this rubric.
It may remain intentionally incomplete for unsupported builtins.

### Production Cardano platform

A production-platform claim additionally requires typed ledger schemas and
validator entrypoints, parameter/application and script-version handling,
Flat/CBOR/script-hash output, execution-budget reporting, module composition,
and a supported path from source contract to the exact checked artifact.

## P0 release blockers

### P0.1 Production symbolic-outcome coverage

Evidence:

- `src/plutuss/refine/backend.ss` sets
  `universal-symbolic-coverage-certified?` to `#f`.
- `docs/REFINEMENT_TYPES.md` states that no otherwise-good contract can become
  `verified` or `vacuous`.
- `Moist/SMT/Soundness/Coverage.lean` proves reusable coverage and totality
  combinators but has no theorem establishing `CompleteOutcomes m
  (evalSym fuel rho term)` for every accepted production input.

Acceptance:

- A kernel-checked theorem covers the exact production `evalSym`, every term
  form, every certified builtin path, compaction, and conservative frontier.
- The theorem's axiom audit contains no project axiom, `sorryAx`, or admitted
  result.
- Plutuss does not enable the gate by editing a Boolean alone. A generated,
  reviewable attestation binds theorem names, Moist commit, supported fragment,
  and the matching Plutuss compiler revision.
- Negative tests prove that removing an outcome, making a path partial, or
  treating unresolved as false prevents `verified`.

### P0.2 Flat/deployment artifact must be the checked program

Concrete finding: `refined-function-term` snapshots builtin descriptors to
symbols, but `flat-encode-program` requires `bdesc` and calls `bdesc-index`.
The documented “accepted by the Flat pipeline” claim is false for an ordinary
refined function containing a builtin.

Acceptance:

- Every supported refined definition can be converted to one canonical UPLC
  program and Flat artifact without an out-of-band AST repair pass.
- Verification records the UPLC version, Plutus language/ledger version,
  source-normalization mode, Flat bytes digest, compiler revision, and contract
  fingerprint.
- Encode/decode roundtrip preserves concrete CEK behavior, symbolic
  observations, declared contract, and final script identity.
- The verifier rejects a mismatch rather than checking the text/DSL term and
  deploying a different Flat interpretation.

### P0.3 Resolve the text/Flat constant-provenance contradiction

The shipped SMT tests expect a Flat-decoded `(list data)` literal supplied to
`listData` to error. The concrete Plutuss CEK succeeds before and after Flat
roundtrip. The plutuz implementation also unwraps a generic typed list and
checks that its elements are Data. Moist's Flat decoder emits `ConstList`,
while its CEK `ListData` case accepts only `ConstDataList`.

An independent differential confirmed that this is a Moist model bug:

- the official `listData` conformance fixture succeeds in Moist only because
  the text parser specializes the typed list;
- the same typed-list meaning is rejected after Moist's Flat decode;
- the official `mapData` conformance fixture expects success, while Moist fails
  it even through the text parser; and
- plutuz succeeds on both official text fixtures.

It must not be “fixed” by choosing the convenient execution path or by adding
another source-origin flag. Text and Flat are serializations of the same typed
UPLC constant semantics, not distinct languages.

Oracle hierarchy:

1. The applicable Intersect Plutus ledger semantics, executable reference, and
   official conformance behavior.
2. A minimized differential across the official implementation, plutuz, and
   the Plutuss concrete CEK.
3. Moist's model and the Scheme symbolic port must be changed together to
   match the ledger oracle.
4. If the authorities disagree, release remains blocked and the discrepancy is
   documented as a semantic issue. A Lean proof relative to a disagreeing model
   is not evidence of Cardano correctness.

The minimal exhaustive matrix is deliberately small:

| Constant family | Operations to compare |
| --- | --- |
| empty and nonempty `(list data)` | `listData`, `constrData`, `chooseList`, `mkCons`, `headList`, `tailList`, `nullList` |
| `(pair data data)` | `fstPair`, `sndPair` |
| empty and nonempty `(list (pair data data))` | `mapData`, list operations |
| one nested list/pair case | encode/decode constructor identity and one observing consumer |

For each row compare text parse, DSL construction, Flat decode, encode/decode
roundtrip, concrete CEK, checked symbolic SAT/error polarity, and the chosen
ledger oracle. Do not expand this into hundreds of near-duplicate cases.

### P0.4 Bind the Scheme port to the proved Moist semantics

Moist is described as the semantic oracle, but Plutuss contains a manual port
with no repository dependency, generated compatibility artifact, or release
lock. The Scheme backend currently represents theorem availability with local
Booleans.

Acceptance:

- A versioned compatibility manifest binds Plutuss commit, Moist commit, exact
  prelude digest, builtin policy, result-kind policy, declaration policy, and
  proof-gate audit.
- CI differentially executes a compact constructor/control/partiality corpus
  through both implementations.
- A change to either supported builtin policy, path semantics, prelude,
  result-kind complement, declaration assumptions, or compaction invalidates
  the manifest.
- No hand-edited “certified” flag is sufficient evidence.

### P0.5 Solver authority and reproducibility

Current hazards:

- `z3-command` is a mutable complete shell command. `printf unsat` can
  impersonate a solver.
- No solver version, executable digest, arguments, seed, tactic, host limits,
  or environment is attached to a result.
- The production tactic contains `par-or`, so timeout/unknown behavior is
  scheduling-dependent.
- SAT starts a second independent solver run to obtain a model.
- Verifier caches are keyed by descriptor identity but not solver/compiler
  configuration.
- The default limit is 300 seconds per query, with no explicit memory or output
  cap; a small contract generates many independent queries.

Acceptance:

- Trusted verification uses a structured solver configuration, not a shell
  string. Executable path and arguments are separated and recorded.
- Solver name/version, executable identity, seed, tactic, timeout, memory
  limit, compiler/prelude digest, and host policy are in the result manifest.
- Changing any proof-relevant configuration invalidates cached results.
- A custom command or unrecognized solver can be used for experimentation only;
  its results are visibly untrusted and cannot become `verified`.
- SAT model acquisition is tied to the same solver session/status, or the two
  runs and their consistency are fully recorded and checked.
- Model/output size is bounded and protocol errors are structured.
- CI has a deterministic single-core profile; optional parallel solving is a
  separately reported performance mode.

### P0.6 Concrete witness replay

SAT-to-CEK simulation is meaningful, but the Scheme integration currently
retains only a balanced model S-expression.

Acceptance:

- Decode every symbolic declaration kind, including recursive Data/Val values.
- Recheck declaration assumptions and refinement preconditions.
- Replay the exact target/consumer on the exact roundtripped artifact in the
  concrete CEK.
- Confirm the same violation category: body error, wrong kind, false/non-Boolean
  postcondition, or exact error-domain mismatch.
- Minimize or pretty-print ledger-shaped inputs without changing the replayed
  witness.
- If decoding or replay fails, report solver/proof-boundary failure, not
  `counterexample`.

### P0.7 CI and release chain

The root repository currently has no CI workflow, pinned environment, package
manifest, root license, changelog/version policy, or reproducible link to
Moist.

Acceptance:

- CI runs the current Refine and SMT suites, the small oracle matrix, three
  real-contract fixtures, concrete replay, Flat parity, official UPLC
  conformance subset/full scheduled job, and the Moist proof/axiom gates.
- Chez and Z3 versions are pinned or tested in an explicit compatibility
  matrix.
- Resource ceilings and timeouts fail with diagnostics rather than hanging.
- Releases include source revision, Moist revision, solver profile, supported
  builtin/language versions, known limitations, and generated artifact digests.
- A clean checkout has one documented command for setup, check, and artifact
  build.

## Real-contract fitness blockers

These are stable-platform blockers but acceptable, clearly labeled preview
limitations.

### Typed Cardano data and validator entrypoints

The current refinement kinds classify broad runtime representations such as
`data`, `list`, and `any`. They do not express a Datum, Redeemer, ScriptContext,
TxInfo, Value map, credential, validity interval, output, or script purpose.
The existing datatype macros are useful construction helpers, not checked
schema/codec definitions.

Required direction:

- One schema declaration generates Data encoder, total/partial decoder,
  well-formedness refinement, constructors, matchers, fixture codec, and
  diagnostic names from the same constructor-index definition.
- Validator declarations identify parameters and the datum/redeemer/context
  convention for the selected Plutus language version.
- Missing fields, extra fields, wrong constructors, ill-typed nested data, and
  duplicate map keys have explicit contract behavior.
- Schema encoding has golden parity with a Cardano/Aiken/Plutus data oracle.

### Unbounded recursion and ledger collections

Real validators traverse inputs, outputs, signatories, assets, orders, and
maps. Exact inlining plus finite symbolic fuel cannot universally verify an
unbounded recursive traversal. A larger magic fuel is not a termination proof.

Required direction:

- Preview: explicit collection-size refinements and a visible bounded theorem.
- Stable: a proved structural recursion/termination rule or certificate-backed
  induction that composes with symbolic execution.
- Frontier remains a first-class outcome; it cannot be relabeled runtime error
  or discharged because the current test fixtures are small.

### Modules and compositionality

`refined-call` performs exact ordinary UPLC application. This is semantically
honest but duplicates code/formulas and does not consume the callee contract.
There is no stable contract module, import/export identity, protocol-level
invariant, or summary certificate.

Required direction:

- Stable module identifiers and content-addressed exported specifications.
- Capture-safe linking and reproducible definition order.
- Dependency reports include predicate and callee evidence, not only the final
  definition's obligations.
- Any modular summary has an explicit proof-composition rule and artifact
  binding. Exact fallback must remain visible.

### Cardano builtin coverage

The checked compiler rejects crypto/signature/BLS, `serialiseData`, and Value
builtins. Fail-closed rejection is the correct present behavior.

Do not add uninterpreted crypto functions and then call universal properties
verified. Add a builtin only with:

- exact CEK success/error guards;
- a ledger-version policy;
- a reviewed SMT or explicit axiom semantics;
- corresponding Moist proofs and port attestation;
- concrete/symbolic differentials;
- a statement of which properties are and are not justified.

### Artifact cost and deployment workflow

Symbolic correctness alone is insufficient for Cardano. A validator also needs
script size, language version, script hash, parameters, CBOR/Flat output, and
execution-unit behavior.

A production-platform report must link verification to the deployable artifact
and report at least Flat size and concrete CEK budget on fixtures. Cost proofs
may be a later feature, but silent omission is not acceptable at deployment.

## Minimal representative Cardano fixture matrix

These are extracted validators, not full ports of SundaeSwap, Indigo, Minswap,
MuesliSwap, or Aegis.

| Fixture | Minimal behavior | Required hard paths |
| --- | --- | --- |
| Treasury authorization | Data-encoded threshold and authorized keys; redeemer action; context signatories; accept exactly when enough distinct authorized signers approve. | malformed Data, duplicate signer, unknown signer, threshold 0/too large, empty list, wrong redeemer, exact error partition |
| Batched AMM transition | One pool datum plus a bounded order list; integer reserve/fee update with explicit rounding; value conservation expressed over a small two-asset representation. | zero divisor, negative amount, duplicate asset, empty/oversized batch, rounding boundary, wrong output state |
| CDP liquidation | Collateral, debt, price, validity interval, and liquidation threshold; accept liquidation iff unsafe and oracle/time constraints hold. | zero/negative price, threshold equality, stale/future oracle, interval boundary, wrong successor datum |

An additional unsupported-operation fixture should contain one realistic crypto
or `serialiseData` use and must produce a precise `unsupported` diagnostic.

Each supported fixture must:

1. use typed Data schemas for datum/redeemer/context fragments;
2. include one valid and a few adversarial concrete fixtures;
3. search for a symbolic violation;
4. replay any SAT candidate;
5. encode, decode, and recheck the exact Flat artifact;
6. report solver/compiler/artifact manifests;
7. stay intentionally small enough to diagnose within a normal edit/check loop.

The matrix is accepted when it demonstrates the recurring architecture of real
Cardano contracts: typed Data decoding, transaction-context lists/maps,
partial arithmetic, exact rejection behavior, and state transition invariants.
It is not accepted merely because toy integer identity functions pass.

## Developer-experience acceptance

### Diagnostics

The current checked boundary often collapses failure to Scheme `#f`, and the
refinement backend reports `compiler-rejected`. Stable diagnostics require:

- phase and reason code;
- offending builtin/node/declaration/kind;
- source module, definition, clause, and span/path;
- target versus assertion fuel;
- solver status and resource reason;
- compact query/artifact digest, with optional full SMT export;
- decoded/replayed witness or explicit “model only” label;
- dependency evidence tree;
- machine-readable S-expression or JSON plus human rendering.

Unsupported builtin and malformed Data diagnostics must name the exact
operation/path. “Try more fuel” must only appear for a real unresolved frontier,
not for unsupported operations or a solver timeout.

### Configuration

One immutable verification configuration should cover:

- contract/validator and ledger versions;
- default and per-clause fuel;
- solver profile and resource limits;
- source provenance;
- replay engine;
- output/report directory;
- soundness/assumption profile.

The effective configuration and all defaults are printed and hashed. Global
parameters may remain convenience wrappers, but they must not silently alter a
cached or published result.

### Performance

The backend recompiles and solves many nearly identical obligations. A simple
identity contract currently emits 13 obligations; SAT obligations start Z3
twice. Stable DX requires:

- symbolic evaluation and SMT DAG sharing across related obligations;
- one non-vacuity result reused for the same assertion domain;
- compilation cache separated from solver-result cache;
- progress and per-phase timings;
- cancellation and bounded output;
- a documented cold/warm benchmark on the three fixtures.

Initial acceptance target on the pinned CI host: each minimal fixture completes
cold within 60 seconds and 2 GiB, and an unchanged warm rerun returns cached
results within 2 seconds. Any different threshold must be justified by measured
developer workflow, not chosen after observing a regression.

### Modules and names

Acceptance cases:

- two modules may use the same local binder and predicate names without capture;
- importing the same certified predicate twice deduplicates by stable identity;
- changing body, schema, effect/error domain, fuel, compiler, or solver profile
  invalidates the right cache entries;
- exact calls preserve call-by-value behavior and do not silently become
  summaries;
- recursive dependency and specification cycles have a path diagnostic.

## Security and adversarial cases

The following must be exercised before a stable result can be trusted:

- a fake solver command that prints `unsat`;
- solver executable/config change after a cache entry exists;
- status/model disagreement or second-run failure;
- malformed/oversized model output;
- declaration names that sanitize to a collision;
- mutable caller strings, bytevectors, lists, ASTs, and inspection copies;
- cyclic data and ASTs;
- raw SMT/command/tactic injection;
- wrong source provenance and mixed text/Flat constants;
- unsupported builtin hidden in a dead-looking branch;
- nested higher-order value returned under a first-order outer constructor;
- predicate false, error, non-Boolean, and unresolved results;
- contradictory preconditions and vacuity;
- exact error-domain true and false partitions;
- boundary fuel where one more recursive element reaches the frontier.

Most mutation and checked-query attacks already have focused tests. Preserve
them; do not duplicate them at every API layer.

## Proposals to reject without stronger evidence

Reject:

- flipping `universal-symbolic-coverage-certified?` after only unit tests;
- calling SMT UNSAT a proof while the coverage, representation, port, or
  artifact-parity gate is missing;
- calling raw SAT model text an executable counterexample;
- using unproved uninterpreted summaries for refined calls or recursion;
- treating a high fuel value as totality;
- modeling crypto as a generic uninterpreted function without an explicit,
  property-appropriate assumption profile;
- exposing raw SMT escape hatches through the refinement layer;
- hiding unsupported operations inside the unresolved/fuel category;
- adding automatic optimizations that change the exact deployed AST without a
  verified equivalence and artifact binding;
- building a new Aiken-sized source language before typed schemas, diagnostics,
  and artifact parity work;
- porting an entire production protocol as the first integration test;
- adding hundreds of shallow tests instead of the compact oracle and fixture
  matrices above;
- using fingerprints as proof identity;
- caching across compiler, solver, source-provenance, ledger-version, or
  assumption-profile changes;
- claiming “Cardano platform” while only DSL text terms, not deployable Flat
  artifacts, are checked.

## Test-economy policy

New tests should be sparse and adversarial:

1. one regression for refined builtin Flat serialization;
2. one table-driven list/pair oracle matrix;
3. one fake/untrusted solver and cache-configuration case;
4. one model decode/replay success and one replay mismatch;
5. the three small real-contract fixtures;
6. one proof-gate negative test per independent gate.

Prefer property/differential tables over copied examples. Add another case only
when it exercises a distinct semantic constructor, failure category, or trust
boundary.

## Evidence and reproduction

### Current suites

From `/home/sho/io/plutuss`:

```sh
/usr/bin/time -f 'REFINE elapsed=%e user=%U sys=%S maxrss=%M exit=%x' \
  Test/Refine/run.sh
/usr/bin/time -f 'SMT elapsed=%e user=%U sys=%S maxrss=%M exit=%x' \
  Test/SMT/run.sh
```

Observed:

```text
REFINE elapsed=9.42 ... maxrss=94984 exit=0
SMT elapsed=16.81 ... maxrss=95028 exit=0
```

These passing suites are necessary but do not cover a real validator or the
source-to-deployment trust chain.

### Refined builtin Flat failure (Proposal 01 pre-fix baseline)

This reproduction records the defect that Proposal 01 subsequently repaired;
it is not the current post-Proposal-01 behavior.

```sh
chez -q <<'SCM'
(library-directories (list "src"))
(import (chezscheme)
        (plutuss dsl)
        (plutuss frontend)
        (plutuss flat)
        (plutuss refine))
(define/refined (inc (x integer))
  #:requires ()
  #:returns (r integer)
  #:ensures ()
  #:total
  ((builtin addInteger) x (con integer 1)))
(define term (refined-function-term inc))
(flat-encode-program (vector 1 1 0) (name->debruijn term))
SCM
```

Observed:

```text
Exception in bdesc-index: addInteger is not of type #<record type bdesc>
```

### Concrete list-Data Flat roundtrip

```sh
chez -q <<'SCM'
(library-directories (list "src"))
(import (chezscheme)
        (plutuss flat)
        (plutuss machine)
        (plutuss builtins))
(define term
  (vector 'app
          (vector 'builtin (builtin-lookup "listData"))
          (vector 'con (cons '(list data) (list (list 'I 1))))))
(define bytes (flat-encode-program (vector 1 1 0) term))
(define-values (version decoded) (flat-decode-program bytes))
(write (machine-run term)) (newline)
(write (machine-run decoded)) (newline)
SCM
```

Observed:

```text
#(con (data List ((I 1))))
#(con (data List ((I 1))))
```

In contrast, `Test/SMT/constant-provenance.ss` and
`Test/SMT/constant-provenance-matrix.ss` currently assert SAT for the
Flat-normalized error observation and UNSAT for success. This is the minimized
contradiction to adjudicate through the oracle hierarchy above.

### Official listData/mapData differential

From `/home/sho/io/wip/moist`:

```sh
lake exe conformance \
  /home/sho/io/plutuss/plutus/plutus-conformance/test-cases/uplc/evaluation/builtin/semantics/listData
lake exe conformance \
  /home/sho/io/plutuss/plutus/plutus-conformance/test-cases/uplc/evaluation/builtin/semantics/mapData
```

Observed:

```text
listData: 1/1 pass
mapData: 0/1, evaluation failed (expected success)
```

The fixtures are `listData/listData.uplc[.expected]` and
`mapData/mapData.uplc[.expected]`. Running those textual fixtures through
plutuz succeeds in both cases. The `listData` pass does not clear the Flat
defect: Moist's text parser creates `ConstDataList`, whereas its Flat decoder
creates the generic typed list that the current Moist `ListData` case rejects.

## Proposal 01 post-code adversarial gate

Verdict: **ACCEPT** for the narrow refined-builtin Flat serialization claim.

The accepted product diff is limited to:

- one private descriptor/symbol/string resolver in `src/plutuss/flat.ss`;
- one compact eight-check regression in
  `Test/Refine/artifact-parity.ss`; and
- one existing-harness entry in `Test/Refine/run.sh`.

Source inspection confirms that the descriptor is resolved before the builtin
node tag is written. Unknown names and invalid representations raise an
assertion attributed to `flat-encode-program`; the public call returns no
bytevector. The patch does not add an AST prepass, shared resolver, numeric
alias, case folding, snapshot change, builtin mapping, or semantic/symbolic
claim.

Independent validation observed:

```text
focused artifact regression       8/8 pass
all 101 registered builtins       519/519 adversarial claims pass
Test/Refine/run.sh                pass
Test/SMT/run.sh                   pass
example-refinement.ss             exit 0 with coverage gates unchanged
original refined addInteger repro 10-byte artifact, CEK result 42,
                                  byte-identical re-encode
```

The adversarial sweep covered descriptor/symbol/string byte parity, decoded
builtin indices, encode/decode/re-encode equality, caller-input preservation,
mutable-string returned-byte independence, unknown symbol/string names,
case-sensitive lookup, numeric and other invalid objects, and an invalid
builtin nested after an already encoded term prefix.

This acceptance mitigates only the serialization sub-defect. It does not close
the exact-artifact verification risk, certify the typed list/pair oracle,
establish symbolic coverage, validate solver trust, or authorize a
`verified` result.

## Proposal 02 pre-code adversarial gate

Verdict: **REJECT AS WRITTEN**. No implementation is authorized from the
specialization-only, unaudited-policy design.

This is the auditable verdict on the first, pre-fork draft. Findings 1–4
remain controlling. Its availability recommendation was superseded before any
W0.2 code change: current mainnet deploys PV11/Variant E and all 101 local
builtin names, so the replacement proposal chooses the full typed-compound
boundary, including arrays and exact builtin-constant casing. It retains a
65/36 checker split and reports nine live-but-unimplemented names as
`unsupported-by-compiler`.

### Stop-the-line findings

1. Moist does not retain the type of a generic compound constant at runtime.
   `Term.Constant` initially pairs a `Const` with a `BuiltinType`, but
   `Moist/CEK/Machine.lean` reduces it to `VCon c`. `ConstList`, `Pair`, and
   `ConstArray` store values without their element/component type.
   `Const.constType` then reports all generic lists as `list data`, all generic
   pairs as `pair data data`, and all generic arrays as `array data`;
   `Readback.lean` uses that reconstruction. The official Plutus CEK instead
   retains `Some (ValueOf uni)` in `VCon`.
2. Specialized Data constructors repair the two motivating fixtures but do
   not repair generic empty lists, a generic tail becoming empty, nested empty
   compounds, or generic pairs/arrays. Current `MkCons` accepts any `Const`
   head for a generic `ConstList`; current `WriteBits` accepts an empty generic
   list independently of its declared element type. Removing only
   `ListToArray` therefore leaves checked runtime-type obligations unsound.
3. The proposed conformance gate is blind to the defect:
   `Moist/CEK/Readback.lean` compares constants while ignoring their
   `BuiltinType`. `Moist/Plutus/Encode.lean` also lacks a `ConstArray` value
   branch and falls through without encoding the array value. Machine,
   readback, typed comparison, and encoding cannot remain optional audit
   targets.
4. The proposal omits a directly coupled ledger mismatch. Official
   `unConstrData` returns `pair integer (list data)`. Moist and the Scheme SMT
   port currently construct a `PairData` containing Data-wrapped components;
   the Scheme concrete runtime is already correct. W0.2 must repair the Moist
   concrete result, symbolic projection/result kind, and
   success/failure/simulation proof families, or remain open.
5. `expModInteger` is CIP-0109, `dropList` is CIP-0132, and the `Array` type
   plus `indexArray`, `lengthOfArray`, and `listToArray` are CIP-0138. All
   five functions are Batch 6 and are now deployed; the first draft still had
   no ledger-language, builtin-semantics, or cost-model target. A focused run
   under Moist's conformance runner's 10,000,000,000 CPU limit passed 11/16
   `dropList` cases; cases 09, 10, 14, 15, and 16 reported out of budget. This
   is runner-mode/budget evidence, not proof that the functional drop formula
   is wrong.

### Bounded redesign choices

An amended proposal may choose one of two boundaries:

- Retain the exact `BuiltinType`/universe in concrete and symbolic compound
  values through parsing, Flat, CEK evaluation, builtin unlifting/results,
  readback, equality, and encoding. State and prove the canonical
  `(Const, type)` well-formedness invariant.
- Narrow W0.2 to Data-specialized canonicalization. Checked validation must
  reject every generic compound constant/flow and every builtin whose runtime
  type obligation cannot be proved with the erased representation. Remove all
  generic pair/list/array and polymorphic-preservation claims.

In either design:

- pin a ledger language and builtin-semantics version, the Plutus Core/Flat
  specification, and an authoritative reference evaluator ahead of
  differential implementations;
- for the deployed PV11/Variant-E profile, fully implement and prove the five
  already-modeled Batch-6 functions, including the complete typed-array
  surface, while rejecting the other nine live Batch-6 functions as
  `unsupported-by-compiler`;
- derive the final supported count from a complete consumer audit rather than
  declaring a preliminary count;
- include `UnConstrData`, `Machine.lean`, `Readback.lean`, `Encode.lean`, and
  the typed oracle in the mandatory semantic and proof scope;
- keep the differential additions table-driven, adding only distinct cases
  for typed tail/nesting, generic `MkCons` mismatch, empty wrong-typed
  `WriteBits` input or unsupported rejection, exact `unConstrData`, and
  live-but-checker-unsupported builtin rejection;
- run named `#print axioms` audits for the amended success, failure,
  simulation, and compound-invariant theorems; a build alone is not an axiom
  or declaration-dependency audit;
- prohibit `Coverage.lean` changes in this wave; and
- avoid a self-referential manifest field. A committed manifest can bind the
  external Moist/conformance commits, the Plutuss baseline/parent, and
  recomputed semantic digests excluding itself; the final Plutuss commit
  identity requires an external build/release attestation.

The amended bookkeeping must remove every stale policy-count assertion, update
the README claim repaired by Proposal 01, update the unsupported count only
after the audited policy is final, and record the type-erasure,
`unConstrData`, and ledger-version risks. Proposal 02 requires another
adversarial pre-code review before implementation.

## Proposal 02 revised current-mainnet pre-code gate

Verdict: **ACCEPT FOR IMPLEMENTATION, NOT RELEASE**.

The revised proposal resolves every pre-code stop condition found in the two
rejected designs. It authorizes Stage 0 and the staged W0.2 implementation
described in `IMPLEMENTATION_PROPOSAL_02.md`, subject to all of that proposal's
acceptance and rollback gates. In particular, the accepted design:

- binds Plutus V3/PV11/Plutus Core 1.1.0/Variant E, the deployed evaluator
  revision, both phase-1 bounds, all 101 ledger names, and authoritative
  synced-node cost evidence instead of treating a newer corpus or provisional
  digest as semantic authority;
- retains recursive list, pair, and array type metadata in concrete and
  symbolic values under one canonical well-formedness invariant, with a
  pre-optimization whole-AST preflight and a named completeness theorem whose
  dependencies are restricted to a frozen foundation-axiom allowlist;
- repairs `unConstrData` to the official
  `pair integer (list data)` result and requires exact typed equality,
  readback, encoding, model decoding, and Scheme parity;
- implements full arrays and all five PV11 constant-casing families while
  retaining the mechanically derived 65-supported/36-unsupported checker
  frontier and rejecting the nine live-but-unimplemented Batch-6 names as
  `unsupported-by-compiler`;
- corrects Moist arrays to official ProtoArray tag 12 and rejects legacy tag
  9, while distinguishing Value tag 13 from Data and preserving Scheme's
  existing raw concrete Value behavior;
- requires Scheme Flat type decoding to be kind-correct and total, rejecting
  naked proto tags, wrong-kinded applications, trailing type tags, and every
  malformed input that would otherwise normalize into a different artifact;
  and
- keeps the work atomic across Moist and Scheme, freezes coverage claims and
  unrelated semantics, and uses the sparse falsification matrix rather than a
  broad Cartesian test expansion.

This verdict is a design authorization only. Stage 0 evidence must be reviewed
before semantic implementation proceeds, and every later checkpoint still
requires independent source/diff review plus adversarial post-code validation.
No risk is closed, no compatibility manifest is accepted, and no stable,
production, universally verified, or release claim follows from this pre-code
acceptance.

## D-016 external Batched-AMM evidence-intake gate

Verdict: **ACCEPTED AS BOUNDED EXTERNAL EVIDENCE; NO PLUTUSS PRODUCT OR RELEASE
CREDIT**.

The accepted external records are the combined native worklog at SHA-256
`5f5ba41248ec3cd4549c5535208f0a1488262a086639c8f0585a6ac7bee14e99`,
the batch-tail review/preaudit pair at
`4dd795d276fd5bc261cf5fb6d7cdcfc994b665c28e4e7fd28d1341fc2dc59c68`
and
`dd41b3ad310e1bb823773de72dfea99d4391ae35a170f567b2d7d30077d618ca`,
and the snapshot review/preaudit pair at
`76d9c149b0c0eb5647279abb06209e7f3c64b70a870454d6856b2e97fdf881ac`
and
`0a02ef48dd182852ee1590f0f2b1fedc3a7635bce68d8e7986557510cb2c1c57`.

The batch-tail gate independently accepted exactly four N=1 host
classifications, 18/18 focused hostile tests, and two full inherited replays of
88 native-v3 rows, 31 lifecycle triples, and 22 negative contexts. Host
classifier execution credit is always false. The snapshot gate accepted only
`native-action22-cse-projection-v1`: 61/61 CSE/projection assertions, 20
non-no-op mutations, the exact five action-22/action-23 role executions, 21/21
lifecycle evidence checks, independent recomputation and decode of all 30
artifact rows, and two 13-source-file rebuilds of the exact 109-file package.
The final snapshot closure and package aggregate are
`916b283deda2c57ae955ae2d492ee22da165202a793ac3b45cd53c9bde7cccd3`
and
`18ae1dc1bb950164bb07955f15a2ad4f721aa9114a20f98b323bacb582fb043f`.

Adversarial acceptance depends on the external review boundaries, not merely
on either public verifier. The batch classifier is host-side and N=1. The
snapshot transition remains an integer rather than the typed semantic-v5
hash32, so `semantic_match=false`; the five frozen semantic-v5 differential
outcomes, an independent complete-preimage/CSE-mutation oracle, full inherited
runtime credit, arbitrary Value shapes, phase-1 validity, deployed parity,
global sequencing, budgets, economic safety, and production readiness are not
accepted.

This repository imports none of those source or artifact bytes. D-016 records
the evidence as future W3/W4 design input only. It does not satisfy a typed
Cardano schema, validator entrypoint, Plutuss checked/deployed artifact,
counterexample replay, proof, stable-core, production-platform, or release
gate, and it closes no risk.

## Review procedure for every implementation wave

For each proposed wave:

1. State the exact user-visible claim it enables.
2. Identify which trust boundary and P0/P1 item it touches.
3. Show why the smallest design preserves truth terminology.
4. Reject unrelated API, builtin, optimizer, or test expansion.
5. Have an implementation agent produce the change.
6. Have a separate reviewer inspect source, diff, and tests.
7. Have this adversarial role attempt the relevant attacks and fixture cases.
8. Record measured behavior and unresolved risk in the validation ledger.
9. Do not advance the release tier while any required gate remains open.

Proposal 01 supplied the first narrow artifact-integrity slice. The next
authorized work is Proposal 02 Stage 0; neither acceptance should be presented
as completion of the platform.
