# Cardano Contract Ecosystem Audit

Status: research input for the Plutuss refinement-platform roadmap

Research date: 2026-07-29

## Scope and method

This audit asks one practical question: what must a refinement workflow support
before teams can safely use it on production Cardano protocols?

The repositories below were inspected at fixed commits. Counts are descriptive,
not quality scores. They were obtained from the checked-out snapshots and are
included only to show the scale and shape of each example.

| Project | Snapshot | Observed shape | Most relevant lesson |
| --- | --- | --- | --- |
| SundaeSwap V3 | [`be33466`](https://github.com/SundaeSwap-finance/sundae-contracts/tree/be33466b7dbe0f8e6c0e0f46ff23737897f45835) | 34 Aiken files, about 7.3k lines, eight validators | Verification must understand parameter and script-hash dependency graphs, not just isolated functions. |
| Indigo | [`17cee5`](https://github.com/IndigoProtocol/indigo-smart-contracts/tree/17cee5eb0ff1c1c247e4b48d9513846950b8d1ab) | 29 source modules and about 12k lines of tests across several protocol slices | Production protocols need transaction/emulator scenarios, attack variants, and budget checks alongside local proofs. |
| Minswap StableSwap | [`0f093d5`](https://github.com/minswap/minswap-stableswap/tree/0f093d57f158572437f7fb02b967672508867a19) | Pool, order, batching, and LP policy validators | Batching creates cross-script and whole-transaction obligations; deployment derives one script parameter from another script's hash. |
| MuesliSwap pools | [`19f5418`](https://github.com/MuesliSwapTeam/muesliswap-cardano-pool-contracts/tree/19f5418d385f698b5caa758b5dc9804d52e89aed) | 13 Haskell files and detailed security rationale | Value conservation, unique satisfaction, and authorization can fail even when each local branch looks plausible. |
| Aegis | [`e6fb849`](https://github.com/Flux-Point-Studios/aegis-contracts/tree/e6fb849ccbeab23fd5498851a9ce2f3d07a79dbb) | Five validators, extensive unit/fuzz/red-team material, deployment scripts | A useful assurance story connects audit findings, Z3 checks, fuzzing, exact parameterized scripts, hashes, and live reference UTxOs. |
| Sundae treasury | [`84e105a`](https://github.com/SundaeSwap-finance/treasury-contracts/tree/84e105a9ff797fdf9873e0a5b71df9f108d8c008) | Small validators plus a much larger off-chain emulator suite | Even a compact on-chain system needs generated off-chain types, many instantiated deployments, and transaction-level scenarios. |
| Merkle Patricia Forestry | [`540dfdb`](https://github.com/aiken-lang/merkle-patricia-forestry/tree/540dfdbf61f8697c548db460dee1beff78cadb19) | On-chain Aiken and off-chain JavaScript implementations | Authenticated data structures need recursive specifications, CBOR vectors, and differential on/off-chain checks. |
| Cardano CTF | [`43de1e4`](https://github.com/vacuumlabs/cardano-ctf/tree/43de1e4186674f10563f30b29cc2bc1f743cf30d) | Deliberately vulnerable Plutus contracts and exploits | A small adversarial corpus is more valuable than hundreds of shallow generated tests. |
| Aiken design patterns | [`8d05b29`](https://github.com/Anastasia-Labs/aiken-design-patterns/tree/8d05b2901689d10ec5128d4b64b18dc96ff9ba98) and [`62d97c1`](https://github.com/Anastasia-Labs/design-patterns/tree/62d97c1a32a040b877f7d78cc915d9c788bc9a89) | Transaction and validator design patterns with property tests | Common exploits recur around normalization, indexing, double satisfaction, observers, and delegated authorization. |

This is an engineering survey, not a claim that every repository is secure or
that every observed pattern is ideal.

## What real Cardano contracts require

### 1. Protocols are graphs of scripts and instantiated artifacts

SundaeSwap's build applies parameters in an ordered cascade: the settings hash
feeds the pool scripts, the pool hash feeds other scripts, and final validator
hashes are emitted only after application. The script also records the Git
commit, compiler version, and hashes of source files
([build script](https://github.com/SundaeSwap-finance/sundae-contracts/blob/be33466b7dbe0f8e6c0e0f46ff23737897f45835/build.sh)).
Minswap similarly applies blueprint code and derives pool, batching, and order
hashes in sequence
([build-plutus.ts](https://github.com/minswap/minswap-stableswap/blob/0f093d57f158572437f7fb02b967672508867a19/build-plutus.ts)).

Therefore, the unit of release assurance cannot be an unparameterized source
definition. It must be an instantiated artifact graph:

```text
source + compiler + profile
  -> base UPLC
  -> ordered CBOR parameter applications
  -> exact Flat program
  -> ledger script hash
  -> downstream parameters and dependent scripts
```

A proof attached to an earlier node does not automatically prove a later node.

### 2. Most important invariants are transaction-wide

Production validators inspect inputs, reference inputs, outputs, mint fields,
withdrawals, signatories, validity intervals, datum/redeemer maps, and sibling
scripts. Representative obligations include:

- the exact asset bundle is conserved apart from the permitted fee or mint;
- exactly one state-thread token identifies the continuing state;
- an order input is satisfied once, by the intended batcher and pool;
- redeemer indices resolve to the intended input or output;
- a governance or oracle reference is authentic and sufficiently fresh;
- a validity interval is normalized before testing a deadline;
- minted quantities and token names match the intended transition;
- every continuing output carries a datum consistent with its value;
- no unrelated input can satisfy a delegated authorization condition.

The MuesliSwap repository documents concrete fixes motivated by a liquidity
token minting error and cross-validator/double-satisfaction behavior
([security rationale](https://github.com/MuesliSwapTeam/muesliswap-cardano-pool-contracts/blob/19f5418d385f698b5caa758b5dc9804d52e89aed/README.md)).
The Anastasia patterns collect related designs such as transaction-level
minters, zero-withdrawal observers, redeemer indexing, value normalization, and
double-satisfaction defenses
([pattern catalog](https://github.com/Anastasia-Labs/aiken-design-patterns/tree/8d05b2901689d10ec5128d4b64b18dc96ff9ba98)).

Plutuss should still prove pure helpers, but the refinement platform must make
whole-context properties a first-class target.

### 3. Abnormal behavior is part of the contract

Ledger validators are partial in practice: malformed data, absent inputs,
wrong-purpose execution, failed lookups, invalid token maps, and impossible
indices must reject. A useful specification needs both normal and abnormal
postconditions:

```text
requires      legal caller-controlled domain
returns       normal result relation
errors-when   precisely characterized rejection paths
```

Treating every function as total hides the most security-sensitive boundary.
Treating every error as acceptable makes a postcondition vacuous. The platform
must report normal, rejected, uncovered, and runtime-failed outcomes separately.

### 4. Ledger assumptions must be named, scoped, and visible

Some properties depend on facts not established by one validator: a one-shot
NFT was initialized correctly, a reference script is the expected version, a
datum schema was generated consistently, or no upgrade key was compromised.
Minswap's deployment documentation, for example, records the pool NFT
provenance and deployed identifiers rather than silently assuming them
([repository](https://github.com/minswap/minswap-stableswap/tree/0f093d57f158572437f7fb02b967672508867a19)).

Plutuss should distinguish:

- ledger guarantees supplied by the Plutus execution model;
- decoded-data preconditions checked by the script;
- invariants established by another policy or transition;
- deployment facts tied to an artifact or transaction;
- user assumptions that remain outside verified scope.

An assumption must taint every dependent result and appear in the release
report. It must never be rendered as an ordinary proven fact.

### 5. Serialization is semantic, not incidental

Datum/redeemer shape, constructor tags, map ordering/duplication behavior, and
parameter CBOR bytes affect the executable program. Merkle Patricia Forestry
keeps on-chain and off-chain implementations and tests CBOR behavior
([repository](https://github.com/aiken-lang/merkle-patricia-forestry/tree/540dfdbf61f8697c548db460dee1beff78cadb19)).
Sundae treasury generates off-chain types from the blueprint and then applies
the exact encoded parameters
([code generation](https://github.com/SundaeSwap-finance/treasury-contracts/blob/84e105a9ff797fdf9873e0a5b71df9f108d8c008/codegen.sh),
[build](https://github.com/SundaeSwap-finance/treasury-contracts/blob/84e105a9ff797fdf9873e0a5b71df9f108d8c008/build-intersect.sh)).

This matters immediately in Plutuss. Its current Moist oracle, Scheme symbolic
port, and concrete Scheme CEK disagree on typed list/pair behavior. Official
Plutus conformance expects `listData` and `mapData` to accept the corresponding
well-typed generic lists; source-origin-specific `ConstDataList` or
`ConstPairDataList` behavior is therefore a model defect, not a legitimate
semantic distinction. A source-level symbolic result cannot certify any
deployed artifact until the Moist model is repaired, the repair is ported to
Scheme, and both agree with official text and Flat conformance
([validation ledger](../VALIDATION_LEDGER.md),
[adversarial analysis](../reviews/ADVERSARIAL_ACCEPTANCE.md)).

### 6. Assurance is layered

The audited projects combine several kinds of evidence:

- small deterministic unit tests for calculation and branch behavior;
- property/fuzz tests for large input spaces;
- transaction/emulator scenarios for script interactions;
- exploit regressions derived from findings or incidents;
- script-size and execution-budget measurement;
- reproducible build and deployment metadata;
- in Aegis, additional hand-written Z3 and red-team material.

Aegis's publisher refuses scripts with unapplied parameters, extracts
`compiledCode` and `hash` from the selected blueprint, and records the
transaction and reference UTxO
([publish_refs.py](https://github.com/Flux-Point-Studios/aegis-contracts/blob/e6fb849ccbeab23fd5498851a9ce2f3d07a79dbb/deploy/scripts/publish_refs.py)).
That is a strong deployment pattern, although a hand-maintained Z3 translation
still creates a potential drift boundary. Plutuss can improve on it by deriving
symbolic obligations from the exact compiler artifact.

Refinement verification should orchestrate these layers, not attempt to replace
all of them.

## Developer-experience comparison

### Aiken

Aiken offers a coherent project loop: scaffold, modules/packages, editor
integration, `check`, `build`, tests/benchmarks, documentation, and a CIP-57
blueprint that binds schema and compiled validators
([getting started](https://aiken-lang.org/fundamentals/getting-started)).
Its troubleshooting tools expose traces and CBOR diagnostics
([troubleshooting](https://aiken-lang.org/language-tour/troubleshooting)), while
the UPLC CLI can evaluate, format, encode, and decode terms
([UPLC CLI](https://aiken-lang.org/uplc/cli)).
Its optimization guidance is deliberately empirical: benchmark, inspect, then
make surgical changes
([optimizing programs](https://aiken-lang.org/optimizing-programs)).

Plutuss should borrow the cohesive loop, artifact inspection, and blueprint
integration. It should not import broad automatic optimization: Plutuss's value
is explicit UPLC control, so proof and cost reports should explain user-directed
changes.

### Scalus

Scalus combines on-chain and off-chain Scala, transaction construction, an
emulator-to-network testing ladder, source-aware debugging, exact budget
assertions, profiling, property/state-machine testing, and blueprint generation
([documentation](https://scalus.org/docs),
[smart contracts](https://scalus.org/docs/smart-contracts),
[testing](https://scalus.org/docs/testing)).

The most transferable ideas are:

- retain source locations through intermediate forms;
- reproduce a failing release evaluation in a diagnostic build;
- expose exact CPU/memory/script-size budgets and profiles;
- let one typed domain model feed validator, off-chain, and test code;
- make scenario/state-machine tests easy without claiming they are proofs.

### Plutarch

Plutarch preserves explicit UPLC control through a typed Haskell EDSL. Its
testing support emphasizes property tests with shrinking, golden UPLC/evaluation
results, algebraic laws, and CSV budget baselines
([repository](https://github.com/Plutonomicon/plutarch-plutus/tree/c3b4771901b2bc5ba0c1e1fed66de3c0f5523069)).
Explicit sharing and hoisting are visible performance decisions.

Plutuss should similarly make sharing, representation, and cost decisions
inspectable. A verifier should compare artifact and budget deltas; it should not
silently rewrite a contract into a supposedly optimal form.

### Plutus and ledger conformance

Plutus provides the normative UPLC/Plutus Core implementation, tests, cost
machinery, and conformance infrastructure
([source repository](https://github.com/IntersectMBO/plutus),
[Plutus Core specification](https://plutus.cardano.intersectmbo.org/resources/plutus-core-spec.pdf),
[conformance API](https://plutus.cardano.intersectmbo.org/haddock/master/plutus-conformance/PlutusConformance-Common.html)).
Conformance distinguishes textual UPLC and Flat input modes. A release-grade
Plutuss result therefore needs to pin the language version, exact Flat bytes,
builtin semantics, and applicable cost model.

## Exact artifact provenance and parity

This is the strongest cross-ecosystem conclusion and a release blocker for any
future `verified` claim. It comes after a more immediate blocker: the semantic
oracle must first agree with official Plutus conformance.

Keep four identities separate:

- `artifact_id`: ledger Plutus language tag/version plus the exact serialized
  script bytes in the ledger script-hash domain;
- `spec_id`: refinement schema, source-labelled obligations, and versioned
  domain-library semantics;
- `build_manifest_id`: source/compiler/dependency/parameter provenance that
  produced the artifact;
- `evidence_run_id`: artifact, specification, semantic-oracle attestation,
  solver/prelude/configuration, and concrete replay environment.

Solver options and refinement schemas must not redefine deployed-code identity.

For each fully parameterized validator or minting policy, produce a
content-addressed build/evidence manifest containing:

1. repository revision and source-tree digest;
2. Plutuss/compiler version, configuration, dependency lock, and build profile;
3. separate artifact, specification, build-manifest, and evidence-run IDs;
4. refinement schema digest and stable obligation identifiers;
5. normalized/lowered intermediate digest;
6. UPLC program version and ledger Plutus language tag/version;
7. ordered parameter-application graph and exact CBOR parameter bytes;
8. exact Flat payload digest, exact ledger script serialization digest, and
   ledger script hash;
9. blueprint `compiledCode` digest and schema digest, when exported;
10. Flat decode/re-encode round-trip digest;
11. CEK/builtin implementation identifier and ledger cost-model/era digest;
12. Moist revision, named theorem/declaration and transitive dependency
    digests, no-`sorryAx`/reviewed-axiom audit, Scheme port revision, official
    conformance snapshot, and cross-engine semantic-attestation digest;
13. symbolic prelude version; approved solver binary digest/version; structured
    no-shell runner protocol, argv/options/seed and resource/output bounds;
    same-session `check-sat`/`get-value` transcript digest; explicit symbolic
    bound/timeout; and normalized query digest;
14. result status, dependency/assumption taint, and unsupported symbolic
    frontier;
15. for a promoted counterexample, the violation model, decoded input, and exact
    CEK replay result;
16. optionally, deployment transaction and reference UTxO identifiers.

The required parity gate is:

```text
official conformance
  -> repaired Moist semantics and proofs
  -> exact Scheme port
  -> compact cross-engine attestation
  -> parameterized source
  -> lower
  -> Flat encode
  -> Flat decode
  -> verify the decoded term
  -> CEK-evaluate the same decoded term
  -> hash and deploy those exact bytes
```

Structural or canonical-digest equality must be checked across the relevant
boundaries. If the semantic oracle is uncertified or refinement-bearing terms
cannot enter the Flat path, the result must be `inconclusive`, never `verified`.
The conformance matrix alone is not a proof: the attestation must bind the named
Moist theorem dependency closure and reject `sorryAx` or unreviewed axioms.
Likewise, a solver version string alone is not evidence; only the bounded,
same-process, no-shell runner described above may contribute to a proof result.

## Staged representative workflow corpus

Begin with four compiler-boundary fixtures, then add two Cardano workflows, then
one recursive structure. Each exercises a distinct, error-prone boundary; this
is not a request for hundreds of nearly identical tests.

| Stage | Fixture | Core invariants | Execution layers |
| --- | --- | --- | --- |
| First | Data/list/pair oracle | official `listData`/`mapData` behavior for empty/nonempty typed containers | Moist text/Flat, Scheme concrete/symbolic, official conformance |
| First | One unparameterized artifact, then one parameter edge | exact serialization, ordered CBOR application, reproducible hash | build manifest, Flat round-trip, CEK |
| First | AMM arithmetic helper | legal domain, fee/rounding relation, normal versus error behavior | violation model, concrete CEK, budget |
| First | Symbolic frontier | supported small case and a larger unsupported recursive path | explicit `inconclusive/symbolic-frontier` |
| Workflow | Treasury transition | authorization threshold, validity interval, value conservation, continuing datum | full `ScriptContext`, workflow mapping |
| Workflow | Batched order | unique input/redeemer association, no double satisfaction, intended pool/batcher | multi-validator context, exploit mutation |
| Later | Merkle root transition | membership/non-membership and update relation, malformed proof rejection | structural recursion, CBOR golden, differential test |

For adversarial coverage, add a small mutation set around index substitution,
duplicate satisfaction, datum/value mismatch, unauthorized mint, boundary-time
changes, and malformed serialization. Keep only mutations that represent a
known Cardano failure class or a difficult compiler boundary.

## Immediate implications for Plutuss

Improvements possible before universal symbolic coverage exists:

- repair typed list/pair/Data builtin semantics against official conformance and
  attest the Moist and Scheme implementations;
- build exact Flat artifacts and concrete-replay them, failing closed on
  semantic drift while symbolic parity is unavailable;
- introduce stable source-labelled obligations and one deterministic
  machine-readable evidence report;
- obtain checked declared values from satisfiable queries, preserve them as
  violation models, and promote one only after exact CEK replay;
- after the semantic/artifact spine passes, provide project matrices across
  validator, branch, invariant, deployment profile, and evidence layer;
- generate reproducibility/proof manifests and explicit assumption ledgers;
- add transaction-context schemas and a small Cardano refinement library while
  preserving `violation-model`/`inconclusive` outcomes;
- track script size, CPU, memory, and proof stability as explicit baselines.

Claims blocked on missing symbolic/artifact coverage:

- a universal `verified` status for arbitrary refinement definitions;
- any affected typed list/pair/Data result until oracle repair and port
  attestation are complete;
- compositional whole-protocol proof certificates;
- unbounded structural recursion or termination claims;
- source-to-deployed-artifact equivalence without exact Flat parity;
- optimized/unoptimized equivalence without a checked transformation proof or
  sufficiently scoped differential evidence.

The product should expose those boundaries prominently. Honest partial evidence
is useful; a polished but unsound green badge is not.
