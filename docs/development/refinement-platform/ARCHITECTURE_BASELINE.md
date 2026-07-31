# Architecture baseline

Status: inspected baseline, no product-code changes
Baseline date: 2026-07-29

Post-baseline note (2026-07-30): Proposal 01's bounded
refined-builtin Flat serializer patch is implemented, validated, and
adversarially accepted. Serializer-failure statements below describe the
inspected baseline; exact artifact binding remains open.

## Repository identities

| Repository | Revision | Branch | Role |
| --- | --- | --- | --- |
| `/home/sho/io/plutuss` | `c8d5767` | `uplc-smt-compiler` | Scheme DSL, concrete UPLC toolchain, ported symbolic compiler, refinement workflow |
| `/home/sho/io/wip/moist` | `7030ca3` | `sho/smtcompattempt3` | Lean semantic oracle, symbolic compiler, soundness proofs, differential tooling, plutuz reference implementation |

The two revisions were committed seconds apart on 2026-07-20, but there is no
machine-readable dependency or compatibility lock between them. Moist is
currently clean and one commit ahead of its tracked remote. Plutuss began with
only the protected untracked `Jul30Prompt.md`.

## Current end-to-end path

```text
Plutuss DSL/refinement syntax
  -> immutable refined definition and exact-call expansion
  -> named UPLC term
  -> concrete CEK evaluation
  -> name-to-de Bruijn conversion
  -> Flat encoder / Flat decoder

same source or Flat program
  -> checked symbolic normalization
  -> fueled guarded symbolic CEK
  -> ok / error / unresolved outcomes
  -> result-kind and contract projections
  -> structural SMT prelude and query DAG
  -> sealed checked query
  -> Z3 subprocess
  -> refinement obligation aggregation
```

Today the verifier primarily checks the DSL/text term, while the Flat artifact
is a separate path. That separation is observable and currently unsound as a
deployment claim.

## Plutuss layers

### Concrete language and artifact toolchain

| Area | Representative modules | Responsibility |
| --- | --- | --- |
| DSL and frontend | `src/plutuss/dsl.ss`, `src/plutuss/frontend.ss` | Source construction, named terms, de Bruijn conversion |
| Builtins | `src/plutuss/builtins.ss` | Builtin descriptors, names, indices, concrete implementations |
| Concrete CEK | `src/plutuss/machine.ss` | Call-by-value UPLC execution and budgets |
| Flat | `src/plutuss/flat.ss` | Program serialization/deserialization |
| Data helpers | `src/plutuss/data.ss` and DSL datatype facilities | UPLC Data construction and matching |
| Legacy SMT | existing non-compiler SMT modules | Older facilities kept separate from the checked compiler facade |

### Checked symbolic compiler

The stable facade is `(plutuss smt compiler)`. Its internal pipeline includes:

- provenance-specific source normalization for named/text and Flat input;
- symbolic declarations and generated input representations;
- a fueled guarded symbolic CEK;
- explicit success, runtime error, and conservative unresolved/frontier paths;
- typed result projections and compaction;
- expectations, assertions, and source-rooted query construction;
- demand-selected structural SMT prelude generation;
- immutable sealed checked queries;
- DAG-aware SMT rendering; and
- strict Z3 subprocess/protocol handling.

The supported policy contains 65 non-cryptographic/non-Value builtins and
rejects 36 operations. Rejection is the correct policy until exact semantics
and proof evidence exist.

### Refinement layer

| Module | Responsibility |
| --- | --- |
| `src/plutuss/refine/core.ss` | Sealed immutable definitions, clause descriptors, snapshots, fingerprints |
| `src/plutuss/refine/syntax.ss` | `define-refinement`, `define/refined`, exact `refined-call` syntax |
| `src/plutuss/refine/lower.ss` | Capture-safe substitutions and symbolic declarations |
| `src/plutuss/refine/backend.ss` | Obligation generation, coupled non-vacuity target, caching, aggregation, status |
| `src/plutuss/refine/workflow.ss` | Exact-identity predicate inventories, phase coverage, independent all-case workflows |
| `src/plutuss/refine/diagnostics.ss` | Unchanged human reports plus canonical query-free definition/workflow evidence |

Supported refinement kinds are:

```text
integer, bool, bytestring, string, unit, data, list, data-list,
pair-data-list, pair, array, constructor, any
```

Effects are total, may-error, and errors-when. Relational postconditions for a
may-error function are intentionally unsupported. `refined-call` is exact UPLC
application, not a logical summary; this preserves call-by-value semantics at
the cost of formula/code duplication.

Every universal success is currently downgraded because
`universal-symbolic-coverage-certified?` is `#f`. Input representability is
gated separately and currently enabled.

## Moist semantic and proof boundary

The relevant Lean areas include:

| Area | Representative modules | Current evidence |
| --- | --- | --- |
| UPLC representation/codec | `Moist/Plutus/Term.lean`, `Decode.lean`, `Encode.lean` | Flat decode/encode and constants |
| Concrete CEK | `Moist/CEK/*` | Concrete evaluator, parser, builtin semantics, readback |
| Symbolic compiler | `Moist/SMT/*` | Symbolic values, evaluator, query construction, rendering |
| Simulation/soundness | `Moist/SMT/Soundness/*` | Simulation, compiler boundary, result kinds, coverage combinators |
| Input representation | `InputRepresentability.lean` | `GeneratedInput.representable` and result-kind representability |
| Outcome coverage | `Coverage.lean` | Many compositional `CompleteOutcomes` lemmas, but no production `evalSym` theorem |
| plutuz | `/home/sho/io/wip/moist/plutuz` | Zig UPLC codec/CEK useful for differential adjudication |

The full Moist build contains no discovered `sorry`, `axiom`, or `admit` in
the SMT proof tree, but that does not fill the missing end-to-end production
coverage theorem.

## Public workflow observed

The refinement example is `example-refinement.ss`. It demonstrates a valid
identity contract, an exact/inlined identity call, and a broken identity. The
first two remain inconclusive at the missing coverage gate; the broken one
produces a SAT model-level violation.

The bounded workflow checkpoint adds `example-refinement-workflow.ss`. It
demonstrates reusable `requires`/`ensures`/`errors-when` predicate inventories,
two distinct treasury authorization-gate definitions, left-to-right
shared-verifier execution, complete child evidence, and concrete decisions for
`(3,2,4,8)` and `(3,2,9,8)`. It is deliberately ledger-agnostic: there is no
typed Datum/Redeemer/ScriptContext boundary, signer/value/output/token/state
proof, cross-case theorem, solver/session binding, artifact identity, or model
replay.

Primary checks are shell scripts:

```sh
Test/SMT/run.sh
Test/Refine/run.sh
chez --script example-refinement.ss
chez --script example-refinement-workflow.ss
```

There is no root project manifest, package/build command, validator-project
configuration, or CI workflow. The vendored official Plutus conformance suite
is run through `tools/conf.ss`; on Chez 10 its exception-report path itself
fails for a true foreign-library error because `condition/report-string` is
unbound.

## Trust boundaries

| Boundary | Present protection | Remaining gap |
| --- | --- | --- |
| Mutable user AST -> refinement definition | Deep immutable snapshot plus Proposal 01 name resolution | Exact artifact/session binding remains open |
| Raw term -> checked symbolic compiler | Syntax/kind/declaration validation and sealed query | Text/Flat typed constants have different, incorrect behavior |
| Fuel-bounded symbolic execution -> universal claim | Frontier paths and disabled coverage gate | Missing production coverage theorem/attestation |
| Scheme port -> Moist proofs | Manual structural port and matching tests | No version/digest compatibility manifest |
| SMT query -> solver | Balanced command construction and strict output parsing | Mutable shell command, unrecorded solver identity/config, second SAT model run |
| SAT model -> counterexample | Raw balanced model retained | No typed decode, assumption recheck, or concrete CEK replay |
| Verified source -> deployable program | Concrete/Flat tools plus reviewed refined-builtin serialization | No exact artifact/session binding |
| Runtime kind -> Cardano domain type | Broad refinement kinds | No Datum/Redeemer/ScriptContext/Value schemas or codecs |

## Stop-the-line discontinuities

### Typed list/pair source provenance

`Moist/Plutus/Decode.lean` decodes a Flat list as `ConstList`.
`Moist/CEK/Builtins.lean` accepts only `ConstDataList` for `ListData` and
`ConstPairDataList` for `MapData`. The text parser specializes `(list data)`
but does not establish correct generic typed semantics for all pair/list
constants.

Observed oracle differential:

- official `listData` conformance: expected success;
- Moist text runner: success only through parser specialization;
- Plutuss concrete CEK, Plutuss Flat roundtrip, and plutuz: success;
- Plutuss checked Flat symbolic path: currently predicts error;
- official `mapData` conformance: expected success;
- Moist text runner: failure;
- Plutuss concrete CEK and plutuz: success.

This is an oracle/model defect, not a legitimate provenance distinction.
Correct Moist first and port the semantic change exactly.

### Refined builtin Flat serialization (historical baseline; mitigated)

`refine/core.ss` correctly replaces mutable `bdesc` instances with immutable
builtin-name symbols in snapshots. `flat.ss` assumes every builtin node still
contains a `bdesc` and calls `bdesc-index`. A refined `addInteger` function
concretely returns the right value but raises a type error during Flat encode.

The smallest correction is a validated builtin resolver at the Flat boundary,
accepting the existing descriptor path and immutable symbol/string names while
rejecting unknown names. Do not weaken snapshot immutability.

Proposal 01 implemented exactly that boundary and passed post-code review. It
does not close typed-constant parity or exact artifact-manifest gates.

## Gaps for production Cardano development

1. No schema-generated Datum/Redeemer/ScriptContext codecs or well-formedness
   predicates.
2. No validator entrypoint abstraction across Plutus language/ledger versions.
3. No parameter application, script identity/hash, deployment bundle, or
   blueprint-compatible metadata.
4. No emulator/transaction fixture layer tied to concrete and symbolic runs.
5. No model decoder or exact CEK witness replay.
6. No module/specification identity or certified summary composition.
7. No proved structural recursion/termination support for unbounded ledger
   lists and maps.
8. No cost/size report connected to the verified artifact.
9. No reproducible solver/proof/compiler/artifact manifest or trusted cache.
10. No CI/toolchain setup and a stale conformance README claim.

## Constraints to preserve

- Plutuss intentionally gives users direct control over the UPLC AST and should
  not silently adopt Aiken-style optimization that changes the checked term.
- Exact-call semantics are more honest than an unproved modular summary.
- Unsupported crypto, BLS, serialization, and Value operations must remain
  precise unsupported results, not uninterpreted “proofs.”
- A larger symbolic fuel value is not a termination proof.
- Tests added for this program should be compact, table-driven, and
  trust-boundary focused.

For adversarial acceptance details, see
[reviews/ADVERSARIAL_ACCEPTANCE.md](reviews/ADVERSARIAL_ACCEPTANCE.md).
