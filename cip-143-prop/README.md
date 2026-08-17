# WSC programmable-token property experiment

This directory contains one maintained experiment: compile the production
`programmableLogicGlobal` withdrawal-zero UPLC from `wsc-poc` together with a
UPLC-defined Ledger/WSC domain and programmable-token balance predicate.

The SMT compiler receives three symbolic values:

```text
script_context : Data
policy_id      : ByteString
token_name     : ByteString
```

It searches for the counterexample:

```text
exists context, policyId, tokenName.
  boundedLedgerWSCContext(context)
  and programmableLogicGlobal(context) succeeds
  and productionCoherentProgrammablePolicy(context, policyId)
  and inputAtBase(context, policyId, tokenName)
        + signedMint(context, policyId, tokenName)
      > outputAtBase(context, policyId, tokenName)
```

Only the production withdrawal script is executed. The owner, directory,
minting, transfer-logic, and spending scripts are not run.

## Pinned production artifact

- Repository: <https://github.com/input-output-hk/wsc-poc>
- Commit: `2e815a1c034b33d7e06123fe2422e004d395fd28`
- Artifact: `generated/scripts/unapplied/prod/programmableLogicGlobal.json`
- Artifact SHA-256:
  `a6d18e1450985ca31f78ed876bc5d468746a73e88aa81f14223a54eec805b316`

The ignored checkout is expected at `cip-143-prop/wsc-poc`:

```sh
git clone https://github.com/input-output-hk/wsc-poc cip-143-prop/wsc-poc
git -C cip-143-prop/wsc-poc checkout 2e815a1c034b33d7e06123fe2422e004d395fd28
```

## Maintained files

- `run-explicit-asset-property.ss` builds and runs the checked SMT query.
- `lib/cip143/artifact.ss` loads and verifies the production text envelope.
- `lib/cip143/uplc-script-context.ss` defines the Ledger/WSC structural domain
  entirely in UPLC.
- `lib/cip143/predicate.ss` defines the production-aligned explicit-asset
  counterexample entirely in UPLC.
- `FUEL-AND-COVERAGE.md` explains why a bounded UNSAT result also needs timeout
  frontier checks.
- `SMT-SIZE-AUDIT.md` records the exact assumptions, byte abstraction, size,
  solver result, and remaining coverage gap.

## Run

From the Plutuss repository root:

```sh
CIP143_VALUE_TOKEN_UNROLL_LIMIT=1 \
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
chez --script cip-143-prop/run-explicit-asset-property.ss \
  100 60 240 100 2
```

The positional arguments are validator fuel, solver timeout seconds, Ledger
predicate fuel, property fuel, and outer Value-map unroll limit. Add
`compile-only` as the sixth argument to skip Z3.

The default UPLC domain limits inputs, reference inputs, outputs, and auxiliary
collections to five entries. Override them with
`CIP143_MAX_INPUTS`, `CIP143_MAX_REFERENCE_INPUTS`,
`CIP143_MAX_OUTPUTS`, and `CIP143_MAX_AUXILIARY_COLLECTION_SIZE`.
`CIP143_VALUE_TOKEN_UNROLL_LIMIT` independently controls token names per policy.

Set `CIP143_FUEL_DIAGNOSTIC=1` to run the staged timeout-frontier obligations.
Set `CIP143_EXPLICIT_SMT_OUT=/path/query.smt2` to retain the generated query.

## Current interpretation

At the documented settings, the counterexample query is about 524 KB and Z3
returns `unsat` on the development setup. This is a bounded result, not yet a
complete theorem: the Ledger/WSC frontier is closed, but the production
validator timeout frontier remains satisfiable at validator fuel 100. See
`FUEL-AND-COVERAGE.md` and `SMT-SIZE-AUDIT.md` for the precise qualification.

The compiler uses ordinary fuel-bounded symbolic CEK evaluation. UPLC
fixpoints and symbolic Value traversals are unrolled into guarded SMT
expressions; no UPLC recursion is emitted as native SMT recursive functions.
