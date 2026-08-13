# CIP-143 programmable-token quantity experiment

This directory exercises the production `programmableLogicGlobal` UPLC from
`input-output-hk/wsc-poc` through Plutuss's SMT compiler. It is a feasibility
experiment, not a full CIP-143 proof or a replacement for ledger validation.

## Pinned input

- Repository: <https://github.com/input-output-hk/wsc-poc>
- Commit: `2e815a1c034b33d7e06123fe2422e004d395fd28`
- Artifact: `generated/scripts/unapplied/prod/programmableLogicGlobal.json`
- Artifact SHA-256:
  `a6d18e1450985ca31f78ed876bc5d468746a73e88aa81f14223a54eec805b316`
- UPLC: version 1.1.0, 2,442 Flat bytes, 2,455 AST nodes

The checkout itself is intentionally ignored. Recreate it from the Plutuss
repository root with:

```sh
git clone https://github.com/input-output-hk/wsc-poc cip-143-prop/wsc-poc
git -C cip-143-prop/wsc-poc checkout 2e815a1c034b33d7e06123fe2422e004d395fd28
```

The protocol details used here come directly from the pinned sources:

- [`TransferAct` and `mkProgrammableLogicGlobal`](https://github.com/input-output-hk/wsc-poc/blob/2e815a1c034b33d7e06123fe2422e004d395fd28/src/programmable-tokens-onchain/lib/SmartTokens/Contracts/ProgrammableLogicBase.hs)
- [`DirectorySetNode`](https://github.com/input-output-hk/wsc-poc/blob/2e815a1c034b33d7e06123fe2422e004d395fd28/src/programmable-tokens-onchain/lib/SmartTokens/Types/PTokenDirectory.hs)
- [the upstream transfer fixtures](https://github.com/input-output-hk/wsc-poc/blob/2e815a1c034b33d7e06123fe2422e004d395fd28/src/programmable-tokens-test/test/ProgrammableTokens/Test/ProgrammableLogicGlobal.hs)

## Property data flow

The policy ID is not a host-language constant and is not passed to the
predicate. The UPLC predicate performs this chain itself:

```text
ScriptContext.redeemer
  -> TransferAct.transferProofs[0]
  -> ScriptContext.txInfo.referenceInputs[proof index]
  -> TxInInfo.resolved
  -> TxOut.inlineDatum
  -> DirectorySetNode[0]
  -> programmable currency symbol
```

It then calls the CIP-153 `lookupCoin` builtin for a symbolic token name in
every input and output `Value`, recursively sums those quantities, and looks up
the mint quantity under the same `(currency symbol, token name)`. Input,
output, and reference-input list lengths only bound traversal; they are never
used as token amounts.

The satisfiability query is the negation of the requested relation:

```text
production withdrawal validator succeeds
and 0 < input_qty <= 20
and 0 <= mint_qty <= 20
and 0 <= output_qty <= 40
and inputs <= 2 and outputs <= 2 and reference_inputs <= 3
and input_qty + mint_qty = output_qty
and output_qty > input_qty
```

The real validator runs first in the same UPLC term. Call-by-value sequencing
makes the Boolean violation reachable only on a successful validator path.

## Scope and expected logical result

Two upstream-generated context families are used. Their complete Data shape,
addresses, proofs, reference inputs, directory datum, withdrawals, signatures,
and non-selected assets remain concrete; selected token quantities and the
queried token name are symbolic.

- `positive-mint` starts from the upstream successful transfer with input 1,
  mint 1, and output 2. The negated property is expected to be satisfiable.
  This is a protocol-valid counterexample to the unrestricted statement:
  authorized minting can make output exceed input.
- `no-mint` starts from the upstream successful, ledger-shaped script-owner
  transfer with input 4, mint 0, and output 4. Under the explicit selected-token
  conservation predicate, `output > input` is expected to be unsatisfiable.

This does **not** quantify over every possible `ScriptContext` tree. It proves
or refutes the stated relation only in the fixture-shaped bounded families.
A complete theorem needs a symbolic ledger-valid context generator (including
all assets, credentials, maps, and arbitrary bounded list elements) and a
separate argument that its validity predicate covers every intended context.

## Running

Generate the pinned context fixtures with the upstream Haskell environment,
then run the property compiler from the Plutuss repository root:

```sh
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss positive-mint native

CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss no-mint native
```

`bounded` is an experiment-only mode. It wraps recognized fixed-point heads in
the UPLC identity `force (delay f)`, preserving UPLC behavior while preventing
the new recognizer from selecting them. That provides a comparison against the
old Scheme-side bounded expansion path:

```sh
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss positive-mint bounded
```

Focused smoke commands:

```sh
CHEZSCHEMELIBDIRS=src chez --script example-smt-native-recursion.ss
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib chez --script cip-143-prop/value-smoke.ss
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib chez --script cip-143-prop/predicate-smoke.ss
```

## Native-recursion interpretation

The pinned production artifact contains four direct Plutarch `pfix` shapes.
Three are currently lambda-lifted to native recursive SMT definitions; one
higher-order shape remains on the conservative bounded path. The property adds
its own UPLC recursive input/output/count scans, all discovered automatically.

Native lowering emits each selected recursive body once with
`define-funs-rec`. It still preserves Plutuss's public finite CEK-fuel contract:
generic functions receive decreasing integer fuel and structural list
functions receive `NativeFuel`. This is native SMT recursion for sharing and
solver-controlled unfolding, not an unbounded least-fixpoint or induction
proof.

Z3 unfolds recursive definitions incrementally using iterative deepening and
does not infer induction. Native lowering should therefore reduce compiler
expansion and SMT size for suitable structural recursion, but faster solving is
an empirical result rather than a general guarantee. See the
[Z3 recursive-functions guide](https://microsoft.github.io/z3guide/docs/logic/Recursive%20Functions/).

## Measured result

The concrete measurements for this checkout are recorded after the first
upstream fixture generation in `RESULTS.md`.
