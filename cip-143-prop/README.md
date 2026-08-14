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
and 0 <= inputs_length <= MAX_LENGTH
and 0 <= outputs_length <= MAX_LENGTH
and 0 <= reference_inputs_length <= MAX_LENGTH
and 0 <= datums_length <= MAX_LENGTH
and input_qty + mint_qty = output_qty
and output_qty > input_qty
```

`MAX_LENGTH` defaults to 20. These are upper bounds only: Z3 chooses each
actual length independently anywhere in the range, including zero, and every
collection element remains arbitrary `Data`.

The combined UPLC term uses an equivalent lazy counterexample ordering:
if the violation is true, run the real validator and return true only when it
succeeds; otherwise return false. For a query whose expected result is true,
this has exactly the same satisfying assignments as evaluating the validator
first and then the violation. It lets the compiler discard the validator's
decoder paths when the negative predicate is already contradictory.

## Fixture-free universal query

`symbolic-context` does not read either CBOR fixture. It constructs only the
type-mandated outer Plutus V3
`ScriptContext`/`TxInfo`/`TransferAct`/`Rewarding` constructor shell. It declares
22 independent SMT components for the lists, maps, integers, byte strings, and
opaque `Data` fields. The input, output, reference-input, proof, mint,
withdrawal, datum, redeemer, vote, certificate, and proposal collections are
recursive SMT datatypes with arbitrary elements.

Four additional symbolic integers describe the collection lengths relevant to
this experiment. They are constrained as follows (with analogous equations for
outputs and reference inputs):

```text
tx_inputs_length = dlist_length(tx_inputs)
0 <= tx_inputs_length <= MAX_LENGTH

tx_datums_length = dplist_length(tx_datums)
0 <= tx_datums_length <= MAX_LENGTH
```

Thus the main query has 28 declarations: 22 context components, four symbolic
length aliases, the schema-shaped context value, and the symbolic token name.
It does not allocate 20 slots and does not require any collection to contain
exactly 20 elements.

The universal implication is checked by asking Z3 for its counterexample:

```text
exists context, token_name.
  schema_context(context)
  and production_validator(context) succeeds
  and loose_ledger_bounds_and_selected_asset_conservation(context, token_name)
  and selected_output_quantity
        > selected_input_quantity
```

Consequently, `unsat` proves the requested implication over this bounded loose
validity domain; `sat` refutes it and provides a candidate model. This is an
existential counterexample query rather than an explicit SMT `forall`, which is
logically equivalent and generally easier for Z3.

The loose validity predicate currently covers recursive-list bounds and
conservation of the selected programmable asset. It does not yet encode the
complete Cardano ledger transition rules or conservation of every other asset.
Malformed inner values remain possible SMT inputs, but cannot witness the
query unless the real production validator successfully decodes and accepts
them.

Applying a case alternative to a dynamically modeled constructor has a
separate conservative 32-field frontier. Crossing it produces a compiler
timeout outcome, never success. Every well-formed ledger constructor used by
this schema is below that frontier (the largest fixed shell here is the
16-field `TxInfo`).

### Ledger-shaped variable-cardinality diagnostic

`ledger-symbolic-context` enforces the Plutus Ledger API envelope by
construction while leaving datum payloads arbitrary. Inputs and reference
inputs are `TxInInfo`; their resolved values and every output are `TxOut`
values with correctly encoded `TxOutRef`, `Address`, `Credential`, `Value`,
`OutputDatum`, and optional reference-script fields. TxOut values contain the
mandatory leading Ada entry followed by a symbolic non-Ada asset; mint values
contain the symbolic non-Ada entry without Ada. `TxInfo` also uses correctly
encoded withdrawals, signatories, validity interval, datum-map entries,
transaction ID, governance empties, and optional treasury fields.

The input, reference-input, output, and datum-map cardinalities are four
independent SMT integers. Each collection is an actual prefix list/map whose
length is selected from zero through five; no collection is required to have
five elements. The command-line `MAX_LENGTH` remains an optional lower ceiling
for diagnostics (for example, `2` lowers all four caps to two). Currency
symbols, token names, quantities, hashes, indexes, credentials, inline datum
payloads, and the queried token name remain symbolic.

Every opaque datum payload is arbitrary `Data`, including ordinary input and
output inline datums, reference-input inline datums, datum-map values, and the
elements of the four `TransferAct` proof lists. These values are not forced to
decode as `ProgrammableLogicGlobalParams`, `DirectorySetNode`, integer proofs,
or `MintProof`; the production UPLC performs those checks. Their only recursive
restrictions are:

```text
maximum nested Data container depth = 2
maximum length of each datum-internal List or Map = 5
```

List spine cells do not consume `Data` depth. Consequently both real WSC datum
layouts remain representable: `ProgrammableLogicGlobalParams` has four fields
and `DirectorySetNode` has five. Transaction-level inputs, outputs, reference
inputs, and datum-map cardinalities have their separate five-element cap; the
datum-internal width-five rule is enforced independently.

This mode uses the transfer-relevant Ledger constructor variants rather than
enumerating every constructor of every Ledger sum type, so it remains a
diagnostic subdomain and cannot establish a universal `unsat` result by itself.
It tests whether finite generic `Data` alone gives Z3 enough information to
synthesize the WSC decoder path.

The depth/width experiment isolates constructor synthesis through the WSC
reference datum/proof chain as the remaining solver bottleneck: finite depth
and width limit model size but do not tell Z3 which constructors the production
decoder must select. With CEK fuel 250 and Z3's 90-second limit, the current
depth-two/five-element configuration produced these results:

```text
predicate only:  494,096 bytes SMT-LIB; Z3 timed out after 90.09 s
full validator:  60.01 s compile; 82,227,497 bytes SMT-LIB;
                 Z3 timed out after 90.55 s; 3.27 GB peak RSS
```

Thus these smaller bounds still produce neither `sat` nor `unsat`. The known
positive-mint fixture remains a fast `sat` regression, so this is a solver
tractability result, not evidence that the negative space is empty.

### Legacy fixed-shape diagnostic

`symbolic-witness` is an executable intermediate experiment. It reads no CBOR
fixture and retains no concrete transaction leaf values. It fixes the
constructor tags and collection cardinalities to one ledger/protocol-shaped
transfer family, then declares all 67 integer and byte-string leaves plus the
queried token name symbolically. Three additional integer aliases expose the
input, output, and mint quantities actually computed by UPLC in Z3's model.

This mode is retained only as a compiler diagnostic. It is not the
`symbolic-context` domain requested here and cannot establish the universal
result.

## Fixture regressions and expected logical result

Two upstream-generated context families are used. Their complete Data shape,
addresses, proofs, reference inputs, directory datum, withdrawals, signatures,
and non-selected assets remain concrete; selected token quantities and the
queried token name are symbolic.

- `positive-mint` starts from the upstream successful transfer with input 1,
  mint 1, and output 2. It is a protocol-valid counterexample to the
  unrestricted `output <= input` statement, so the negative query is expected
  to be satisfiable.
- `no-mint` starts from the upstream successful, ledger-shaped script-owner
  transfer with input 4, mint 0, and output 4. Under selected-asset
  conservation, its negative query is expected to be unsatisfiable.

These fixture cases are retained as fast regressions. They are not used by the
`symbolic-context` query.

## Running

Run the property compiler from the Plutuss repository root. The first three
commands need the production script artifact but do not read a context
fixture; only the later regression commands require generated fixtures.

```sh
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss \
  symbolic-context native symbolic-token combined 250 20

CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss \
  ledger-symbolic-context native symbolic-token combined 250 20

CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss \
  symbolic-witness native symbolic-token combined 250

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

The fifth argument overrides the CEK fuel (the default is `100000`). The sixth
sets the inclusive collection-length upper bound (the default is `20`):

```sh
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss \
  symbolic-context native symbolic-token combined 250 20
```

Fuel is semantic scope, not merely a performance setting. A result at a lower
fuel proves only the fuel-bounded query. The `scope` argument may be
`combined`, `validator-only`, or `predicate-only` for bottleneck isolation;
their `*-compile-only` variants stop before invoking Z3.

Focused smoke commands:

```sh
CHEZSCHEMELIBDIRS=src chez --script example-smt-native-recursion.ss
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib chez --script cip-143-prop/value-smoke.ss
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib chez --script cip-143-prop/predicate-smoke.ss
```

## Native-recursion interpretation

The pinned production artifact contains four direct Plutarch `pfix` shapes.
Nested discovery turns them into six native bindings, including the helper
scans inside an outer fixed point. The property adds its own UPLC recursive
input/output/count scans, all discovered automatically.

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

The requested unrestricted theorem cannot produce `unsat`: authorized positive
minting gives a counterexample. A ground run of the complete production
validator and negative predicate over the pinned upstream positive-mint context
returned:

```text
recognized native recursion points: 11
compiler ms: 49
native UPLC groups/functions: 1/25
SMT-LIB bytes: 363514
solver ms: 60
status: sat
```

The actual selected quantities are input 1, mint 1, and output 2. They satisfy
selected-asset conservation (`1 + 1 = 2`), the full production withdrawal
validator, and the searched violation (`2 > 1`). A second run that kept those
three quantities and the token name symbolic also returned `sat`, with one
model choosing input 12, mint 9, and output 21.

The positive-mint context's collection lengths are all within the fixture-free
query's `0..20` bounds, so enlarging the domain to arbitrary symbolic
collections cannot turn this satisfiable subset into an `unsat` universal
proof. The exact arbitrary-context combined query did compile all 11 recursion
points to 25 native functions, but its non-recursive symbolic decoder produced
89,348,937 bytes of SMT-LIB in 64.294 seconds. The overall run hit its
120-second cap during Z3 solving at about 4.37 GB RSS. That timeout does not
affect the concrete counterexample or make the universal property plausible.

Enforcing only the Plutus Ledger API structure did not make Z3 tractable. The
`ledger-symbolic-context` run with maximum length 2—the smallest bound that
contains the known one-input/two-output/two-reference-input witness—produced
82,122,081 bytes of SMT-LIB in 53.983 seconds. Z3 returned no status after its
90.622-second limit and the run reached about 4.70 GB RSS. With the requested
maximum length 20, compilation took 61.603 seconds, produced 82,547,126 bytes,
and Z3 again returned no status after 90.594 seconds at about 3.90 GB RSS.

The typed-Ledger predicate without the production validator was only 398,861
bytes, but it also returned no status after 90.098 seconds. That predicate
already performs the WSC-specific chain from `TransferAct` proof index through
the selected reference input and raw inline `DirectorySetNode` datum to its
currency symbol. The measurement therefore isolates the next solver barrier:
Ledger structure alone is insufficient; the remaining WSC datum and proof
schemas must be represented structurally to avoid asking Z3 to synthesize them
from arbitrary `Data`.

For comparison, the ground no-mint context (input 4, mint 0, output 4) returned
`unsat` in 28 ms of solver time.

The different statement `input_qty + mint_qty >= output_qty` is immediately
implied by the experiment's selected-asset conservation assumption, but it is
not the requested UTxO-input-versus-output property. Likewise, adding
`mint_qty = 0` would make the requested inequality follow from conservation;
that would be a valid narrower theorem, not a proof of the unrestricted one.
