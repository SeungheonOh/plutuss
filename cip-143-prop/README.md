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
the mint quantity under the same `(currency symbol, token name)`. Collection
lengths are never used as token amounts. In `ledger-symbolic-context`, the
three transaction collections have no explicit cardinality constraint; their
observable traversal remains limited by the compiler's CEK-fuel semantics.

The satisfiability query is the negation of the requested relation:

```text
production withdrawal validator succeeds
and 0 < input_qty <= 20
and 0 <= mint_qty <= 20
and 0 <= output_qty <= 40
and input_qty + mint_qty = output_qty
and output_qty > input_qty
```

The legacy `symbolic-context` mode adds explicit `MAX_LENGTH` constraints. The
Ledger-shaped mode does not add them for inputs, outputs, or reference inputs.

The combined UPLC term uses an equivalent lazy counterexample ordering:
if the violation is true, run the real validator and return true only when it
succeeds; otherwise return false. For a query whose expected result is true,
this has exactly the same satisfying assignments as evaluating the validator
first and then the violation. It lets the compiler discard the validator's
decoder paths when the negative predicate is already contradictory.

## Legacy arbitrary fixture-free query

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

Consequently, `unsat` proves the requested implication over the selected loose
validity domain; `sat` refutes it and provides a candidate model. This is an
existential counterexample query rather than an explicit SMT `forall`, which is
logically equivalent and generally easier for Z3.

The loose validity predicate covers conservation of the selected programmable
asset and, only in legacy mode, explicit recursive-list bounds. It does not encode the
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

`ledger-symbolic-context` declares inputs, reference inputs, and outputs as
three recursive SMT `DataList` values with no length aliases or numeric length
assertions. Native SMT predicates recursively constrain every element to the
same transfer-relevant Plutus V3 envelope used by the earlier fixed-prefix
experiment: `TxInInfo`, resolved `TxOut`, `TxOutRef`, `Address`, `Credential`,
`Value`, inline `OutputDatum`, and no reference script. TxOut values contain a
leading Ada entry followed by one symbolic non-Ada asset; mint contains one
symbolic non-Ada entry without Ada.

Each UTxO inline-datum payload starts as symbolic SMT `Data`, but its domain is
constrained entirely in SMT to this union:

```text
ProgrammableLogicGlobalParams
  = List [Bytes, Credential, Credential, Credential]

DirectorySetNode
  = List [Bytes, Bytes, Credential, Credential, Bytes]

UnrelatedDatum
  = I 42
```

This shape enforcement is not implemented as a UPLC context builder or UPLC
pre-checker. The production UPLC receives the symbolic context directly and
performs its normal decoding. The extra recursive functions belong to the SMT
prelude and therefore do not alter the UPLC program being analyzed.

The auxiliary transaction datum map and the four `TransferAct` proof lists
remain bounded arbitrary `Data` with nested-container depth two and internal
list/map width five. In this mode, `MAX_LENGTH` affects only the auxiliary datum
map (capped at five); it does not bound inputs, outputs, or reference inputs.

This mode uses the transfer-relevant Ledger constructor variants rather than
enumerating every constructor of every Ledger sum type, so it remains a
diagnostic subdomain and cannot establish a universal `unsat` result by itself.
It tests the production validator over unbounded transaction-list cardinality
while excluding unrelated malformed Ledger envelopes. A full compile at CEK
fuel 250 currently produces:

```text
recognized UPLC recursion points: 8
native recursive UPLC functions: 16
compile time: 54.44 s
SMT-LIB: 79,998,641 bytes
Z3: timed out after 90.56 s without sat/unsat
peak process RSS: approximately 3.68 GiB
```

The schema change therefore compiles and removes the explicit collection caps,
but it does not yet make the complete negative-space query tractable for Z3.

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

The fifth argument overrides the CEK fuel (the default is `100000`). In legacy
`symbolic-context`, the sixth sets the inclusive collection-length upper bound.
In `ledger-symbolic-context`, it only lowers the auxiliary datum-map cap; the
three transaction lists remain unbounded:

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
scans inside an outer fixed point. The property adds its own recursive
input/output quantity scans, all discovered automatically. It emits no
input/output/reference-input length scans in the Ledger-shaped mode.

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
