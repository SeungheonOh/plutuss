# CIP-143 programmable-token quantity experiment

This directory exercises the production `programmableLogicGlobal` UPLC from
`input-output-hk/wsc-poc` through Plutuss's SMT compiler. It is a feasibility
experiment, not a full CIP-143 proof or a replacement for ledger validation.

See [FUEL-AND-COVERAGE.md](FUEL-AND-COVERAGE.md) for the precise meaning of
CEK fuel, symbolic unrolling, timeout outcomes, and the additional coverage
query required before treating a bounded `unsat` as a complete proof.
See [SMT-SIZE-AUDIT.md](SMT-SIZE-AUDIT.md) for a measured breakdown of the
explicit-asset query, the removed duplication, and the remaining solver cost.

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
three transaction collections are independently capped at 20 cells by static
SMT schema fuel. This bound is independent of CEK-fuel semantics.

## Explicit-asset withdrawal-validator query

`run-explicit-asset-property.ss` declares one arbitrary `Data` context plus
symbolic `policyId` and `tokenName`. It executes only the production
`programmableLogicGlobal` withdrawal-zero validator. No other transaction
script is loaded or run.

The default UPLC context predicate caps inputs, reference inputs, and outputs
at five cells each. It also caps the auxiliary TxInfo/redeemer collections at
five, and aligns individual Value-map cardinalities with the configured Value
builtin frontiers (two policies and one token name per policy in the command
below). These are literal, host-unrolled UPLC `at most` checks, not CEK-fuel
aliases. Override the primary ceilings with `CIP143_MAX_INPUTS`,
`CIP143_MAX_REFERENCE_INPUTS`, and `CIP143_MAX_OUTPUTS`, and the shared
auxiliary ceiling with `CIP143_MAX_AUXILIARY_COLLECTION_SIZE`.

The UPLC predicate mirrors production's transfer- and mint-proof walks in
lockstep and requires coherent membership for every occurrence of the selected
policy. This rejects contradictory reference-input sets that are structurally
well formed but cannot represent one reachable linked-list state. It then asks
for the counterexample `inputAtBase + signedMint > outputAtBase`.

The default solver query uses a guarded, sound over-approximation of the finite
ByteString observations. On Z3 4.13.3 it returns `unsat` in about 24 seconds at
validator/ledger/property fuel `100/240/100` and Value frontier `2 x 1`:

```sh
CIP143_VALUE_TOKEN_UNROLL_LIMIT=1 \
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
chez --script cip-143-prop/run-explicit-asset-property.ss \
  100 60 240 100 80 100 2
```

`CIP143_ACCEPTANCE_ONLY=1` finds an SMT non-vacuity candidate. Concrete CEK
replay also confirms the domain is nonempty after repairing the upstream test
fixture's deliberately empty, non-Ledger output Value with an Ada-only Value;
the bounded UPLC domain returns true and the production script still succeeds.
`CIP143_FUEL_DIAGNOSTIC=1` now proves the Ledger/WSC context-check frontier
`unsat`, but the production-validator frontier remains `sat` at validator fuel
100. The property result is therefore still bounded/incomplete, now because of
production execution coverage rather than unbounded transaction collections.
See `SMT-SIZE-AUDIT.md` for the exact obligation, assumptions, abstraction
argument, sizes, timings, and remaining coverage limitation.

## One-Data, UPLC-owned domain experiment

`run-uplc-property.ss` is the closest implementation of the requested query.
SMT receives exactly one declaration:

```text
script_context : Data
```

The runner removes the checked compiler's generic `data_valid` declaration
guard before invoking Z3. It does not construct a ScriptContext, declare a
token name, or assert a Ledger/WSC shape in SMT. The single UPLC wrapper does
all three relevant jobs:

1. validate the WSC-relevant Plutus V3 ScriptContext structure;
2. search for a programmable asset with `input + mint < output`; and
3. run the pinned production `programmableLogicGlobal` validator.

Thus the actual negative-space formula is:

```text
exists x : Data.
  uplcContextValid(x)
  and uplcProgrammableBalanceViolation(x)
  and programmableLogicGlobal(protocolParamsCS, x) succeeds
```

The context predicate checks the exact `ScriptContext`, 16-field `TxInfo`,
`TransferAct`, and rewarding-purpose shells. It recursively checks every
input, reference input, output, withdrawal, signatory, and WSC proof; validates
canonical CIP-153 Values (including nonnegative TxOut values); and restricts
inline UTxO datums to WSC global parameters, WSC directory nodes, or the
unrelated datum `I 42`. Governance fields unused by this validator retain only
their outer Ledger container tag. That is a deliberate over-approximation:
all real contexts in the targeted transfer domain remain included, while a
`sat` result still requires replay/validation of the unused fields.

No external token-name symbol is needed. UPLC walks every `TransferAct`
directory proof, extracts the authenticated directory node's currency symbol,
then walks every positive output token entry under that policy. For each token
name it recursively totals all input, mint, and output quantities. Scanning
output candidates is complete for the requested violation because a canonical
TxOut value contains only positive nonzero quantities; `output > input + mint`
therefore implies that the token name occurs in an output.

Run the primary monolithic query with:

```sh
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-uplc-property.ss 250 300 monolithic
```

The first argument is CEK compiler fuel and the second is Z3's timeout in
seconds. `split` is retained as a diagnostic third argument; it compiles the
same three UPLC observations independently in one SMT query, but duplicates
substantial outcome syntax. Arguments four and five independently select the
context and property fuels. Argument six selects the symbolic CIP-153 Value
map unroll limit (default 20).

For the exact counterexample layout plus explicit fuel classification:

```sh
CIP143_FUEL_DIAGNOSTIC=1 \
  CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-uplc-property.ss \
  100 20 coverage 160 90 1
```

The ordinary query and timeout-frontier query are distinct solver questions.
`UNSAT` for the former is reported as a proof only if every relevant frontier
query is also `UNSAT`; a satisfiable frontier is reported as `INCONCLUSIVE`.

## Symbolically unrolled backend

The production compiler sends every UPLC lambda, delay, force, application,
and fixpoint combinator through the ordinary fuel-bounded symbolic CEK
evaluator. It emits no `$rec$` functions and no
`NativeRecResult`/`NativeFuel` datatype. UPLC recursion is expanded into
guarded SMT expressions and shared by the DAG renderer.

Symbolic CIP-153 Value builtins follow the same finite policy. Their canonical
map validation, lookup, union, containment, and insertion are unrolled by the
compiler and emit explicit timeout paths. Generated WSC SMT contains no
recursive `value_*` helper. The Value frontier is deliberately separate from
CEK fuel because direct nested-map expansion grows quickly.

Prelude demand analysis is sharing-aware. Previously, revisiting the same DAG
nodes exhausted a 100,000-visit fallback and pulled every helper family into a
query, including unrelated UTF-8, advanced-byte, bounded-Data, and native
recursion support. The current scan visits each expression node once and seeds
demand from declaration sorts.

### Pure existential validator acceptance

The `validator` layout isolates the requested satisfiable benchmark:

```text
exists context : Data.
  programmableLogicGlobal(protocolParamsCS, context) succeeds
```

`run-exists-context.ss` declares only an arbitrary `context`, adds no fixture or
ScriptContext/WSC shape condition, executes one `check-sat`, and requests the
same `Data` model in that Z3 process. At fuel 60 the unrolled query is 6,659
bytes, compiles in about 2 ms, and returns `sat` in about 10 ms on the
development machine. The recovered model replays to `unit` in the real CEK
evaluator. The first accepting frontier currently appears at fuel 54 (5,424
bytes); fuel 53 is `unsat` only because no accepting path completes within that
smaller frontier.

This acceptance result does not prove the programmable-token property. That
requires the larger negative-space UPLC predicate and a separate demonstration
that no relevant path remains in the timeout frontier.

The satisfiability query is the negation of the requested relation:

```text
production withdrawal validator succeeds
and 0 < input_qty <= 20
and 0 <= mint_qty <= 20
and 0 <= output_qty <= 40
and inputs_length <= 20
and outputs_length <= 20
and reference_inputs_length <= 20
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
three recursive SMT `DataList` values. Native SMT predicates receive a static
fuel of 20, reject non-empty tails at exhaustion, and constrain every element to the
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
performs its normal decoding. All Ledger/WSC definitions live under this
directory in `lib/cip143/ledger-smt-schema-forms.ss`; none are part of the
Plutuss compiler or its standard prelude. The experiment attaches them to the
compiled SMT script in `lib/cip143/ledger-smt-query.ss`, so they do not alter
the UPLC program being analyzed.

The auxiliary transaction datum map and the four `TransferAct` proof lists
remain bounded arbitrary `Data` with nested-container depth two and internal
list/map width five. Their static bounds are literal SMT arguments and never
derive from CEK fuel. In this mode, `MAX_LENGTH` affects only the auxiliary
datum map (capped at five); the transaction-list ceiling is the fixed SMT value
20. The broad diagnostic disables recursive byte-element guards after checked
compilation because they dominate Z3 preprocessing. This over-approximates the
ByteString domain: `unsat` remains sound, while `sat` requires byte-range
checking or replay.

The compiler checks the inputs as generic bounded declarations and validates
the constructed outer `ScriptContext` compositionally. After compilation, the
CIP-specific structural transformer identifies exactly the input,
reference-input, and output declarations, removes their three generic guards,
and substitutes the stricter 20-step schema guards. Auxiliary declarations
retain their bounded `Data` guards. Consequently the final experiment query has
no duplicate generic `data_valid`, `dlist_valid`, or `bytes_valid` assumptions
traversing the same symbolic values.

This mode uses the transfer-relevant Ledger constructor variants rather than
enumerating every constructor of every Ledger sum type, so it remains a
diagnostic subdomain and cannot establish a universal `unsat` result by itself.
It tests the production validator over transaction lists of up to 20 elements
while excluding unrelated malformed Ledger envelopes. The following numbers
are retained only as historical measurements from the removed native-recursion
backend; they do not describe the current compiler:

```text
recognized UPLC recursion points: 2
native recursive UPLC functions: 6
compile time: 73 ms
SMT-LIB: 347,610 bytes
Z3: sat after 142.108 s
model quantities: input 15, mint 16, output 31
peak process RSS: approximately 220 MiB
```

That model satisfies the loose predicate but does not establish that the
production validator accepts the context. The complete query produced:

```text
recognized UPLC recursion points: 8
native recursive UPLC functions: 16
compile time: 51.256 s
SMT-LIB: 79,994,365 bytes
Z3: no sat/unsat result after 90.536 s
peak process RSS: approximately 3.79 GiB
```

Static validation removes the accidental unbounded traversals, but it does not
by itself make the combined negative-space search tractable.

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

Run the property compiler from the Plutuss repository root. The first five
commands need the production script artifact but do not read a context
fixture; only the later regression commands require generated fixtures.

```sh
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss \
  ledger-shape-partition native symbolic-token validator-only 250 5

CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss \
  ledger-shape-partition native symbolic-token combined 250 5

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
three transaction lists retain their static 20-cell SMT ceiling:

```sh
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss \
  symbolic-context native symbolic-token combined 250 20
```

Fuel is semantic scope, not merely a performance setting. A result at a lower
fuel proves only the fuel-bounded query. The `scope` argument may be
`combined`, `validator-only`, or `predicate-only` for bottleneck isolation;
their `*-compile-only` variants stop before invoking Z3. The runnable
`ledger-shape-partition` case is fixture-free but covers one exact 1/2/2
constructor/cardinality partition. `ledger-shape-upper-bound` keeps the same
constructor family with three independent lengths from zero through 20 in one
formula; its full validator query currently times out. Detailed measurements
and the coverage obligations are in
[FUEL-AND-COVERAGE.md](FUEL-AND-COVERAGE.md).

Focused smoke commands:

```sh
CIP143_SMT_OUT=/tmp/wsc-exists.smt2 \
  CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-exists-context.ss 60
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib chez --script cip-143-prop/value-smoke.ss
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib chez --script cip-143-prop/predicate-smoke.ss
```

## Unrolling interpretation

The pinned artifact contains several Plutarch fixpoints, but production
compilation does not need to recognize their syntax. The symbolic evaluator
executes ordinary self-application and consumes fuel until a branch completes
or reaches the timeout frontier. The emitted query therefore contains no
native UPLC recursive definitions. Higher fuel covers longer executions but
can increase the assertion rapidly: the acceptance query grows from 6.7 KB at
fuel 60 to 540,918 bytes at fuel 150 and 1,768,040 bytes at fuel 175.

## Measured result

The requested unrestricted theorem cannot produce `unsat`: authorized positive
minting gives a counterexample. A ground run of the complete production
validator and negative predicate over the pinned upstream positive-mint context
returns `sat`.

The actual selected quantities are input 1, mint 1, and output 2. They satisfy
selected-asset conservation (`1 + 1 = 2`), the full production withdrawal
validator, and the searched violation (`2 > 1`). A second run that kept those
three quantities and the token name symbolic also returned `sat`, with one
model choosing input 12, mint 9, and output 21.

The positive-mint context's collection lengths are all within the fixture-free
query's earlier `0..20` bounds, so enlarging that domain cannot turn the known
satisfiable subset into an `unsat` universal proof. The full one-Data unrolled
property query still needs a fresh bounded run and timeout-frontier analysis;
the fast existential acceptance result above establishes only that Z3 can now
construct and replay a passing symbolic context.

The fixture-free `ledger-shape-partition` benchmark makes the outer WSC/Ledger
constructor family compiler-visible while keeping scalar leaves symbolic and
checking byte ranges. Production-validator acceptance is `sat` in 576 ms of
solver time. The combined validator/property query is 478,080 bytes and is
`sat` in 1.505 seconds, with one model choosing input 10, mint 18, and output
28. This is a fast counterexample/acceptance benchmark, not coverage of every
cardinality through 20.

For comparison, the ground no-mint context (input 4, mint 0, output 4) returned
`unsat` in 28 ms of solver time.

The different statement `input_qty + mint_qty >= output_qty` is immediately
implied by the experiment's selected-asset conservation assumption, but it is
not the requested UTxO-input-versus-output property. Likewise, adding
`mint_qty = 0` would make the requested inequality follow from conservation;
that would be a valid narrower theorem, not a proof of the unrestricted one.
