# CIP-143 programmable-token quantity experiment

This directory exercises the production `programmableLogicGlobal` UPLC from
`input-output-hk/wsc-poc` through Plutuss's SMT compiler. It is a feasibility
experiment, not a full CIP-143 proof or a replacement for ledger validation.

See [FUEL-AND-COVERAGE.md](FUEL-AND-COVERAGE.md) for the precise meaning of
CEK fuel, native recursive definitions, timeout outcomes, and the additional
coverage query required before treating a bounded `unsat` as a complete proof.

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
substantial outcome syntax.

## Whole-program closure backend

The checked compiler now tries a whole-program backend before its established
syntactic-recursion/bounded fallback. It assigns stable code IDs to normalized
UPLC lambdas and delays, closure-converts free variables into explicit `Val`
arguments, and represents runtime closures with compiler-private negative
constructor tags. A conservative fixed-point analysis follows functions through
applications, builtin control flow, lists, pairs, arrays, and UPLC constructors.
Each distinct finite target set shares one apply/force dispatcher.

Every code body is emitted once. The compiler builds the generated call graph,
partitions it into strongly connected components, and emits dependency-ordered
components: acyclic singleton components use `define-fun`, while cyclic
components use `define-funs-rec`. The existing conservative pfix detector is
retained as an optimization: the 17 proven `pfix`, `pfixInline`, or
`pfixHoisted` instances in this query become direct curried recursive closure
states. Unrecognized higher-order recursion remains valid input to the general
closure dispatcher, so syntactic pfix recognition is not required for
correctness.

Measured primary run at fuel 250 with the exact single-symbol formula above:

```text
ground positive-mint fixture: context valid, property holds, WSC succeeds
ground output=3 mutation: property violation detected
recognized recursion points: context 6, property 6, validator 5 (17 total)
closure-converted source: 351 lambdas, 206 delays, 29 builtins
shared finite dispatchers: 321
native SMT functions / definition groups: 924 / 400
acyclic functions / cyclic SCC functions: 381 / 543 (19 SCCs)
compile time: 3.957 s
SMT-LIB: 2,235,128 bytes
Z3: timeout after 30 s (no sat/unsat result)
Z3 peak RSS: 755,796 KiB
```

The previous syntactic-recursion backend produced 67,475,934 bytes in 49.009
seconds for the same fuel-250 query. Closure conversion therefore confirms the
formula-size and compilation-speed part of the hypothesis: output is about
30.2 times smaller and compilation about 12.4 times faster. It does **not**
confirm that SMT-LIB recursive definitions alone make Z3 prove this property.
Z3's recursive-function support unfolds equations; it does not synthesize the
induction invariant needed for this arbitrary recursive `Data` search.

Two context-insensitive higher-order SCCs still dominate the output: 307
functions / 1,014,495 bytes and 192 functions / 735,764 bytes. A bounded
call-site-cloning experiment was rejected because its overflow context joined
those cycles into one 713-function SCC and increased output to 3,295,832 bytes.
Breaking these SCCs safely requires selective polyvariant specialization or a
Horn-clause/inductive backend, not more textual common-subexpression removal.

### Pure existential validator acceptance

The `validator` layout isolates the requested satisfiable benchmark:

```text
exists context : Data.
  programmableLogicGlobal(protocolParamsCS, context) succeeds
```

It declares only `context`, removes the generic `data_valid` assertion, adds no
fixture or ScriptContext/WSC shape condition, executes one plain `check-sat`,
and requests that same `Data` value in the same Z3 process. At compiler fuel
250 it compiled in 1.70 seconds to 1,128,928 bytes and 538 generated functions,
but both the default solver and a success-biased phase-selection run timed out
after 300 seconds. A four-worker run also timed out after 180 seconds.

This is a model-discovery failure, not evidence that the query is unsatisfiable
or that fuel excludes every success. Compiling the known passing positive-mint
context through the same backend is `sat` at fuel 150 and `unsat` at fuel 149;
the unconstrained one-symbol query nevertheless timed out after 300 seconds at
fuel 150. No symbolic ScriptContext witness was generated.

This implementation therefore demonstrates the requested one-symbol UPLC
integration but does **not** prove the WSC property: the run still did not
return `unsat`. Fuel 250 also retains the coverage limitation documented in
`FUEL-AND-COVERAGE.md`; even a future `unsat` property result needs a matching
timeout-reachability result before it is a complete theorem.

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
while excluding unrelated malformed Ledger envelopes. With CEK fuel 250, the
bounded predicate without the production validator produced:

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

Native lowering emits each selected body once, using `define-fun` for acyclic
components and `define-funs-rec` for actual call-graph cycles. It still
preserves Plutuss's public finite CEK-fuel contract: generic functions receive
decreasing integer fuel and structural list functions receive `NativeFuel`.
This is native SMT recursion for sharing and solver-controlled unfolding, not
an unbounded least-fixpoint or induction proof.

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

The current broad Ledger-domain predicate is 347,715 bytes and finds `sat` in
about 0.31 seconds of solver time after dropping byte guards and requesting only selected
witness values. The production validator itself remains the barrier: its
constraint-based acceptance query is 82.1 MB and timed out after 90 seconds
even when the three schema recursion bounds were reduced to 1/2/2.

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
