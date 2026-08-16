# Reading the emitted unrolled WSC acceptance query

Generate the current exact query from the repository root:

```sh
CIP143_SMT_OUT=cip-143-prop/smt-artifacts/wsc-exists-unrolled-f60.smt2 \
  CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-exists-context.ss 60 compile-only
```

Generated `.smt2` files are ignored. The command emits the complete one-process
query, including `check-sat`/`get-model` control. Run it with:

```sh
z3 -T:90 -smt2 cip-143-prop/smt-artifacts/wsc-exists-unrolled-f60.smt2
```

## Exact formula

```text
exists context : Data.
  programmableLogicGlobal(protocolParamsCS, context) succeeds
```

There is one arbitrary SMT `Data` declaration. No fixture, externally assembled
ScriptContext, Ledger/WSC shape condition, collection bound, depth/width bound,
generic `data_valid`, or byte-range assertion is present. The production UPLC
itself decides which shape it accepts.

## Current shape

At fuel 60 the query is 6,659 bytes. It contains:

- the base `Data`/`DataList`/`DataPairList` and CEK value datatypes;
- exactly one SMT constant declaration: the arbitrary `Data` context;
- one DAG-rendered success assertion; and
- one solver query followed by `get-model`.

There are no `$rec$` functions, no closure dispatchers, and no
`NativeRecResult` or `NativeFuel` datatype, and this fuel-60 query has no
`define-fun-rec`/`define-funs-rec` command at all. UPLC fixpoints and the one
reachable symbolic `dropList` operation have already been fuel-unrolled into
the assertion.

## Size analysis

The acceptance assertion is small at the first useful frontier. The first
observed accepting model appears at fuel 54; fuel 60 leaves a small margin.
Increasing fuel keeps additional recursive paths alive and grows the assertion
quickly:

| Fuel | SMT-LIB bytes |
|---:|---:|
| 54 | 5,424 |
| 60 | 6,659 |
| 75 | 30,240 |
| 125 | 216,090 |
| 150 | 540,918 |
| 175 | 1,768,040 |

Exact whole-expression CSE is already largely exhausted in the larger files.
Most repetition is parameterized branch/Value structure with different
operands, so textual deduplication cannot remove it safely. The primary control
for this existential is the smallest fuel that reaches a CEK-replayable
accepting path.

At fuel 60 the DAG has 104 bindings and no duplicate whole right-hand side.
The remaining repeated templates are list selectors on different tails, which
are the actual unrolled decoder/drop path rather than missed exact sharing.

Replay a returned model through the real evaluator with:

```sh
z3 -T:90 -smt2 cip-143-prop/smt-artifacts/wsc-exists-unrolled-f60.smt2 \
  | CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
    chez --script cip-143-prop/validate-z3-data-model.ss
```
