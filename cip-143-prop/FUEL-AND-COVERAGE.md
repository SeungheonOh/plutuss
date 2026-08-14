# Native recursion, CEK fuel, and WSC query coverage

This note records what the native-recursion SMT compiler does and, more
importantly, what a solver result does and does not prove for the compiled WSC
validator.

## Short answer

Native recursion removes repeated SMT syntax for recognized UPLC fixed points,
but it does **not** remove Plutuss's finite CEK semantics. A compiled query can
still produce `Timeout` on a path whose CEK budget is exhausted. Therefore:

- `sat` means Z3 found a successful path within the compiled fuel domain;
- `unsat` means there is no successful path within that fuel domain;
- `unsat` alone does not prove that every in-domain UPLC path was evaluated far
  enough.

Before treating a negative-space `unsat` as a complete theorem for a bounded
transaction domain, run a separate timeout-reachability query and prove that it
is also `unsat`.

## Two independent kinds of bound

The experiment has two unrelated controls:

1. **SMT data-domain bounds.** These describe the symbolic input family, such
   as input/output/reference-input cardinalities and nested `Data` width/depth.
   The recursive Ledger schema uses a literal bound of 20 for each transaction
   list. This value is not derived from CEK fuel.
2. **UPLC CEK fuel.** This limits how far the compiler evaluates the supplied
   UPLC program on symbolic inputs. It covers all CEK work, including decoding,
   branches, applications, builtins, and calls into recognized recursive
   functions.

Setting the SMT list ceiling to 20 does not imply that a query compiled with
CEK fuel 250 evaluates every validator path for every 20-element transaction.

## What native recursive lowering emits

The compiler discovers supported UPLC fixed-point shapes and emits their bodies
once in an SMT-LIB `define-funs-rec` group. Recursive calls refer back to those
definitions instead of copying the body at every call site.

The generated functions still preserve finite execution semantics:

- structurally recursive list functions receive a finite `NativeFuel` value;
- generic recursive functions receive decreasing integer fuel;
- generated calls return `NativeOk`, `NativeError`, or `NativeTimeout`;
- surrounding, non-recursive CEK evaluation still consumes the query's CEK
  budget.

This is why increasing CEK fuel can increase compilation time and formula size
even though the recursive function body itself is emitted only once. More fuel
keeps more surrounding paths alive before they become `Timeout`.

Unsupported compiler input is different from fuel exhaustion. The checked
compiler rejects unsupported syntax or invalid declarations. A supported term
that runs out of fuel remains a valid compiled query with an explicit timeout
outcome.

## Why an under-fuelled `unsat` can be incomplete

`compile-bool-true` asserts that at least one evaluation outcome successfully
returns Boolean `true`. Error and timeout outcomes do not satisfy that
expectation. This is fail-closed for finding successful executions, but it also
means a path that times out is absent from the successful search space.

For the property

```text
validator accepts(context)
and selected_output(context) > selected_input(context)
```

an `unsat` result may mean either:

1. no violating accepted context exists in the input domain; or
2. a relevant context reaches `Timeout` before acceptance or violation is
   established.

The property query alone cannot distinguish these cases.

## Required coverage check

For a chosen symbolic domain `D` and CEK fuel `F`, establish two separate
results:

```text
Coverage(F): D(context) and evaluation_F(program, context) = Timeout
Property(F): D(context) and validator_accepts_F(context)
             and property_violation_F(context)
```

The desired proof sequence is:

1. `Coverage(F)` is `unsat`.
2. `Property(F)` is `unsat`.

Only the pair establishes the bounded theorem. The coverage query must use the
same production UPLC, symbolic declarations, structural assumptions, and fuel
as the property query.

Length observations from one recursive helper are not a replacement for this
check. They certify only that helper's scan depth, not every branch of the WSC
validator.

## Measured fuel calibration

For the two native list scans in the standalone token predicate, the generated
guards gave these observed maximum list lengths:

| CEK fuel | Generated length guard | Maximum covered length |
|---:|---:|---:|
| 250 | `length < 7` | 6 |
| 500 | `length < 17` | 16 |
| 600 | `length < 20` | 19 |
| 625 | `length < 21` | 20 |

These values apply only to the predicate's scans. They do not certify the
production validator. A full CEK-625 WSC compilation was stopped after 5m53s
at about 9.37 GiB RSS before it produced an SMT query, so whole-program
20-element timeout coverage has not been established.

## Why the broad WSC query remains slow

The native recursive definitions are small compared with the final CEK outcome
assertion. Symbolic `Data` decoding creates many success/error alternatives in
non-recursive code before Z3 sees the query.

Measured diagnostics at CEK fuel 250:

| Query representation | SMT-LIB | Compiler/extension | Z3 result |
|---|---:|---:|---:|
| Constraint-based recursive `DataList`, validator only | 82.1 MB | 77.8 s | timeout at 90 s |
| Same formula with schema bounds reduced to 1/2/2 | 82.1 MB | already compiled | timeout at 90 s |
| Constructor-visible lists, lengths independently `0..20` | 49.8 MB | 42.5 s | timeout at 90 s |

Reducing only the schema cardinalities did not help, so the blocker is not Z3
enumerating all `21^3` length triples. It is the large symbolic decoder/outcome
relation that Z3 must simplify before it can construct an accepting model.

Byte-range validation was disabled only for the broad diagnostic queries. This
is a domain over-approximation: `unsat` remains sound for real ByteStrings, but
a `sat` model must be range-checked or replayed.

## Runnable fixture-free shape partition

`ledger-shape-partition` is a fast existential benchmark. It fixes only the
outer Ledger/WSC constructor partition and the cardinalities to one input, two
reference inputs, and two outputs. It does not read a CBOR fixture. Hashes,
credentials, policy IDs, token names, quantities, indices, and other scalar
leaves remain independent SMT values. Byte sequences are checked element by
element and bounded to 64 bytes.

Run production-script acceptance:

```sh
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss \
  ledger-shape-partition native symbolic-token validator-only 250 5
```

Measured result:

```text
recognized native recursion points: 6
native UPLC groups/functions: 1/10
compiler ms: 106
SMT-LIB bytes: 165852
solver ms: 576
status: sat
```

Run the production validator and requested negative-space predicate together:

```sh
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
  chez --script cip-143-prop/run-property.ss \
  ledger-shape-partition native symbolic-token combined 250 5
```

Measured result:

```text
recognized native recursion points: 8
native UPLC groups/functions: 1/16
compiler ms: 112
SMT-LIB bytes: 478080
solver ms: 1505
status: sat
observed_input_qty = 10
observed_mint_qty = 18
observed_output_qty = 28
```

The quantities satisfy selected-asset conservation (`10 + 18 = 28`) and refute
the unrestricted claim `output <= input`. This agrees with the separately
replayed upstream positive-mint context. Positive minting must be excluded or
accounted for if the intended theorem is expected to be `unsat`.

The shape partition is not a proof over all transaction cardinalities up to 20.
It is useful for acceptance synthesis, counterexample discovery, regression,
and profiling. A universal bounded proof would require either a tractable
single upper-bound query or exhaustive shape/cardinality partitions, followed
by the timeout-coverage check above.

## Solver-output optimization

The CIP-143 runner now asks Z3 for only the token name and observed quantities
after a `sat` result. Printing a complete model for hundreds of irrelevant
symbolic leaves was much slower than satisfiability itself. Status is still
checked in a separate strict solver invocation before witness values are
requested.
