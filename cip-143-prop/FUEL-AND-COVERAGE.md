# Symbolic unrolling, CEK fuel, and WSC query coverage

This note records what a solver result does and does not establish for a WSC
query compiled by the fuel-bounded symbolic evaluator.

## Short answer

UPLC recursion is not emitted as native SMT recursion. The compiler executes
fixpoint combinators with the ordinary symbolic CEK evaluator and unrolls every
completed path into a finite guarded SMT expression. When fuel runs out, that
path becomes a timeout outcome.

- `sat` means Z3 found a completed matching path inside the selected fuel
  frontier. The witness should still be replayed with the real CEK evaluator.
- `unsat` means no completed matching path exists inside that frontier.
- `unsat` alone does not prove that a matching execution cannot exist beyond
  the frontier.

Before treating a negative-space `unsat` as a theorem for a bounded transaction
domain, compile a separate timeout-reachability query over the same domain and
show that it is also `unsat`.

## Independent bounds

Three controls must not be conflated:

1. **Input-domain bounds** describe the symbolic data family, such as maximum
   transaction-list cardinality or nested `Data` depth and width.
2. **CEK fuel** limits symbolic evaluation of all UPLC work: decoding,
   applications, branches, builtins, and recursive self-application.
3. **Value builtin unroll limit** bounds each symbolic CIP-153 sorted-map
   traversal. It defaults to 20 and is independent of transaction-list bounds.
   Exhaustion is a timeout outcome, not an empty map, zero quantity, or builtin
   error.

A list ceiling of 20 does not imply that a particular CEK fuel evaluates every
validator path for every 20-element transaction.

## Why bounded `unsat` can be incomplete

`compile-succeeds` asserts that at least one evaluation outcome completes
successfully. Error and timeout outcomes do not satisfy that expectation. This
is fail-closed for witness search, but a timeout path is absent from the
successful search space.

For a negative-space query such as

```text
validator accepts(context)
and selected_output(context) > selected_input(context)
```

an `unsat` result can mean either that no violating accepted context exists in
the domain, or that a relevant path timed out before the compiler established
acceptance and the violation.

For symbolic domain `D` and fuel `F`, the bounded proof obligation is therefore
the pair:

```text
Coverage(F): D(context) and evaluation_F(program, context) = Timeout
Property(F): D(context) and validator_accepts_F(context)
             and property_violation_F(context)
```

Both queries must be `unsat`, with identical program, declarations, structural
assumptions, CEK fuel, and Value unroll limit. When assertions are staged, the
frontier check is staged too: check context timeout first, validator timeout
under a completed valid context second, and property timeout under completed
context/validator assertions third.

## Current existential calibration

The no-fixture acceptance runner asks only:

```text
exists context : Data.
  programmableLogicGlobal(protocolParamsCS, context) succeeds
```

The input is one arbitrary SMT `Data`; there is no SMT-side ScriptContext shape,
size, or byte-range assertion. The production UPLC performs whatever decoding
is required for its accepting path.

Measured on the current unrolled compiler:

| CEK fuel | SMT-LIB | Z3 status | Interpretation |
|---:|---:|---:|---|
| 53 | 1,243 bytes | `unsat` | No accepting path completes this early. |
| 54 | 5,424 bytes | `sat` | First observed completed accepting path. |
| 60 | 6,659 bytes | `sat` | Default acceptance benchmark. |
| 75 | 30,240 bytes | `sat` | More paths than acceptance synthesis needs. |
| 125 | 216,090 bytes | `sat` in about 6.9 s | Much deeper than acceptance synthesis needs. |
| 150 | 540,918 bytes | timeout at 30 s | Sharp solver-cost increase. |
| 175 | 1,768,040 bytes | not needed | Formula growth dominates this existential. |

At fuel 60, compilation took about 2 ms and the single Z3 process returned a
model in about 10 ms. `validate-z3-data-model.ss` recovered that `Data` value
and the real CEK evaluator returned `unit`, confirming that it is an actual
passing context rather than an SMT-only artifact.

These measurements calibrate existential acceptance only. The complete
programmable-token negative-space predicate can require deeper scans and must
choose fuel from its own replay and timeout-coverage results.

## Formula growth and prelude selection

Unrolling avoids solver-controlled UPLC recursion but duplicates distinct
recursive paths as fuel increases. Identity-based DAG rendering shares exact
compiler expression nodes; it cannot merge parameterized instances whose
operands differ.

Prelude demand analysis now visits each shared expression once. The previous
100,000-visit fallback could emit every helper family after repeatedly visiting
the same DAG nodes. It also seeds demand from declaration sorts, so a statically
false query with a `Data` declaration still includes the required datatype.

The reachable symbolic `dropList` is unrolled directly. Its counter remains one
SMT term compared with successive literal offsets, rather than a chain of
symbolic subtractions. ByteString and String literals use flat n-ary sequence
concatenations instead of nested binary prefixes.

The emitted prelude may contain `define-fun-rec` helpers for unrelated atomic
builtin semantics such as ByteString ordering. CIP-153 Value validation,
lookup, union, containment, and insertion are now finite compiler expansions;
the generated WSC queries contain no recursive `value_*` definitions or calls.

## Value-unrolling experiment

The full one-`Data` coverage query was measured at validator/context/property
fuel `100/160/90`:

| Value frontier | SMT-LIB | Compile | Z3 result (20 s) | Interpretation |
|---:|---:|---:|---|---|
| 1 | 776,597 bytes | 0.43 s | `unsat` in 0.8 s | Not a proof: context frontier is `sat`. |
| 2 | 1,191,553 bytes | 0.74 s | timeout | Context frontier is still `sat`. |
| 5 | 3,774,808 bytes | 2.13 s | timeout | Larger finite Value coverage, solver undecided. |
| 20 | 44,281,687 bytes | 47.0 s | timeout | Direct nested-map expansion is too large. |

At frontier 1, the separate context-timeout query is 533,701 bytes and returns
`sat` with positive Boolean phase selection. The WSC runner consequently prints
`INCONCLUSIVE -- a context check can reach the fuel frontier` instead of
misreporting the fast main-query `unsat` as a theorem.
