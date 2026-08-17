# Symbolic unrolling, fuel, and proof coverage

The WSC experiment compiles UPLC with the ordinary fuel-bounded symbolic CEK
evaluator. Every lambda, application, force, delay, and fixpoint execution is
symbolically reduced. Completed paths become finite guarded SMT expressions;
a path that exhausts fuel becomes a distinct timeout outcome.

No UPLC function is emitted as `define-fun-rec` or `define-funs-rec`.

## Meaning of solver results

- `sat` means a completed matching execution exists inside the selected fuel
  and Value frontiers. A reported model should still be replayed with the real
  CEK evaluator.
- `unsat` means no completed matching execution exists inside those frontiers.
- `unsat` does not by itself exclude an execution hidden behind a timeout path.

For a negative-space property query, a complete bounded proof therefore needs
two obligations over the same input domain:

```text
Property(F):
  domain(context)
  and validatorAccepts_F(context)
  and counterexample_F(context)

Coverage(F):
  domain(context)
  and evaluation_F(program, context) = Timeout
```

Both must be `unsat`. The runner stages coverage so each phase can be diagnosed
independently:

1. the Ledger/WSC context predicate;
2. the production withdrawal validator under a completed valid context; and
3. the programmable-policy/quantity predicate under completed earlier phases.

Run these obligations with `CIP143_FUEL_DIAGNOSTIC=1`.

## Independent finite controls

Three limits have different meanings and must not be conflated:

1. The UPLC context predicate contains literal cardinality checks for inputs,
   reference inputs, outputs, auxiliary TxInfo/redeemer collections, and Value
   maps. These define the symbolic input domain.
2. CEK fuel limits all symbolic UPLC evaluation, including decoding,
   applications, branching, builtins, and recursive self-application.
3. Value builtin unroll limits bound each compiler-side symbolic CIP-153 map
   traversal. Exhaustion is a timeout, never a successful empty/zero result.

A five-input domain does not imply that validator fuel 100 covers every path
through every five-input context. Coverage must be checked explicitly.

## Current result

At validator/Ledger/counterexample fuel `100/240/100`, outer Value frontier 2,
token frontier 1, and the default five-entry context bounds:

- the main counterexample query is about 524 KB and returns `unsat`;
- the Ledger/WSC context timeout frontier returns `unsat`;
- the production validator timeout frontier remains `sat` at fuel 100 and 120;
- at fuel 130 the larger frontier was not decided in 30 seconds.

Accordingly, the maintained result is **bounded UNSAT with an open production
validator coverage obligation**, not a complete proof.

## Formula growth

Unrolling avoids solver-controlled UPLC recursion, but distinct symbolic paths
grow with fuel. Identity-based DAG rendering shares identical compiler nodes;
it cannot merge recursive instances whose operands differ. The explicit Value
frontiers exist because nested policy/token map expansion grows particularly
quickly.

The fixed SMT prelude still contains recursive definitions for atomic helper
semantics such as byte ordering and validation. These are reviewed library
helpers, not compiled UPLC recursion or generated query-local functions.
