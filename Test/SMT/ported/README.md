# Executable Moist SMT compiler regressions

This suite ports the executable compiler checks from `Moist/Test/SMT` to
Scheme. It deliberately does not port Lean proofs. Expected results follow the
production Plutus CEK semantics and official conformance fixtures; where the
older Moist executable disagrees, the ledger behavior is authoritative.

All UPLC fixtures use Plutuss's existing AST. Constants and named programs are
constructed through `(plutuss dsl)`, while generated parameter variables use
the SMT compiler's one-based de Bruijn API. Every solver test goes through the
checked compiler artifact unless a test is explicitly auditing the open
renderer or strict process boundary.

## Coverage map

| Scheme test | Primary Lean executable source | Coverage |
| --- | --- | --- |
| `builtin-policy.ss` | `SupportedQueries.lean`, `CheckedCompiler.lean` | Exact 101-builtin ledger; all 71 supported builtins accepted by every endpoint; all 30 unsupported builtins rejected, including nested uses; no unsupported callable prelude heads. |
| `ground-builtins-z3.ss` | `BasicBuiltinDifferential.lean`, `GroundBuiltinBoundary.lean`, `Utf8Boundary.lean` | One saturated closed success for each of 65 builtins, 12 domain/type errors, exact static residuals, expected/wrong/error Z3 observations, and literal/symbolic negative `Data.Constr` tags. |
| `symbolic-builtins-z3.ss` | `BasicBuiltinDifferential.lean` | One declaration-backed saturated symbolic case for each of 65 builtins; expected result is SAT and mutually exclusive value/error queries are UNSAT. |
| `recursive-const-identity.ss` | adversarial exact-`Const` review | Canonical generic/specialized Data-list interoperability, empty-list element checks in `WriteBits`, generic pair-data acceptance by `MapData`, mismatched `mkCons` rejection, and BuiltinType preservation across symbolic joins. |
| `checked-boundary.ss` | `SupportedQueries.lean`, `OutputContract.lean`, `RendererBoundaryQA.lean`, `CheckedCompiler.lean` | Required declaration guards, names, sort/totality checks, command vocabulary, solver suffix, injection attempts, opaque nested values, cyclic host data, and sealed-artifact/input-alias mutation. |
| `prelude-dag-z3.ss` | `PreludeSlicing.lean`, `DagRender.lean` | Demand-slice cardinalities for every dependency family, Z3 family smoke tests, unknown-helper rejection, DAG/reference equivalence, and generated-name collision. |
| `query-assertions-z3.ss` | `UplcAssertions.lean`, `UplcAssertionsZ3.lean` | General success/value/error observations, timeout separation, assertion-only and target bundles, source-rooted apply/consume plans, result predicates, named DSL parameter assertions, and cyclic target rejection. |
| `solver-strict.ss` | `SolverBoundary.lean`, `SolverStrategy.lean` | Real SAT/UNSAT, nonzero exit, diagnostics, multiple statuses, UNKNOWN, missing/multiple/error models, balanced model scanning, opaque-artifact enforcement, and 256-child process-status stress. |
| `solver-api-order.ss` | adversarial facade review | Compiler/solver reverse import order, named-query normalization, and the explicit checked-only solve boundary. |
| `general-observations-z3.ss` | `ResultKinds.lean` and conservative unresolved-frontier review | Positive/literal-complement observations for every first-order result kind, higher-order and nested-higher-order rejection, explicit unresolved behavior distinct from CEK error, aggregate exclusion of the legacy timeout compiler, and CEK-error preservation at a dynamic constructor-field unfolding frontier. |

The current ported suite contains 1,997 assertions. Ground and symbolic builtin tests
pin the original 65 supported builtins independently; the CIP-153 Value builtins
are covered by the compiler's structural Value checks and experiment smoke. The
symbolic suite cannot pass by taking
the closed static fast path because the replaced literal survives as a named
SMT declaration in every rendered query.

## Running against a compiler checkout

From this repository root:

```sh
PLUTUSS_SMT_COMPILER_SOURCE=/home/sho/io/plutuss/src \
  Test/SMT/ported/run.sh
```

`PLUTUSS_SMT_COMPILER_SOURCE` is useful when this test branch lives in an
independent worktree while compiler development continues elsewhere. If it is
omitted, the runner uses this checkout's `src`. Chez can be overridden with
`CHEZ=/path/to/chez`. On Linux, Chez and every Z3 child are pinned to cores
0-7; each Z3 process also has a 30-second hard timeout.
