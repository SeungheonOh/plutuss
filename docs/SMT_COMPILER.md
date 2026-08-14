# UPLC SMT compiler

The `(plutuss smt compiler)` library compiles a supported UPLC program and an
observation about its result into a checked SMT-LIB query. It is independent of
the refinement-type API: refinement types can build queries on top of it, but
the compiler does not import or depend on refinement types.

The public workflow is:

```text
UPLC DSL term + symbolic declarations + UPLC assertions/query plan
    -> named/de Bruijn normalization
    -> whole-term fixpoint discovery
    -> checked symbolic evaluation
       (native recursive definitions where supported, bounded fallback otherwise)
    -> guarded success/error/unresolved outcomes
    -> observable-result condition
    -> structural SMT command tree
    -> demand-selected structural prelude
    -> DAG-aware SMT-LIB rendering
    -> sealed compiled query
    -> strict Z3 process boundary
```

## Quick start

This complete program asks whether `20 + 22` successfully evaluates to the
integer `42`:

```scheme
(import (chezscheme)
        (plutuss dsl)
        (plutuss smt compiler))

;; This is a Chez parameter. Override it before solving if Z3 is not on PATH
;; or if a different process timeout/core policy is required.
(z3-command "z3 -T:30 -smt2 -in")

(define compiled
  (smt-compile-int-equal
   40
   '()
   (uplc ((builtin addInteger)
          (con integer 20)
          (con integer 22)))
   42))

(unless (compiled-smt-query? compiled)
  (error 'example "the checked compiler rejected the query"))

(define result (solve-compiled-query compiled))
(unless result
  (error 'example "Z3 failed or returned malformed output"))

(display (z3-result-status result))
(newline)
```

It prints `sat`. Run a saved example from the repository root with the source
libraries first on the Chez library path:

```sh
CHEZSCHEMELIBDIRS="$PWD/src${CHEZSCHEMELIBDIRS:+:$CHEZSCHEMELIBDIRS}" \
  chez --script example.ss
```

## What SAT and UNSAT mean

The generated SMT query is existential over the symbolic declarations.

- `sat` means Z3 found a modeled declaration assignment for which every
  declaration assumption, every attached UPLC assertion, and the target
  expectation hold.
- `unsat` means no modeled assignment satisfies that conjunction.
- `unknown` means Z3 did not decide the query.
- Scheme `#f` is not an SMT status. It means normalization or checked
  compilation rejected the input, the Z3 process failed, or the strict output
  parser rejected Z3's response.

The necessary query pattern for a universal property is to compile its
counterexample and independently rule out the conservative unresolved
condition. Those two UNSAT answers are not, by themselves, a universal CEK
theorem: the proof consumer must also have (1) production symbolic-outcome
coverage/path totality for every admitted model and (2) a representation theorem
from every concrete CEK input in its claimed domain to an admissible SMT model.
The refinement layer exposes both as mandatory proof gates. The second theorem
is now proved for the exact primitive/symVal declaration family used by the
refinement API; the first remains fail-closed. Merely asking whether the
validator can return `#t` and receiving `sat` proves only existence.

Fuel bounds symbolic evaluation, but the compiler's legacy `timeout` outcome
tag is broader than exact CEK fuel exhaustion: it also represents deliberately
unsupported operations and conservative structural unfolding frontiers. It is
therefore not a public result expectation. The refinement backend reaches it
through a separate internal diagnostic compile path; a satisfying unresolved
condition is inconclusive and never a CEK result theorem.

The modeled terminal observations are successful CEK values and CEK runtime
error. Unresolved symbolic execution is a separate compiler status.
Execution-budget counters and the `trace` log stream are not query results;
`trace` still enforces its String argument and preserves the returned value.

## UPLC terms and normalization

Use `(plutuss dsl)` to construct ordinary repository UPLC AST values. The
convenience functions whose names start with `smt-` accept closed named DSL
terms and normalize them before invoking the checked compiler:

```scheme
(define identity (uplc (lam x x)))
(define compiled (smt-compile-succeeds 20 '() identity))
```

The normalization API is also public:

| Procedure | Result |
| --- | --- |
| `(smt-normalize-term term)` | A validated de Bruijn term using text/DSL constant semantics, or `#f`; this aliases `smt-normalize-text-term`. |
| `(smt-normalize-text-term term)` | Normalize a text-parser or `(plutuss dsl)` term and make its constant provenance explicit. |
| `(smt-normalize-flat-term term)` | Normalize a Flat-decoded term using Flat constant semantics. |
| `(smt-normalize-assertion assertion)` | An assertion with a normalized term, or `#f`. |
| `(smt-normalize-flat-assertion assertion)` | Normalize an assertion whose term came from Flat. |
| `(smt-normalize-query query)` | A query whose source, assertions, arguments, and consumers are normalized, or `#f`. |
| `(smt-normalize-flat-query query)` | Normalize every term position in an all-Flat query. |
| `(smt-parameter index)` | A provenance-marked, one-based reference to a symbolic declaration. |

Declaration indices follow list order: index `1` denotes the first declaration,
index `2` the second, and so on. Insert a declaration reference into the DSL
with `unquote`:

```scheme
(define declarations (list (symbolic-integer "x")))

(define plus-one
  (uplc ((builtin addInteger)
         (unquote (smt-parameter 1))
         (con integer 1))))

(define compiled
  (smt-compile-int-equal 50 declarations plus-one 10))
```

`smt-parameter` is distinct from a raw numeric `(vector 'var index)`. That
distinction prevents a declaration reference from being captured by a named
lambda during normalization:

```scheme
(smt-normalize-term
 (vector 'lam "local" (smt-parameter 1)))
;; => #(lam "local" #(var 2))
```

A nonnegative numeric `var` is treated as an already-correct de Bruijn
reference and is left unchanged. Index zero evaluates as a CEK lookup error;
it is not a declaration reference. Use `smt-parameter` whenever a mixed named term intends
to refer to the outer declaration environment. Free named variables, malformed
nodes, cyclic Scheme data, and unsupported builtins cause normalization or the
checked boundary to return `#f`.

The compiler does not insert UPLC type forces. A polymorphic builtin still
needs the `force` nodes required by UPLC. Partial builtin applications, delays,
closures, applications, `constr`, and `case` are evaluated according to their
UPLC structure.

### Text/DSL versus Flat constant provenance

Choose the normalization entry point that matches the term's origin. The
repository's conventional constant representation stores only
`(BuiltinType . value)`, but text UPLC and Flat decoding do not always choose
the same runtime constant constructor for that type and value:

- Text parsing and `(plutuss dsl)` specialize `(list data)` as a Data-list
  constant and `(pair data data)` as a pair-Data constant.
- Flat decoding represents every list as a generic constant list and every
  pair as a generic pair, recursively, including those Data-typed cases.

That distinction is observable to list, pair, and Data builtins. Therefore,
use `smt-normalize-term`/`smt-normalize-text-term` and `smt-compile-*` only for
text or DSL terms. Use `smt-normalize-flat-term` or `smt-compile-flat-*` for the
term returned as the second value by `flat-decode-program`, or for a term from
another Flat decoder. Do not pass a Flat-decoded term through the default text
API.

Normalization converts every conventional source constant to the compiler's
exact recursive constant IR before checked evaluation. A direct checked call
accepts exact constants and raw constants whose origin is recursively
unambiguous. It rejects an ambiguous raw list/pair rather than guessing whether
it came from text or Flat.

`smt-normalize-assertion`, `smt-normalize-query`, `smt-compile-query`, and the
facade's `solve-uplc-query` use text/DSL semantics. Their Flat counterparts are
`smt-normalize-flat-assertion`, `smt-normalize-flat-query`,
`smt-compile-flat-query`, and `solve-flat-uplc-query`. A whole-query Flat
normalizer applies Flat semantics to its source, assertions, target arguments,
and result consumers. For a query that deliberately mixes origins, normalize
each term with its matching term-level adapter before assembling the query;
already-exact constants are preserved by later normalization.

An adapter that already knows the runtime constructor can bypass the lossy
typed payload. Import `(plutuss smt syntax)`, build a recursive value with
`exact-const-integer`, `exact-const-bytes`, `exact-const-string`,
`exact-const-unit`, `exact-const-bool`, `exact-const-list`,
`exact-const-data-list`, `exact-const-pair-data-list`, `exact-const-pair`,
`exact-const-pair-data`, `exact-const-data`, or `exact-const-array`, and place
it in the ordinary term node `(vector 'con exact-constant)`. The checked
compiler validates that recursive IR directly. The G1/G2/ml exact constructors
exist for representation completeness, but their operations remain outside
the supported builtin policy.

## Symbolic declarations

Declarations provide the initial CEK environment and the corresponding SMT
constants. The facade exports these constructors:

| Constructor | SMT sort | UPLC value represented | Mandatory constraint |
| --- | --- | --- | --- |
| `(symbolic-integer name)` | `Int` | Integer constant | None |
| `(symbolic-boolean name)` | `Bool` | Boolean constant | None |
| `(symbolic-bytes name)` | `Bytes` | ByteString constant | `bytes_valid` |
| `(symbolic-string name)` | `UString` | String constant | `ustring_valid` |
| `(symbolic-data name)` | `Data` | Data constant | `data_valid` |
| `(symbolic-data-shaped name expression)` | `Data` | Data constant represented by a structural SMT `Data` expression | equality to `expression` and `data_valid` |
| `(symbolic-data-list name)` | `DataList` | UPLC `List Data` constant | `dlist_valid` |
| `(symbolic-data-pair-list name)` | `DataPairList` | UPLC `List (Pair Data Data)` constant | `dplist_valid` |
| `(symbolic-value name)` | `Val` | Any modeled first-order CEK value | `val_valid` |
| `(symbolic-constructor-tag name)` | `Int` | A constructor with that symbolic tag and no fields | tag is nonnegative |
| `(symbolic-constructor-tag name fields)` | `Int` | A constructor with that symbolic tag and fixed symbolic-value fields | tag is nonnegative |

Declaration inspection is available without depending on record layout:

| Procedure | Result |
| --- | --- |
| `(symbolic-declaration? value)` | Whether `value` is a symbolic declaration. |
| `(symbolic-declaration-name declaration)` | The sanitized SMT identifier. |
| `(symbolic-declaration-sort declaration)` | The compiler sort symbol, such as `int`, `bytes`, or `val`. |
| `(symbolic-declaration-value declaration)` | The lower-level symbolic-value IR placed in the initial CEK environment. |
| `(symbolic-declaration-assumptions declaration)` | The structural Boolean SMT expressions constraining the declaration. |

External names are sanitized into renderer-safe SMT symbols. Sanitized names
must remain distinct, so two declarations created from the same external name
are rejected. The optional `fields` argument to `symbolic-constructor-tag`
contains compiler symbolic values, not UPLC term nodes; constructing nonempty
field lists is an advanced lower-level use of `(plutuss smt compiler value)`.

`symbolic-value` is useful when the input may have several first-order runtime
shapes, such as an integer, list, pair, data value, array, or constructor. It
does not turn closures or delayed computations into first-order SMT data.

`symbolic-data-shaped` is intended for schema-known values such as a Plutus
`ScriptContext`: callers construct its fixed `DConstr`/`DList`/`DMap` shell
with the structural expressions from `(plutuss smt syntax)`, while leaves and
recursive collections remain separate declarations. The checked boundary
requires the expression to be total, well-sorted, renderer-safe, and tied to
the declared `Data` constant by the generated equality. It cannot be used to
inject raw SMT text or bypass recursive `Data` validity.

### Additional declaration assumptions

`(symbolic-declaration-with-assumptions declaration expressions)` returns a
copy with the extra SMT Boolean expressions appended. It preserves the
constructor's mandatory validity assumptions. The checked boundary rejects
assumptions that are ill-sorted, partial, unsafe to render, or reference an
unapproved symbol.

Raw assumptions require the structural expression constructors from
`(plutuss smt syntax)`. The compiler facade itself exports the declaration
predicate and accessors:

```scheme
(import (chezscheme)
        (plutuss dsl)
        (plutuss smt compiler)
        (plutuss smt syntax))

(define raw-x (symbolic-integer "x"))
(define x-name (symbolic-declaration-name raw-x))

(define nonnegative-x
  (symbolic-declaration-with-assumptions
   raw-x
   (list (smt-ge (smt-sym x-name) (smt-int 0)))))
```

Prefer UPLC assertions when a constraint can be stated as a UPLC predicate.
They remain within the source language, can observe runtime failure, and are
portable with the UPLC compiler rather than tied to a particular SMT encoding.

## Result expectations

An expectation describes the observable CEK result asserted by the SMT query:

| Value/constructor | Accepted outcome |
| --- | --- |
| `expectation-succeeds` | Successful evaluation to any value, including a closure or non-Boolean constant. |
| `expectation-error` | A CEK runtime error. Unresolved execution does not match. |
| `(expectation-bool expected)` | Successful evaluation to exactly Boolean `expected`. Non-Booleans fail the observation. |
| `(expectation-int expected)` | Successful evaluation to exactly the mathematical integer `expected`. Non-integers fail the observation. |
| `(expectation-kind kind)` | Successful recursively first-order value of the exact supported kind. |
| `(expectation-not-kind kind)` | Successful literal complement of that positive kind, including higher-order values. |

Supported kind names are `integer`, `bool`, `bytestring`, `string`, `unit`,
`data`, `list`, `data-list`, `pair-data-list`, `pair`, `pair-data`, `array`,
`constructor`, and `any`. Here `any` means every recursively encodable `Val`,
not an arbitrary closure/delay/partial builtin. That universe includes direct
G1/G2/ML carrier constants even though crypto operations are unsupported and no
crypto-specific observation kind is exposed.

Apply an ordinary UPLC consumer or predicate when the desired property is more
specific than these observations; see “Source-rooted query plans” below.

`expectation-error` refers only to program evaluation. Compiler rejection, Z3
errors, and Z3 process timeouts are represented by Scheme `#f`. There is no
aggregate expectation that conflates Bool false, a non-Boolean value, runtime
error, and unresolved compilation. Select the exact CEK observation intended;
the refinement backend checks its unresolved frontier separately.

## UPLC assertions

An assertion is an independently fueled UPLC term plus an expectation. It is
evaluated in the same symbolic declaration environment as the target and its
condition is conjoined with the target condition. An assertion cannot inject
an unrelated raw SMT expression.

The basic constructors are:

| Procedure | Meaning |
| --- | --- |
| `(assertion-expecting fuel expectation term)` | General assertion constructor. |
| `(assertion-succeeds fuel term)` | `term` succeeds with any value. |
| `(assertion-returns-bool fuel expected term)` | `term` returns exactly that Boolean. |
| `(assertion-returns-int fuel expected term)` | `term` returns exactly that integer. |
| `(assertion-errors fuel term)` | `term` reaches a CEK runtime error. |

Predicate/application helpers build ordinary UPLC applications:

| Procedure | Constructed observation |
| --- | --- |
| `(assertion-applied-with fuel expectation predicate arguments)` | Apply `predicate` to every argument and use `expectation`. |
| `(assertion-applied fuel predicate arguments)` | The application must return Boolean `#t`. |
| `(assertion-result-satisfies fuel term predicate)` | `(predicate term)` must return Boolean `#t`. |
| `(assertion-result-satisfies-with fuel expectation term predicate)` | Observe `(predicate term)` with an arbitrary expectation. |
| `(assertion-on-parameter fuel predicate index)` | Apply the predicate to one declaration; require Boolean `#t`. |
| `(assertion-on-parameter-with fuel expectation predicate index)` | Same with an arbitrary expectation. |
| `(assertion-on-parameters fuel predicate indices)` | Apply the predicate to selected declarations; require Boolean `#t`. |
| `(assertion-on-parameters-with fuel expectation predicate indices)` | Same with an arbitrary expectation. |
| `(assertion-result-and-parameters-satisfy fuel term predicate indices)` | Apply the predicate to `term`, then the selected declarations; require Boolean `#t`. |
| `(assertion-result-and-parameters-satisfy-with fuel expectation term predicate indices)` | Same with an arbitrary expectation. |

`assertion-on-parameter-checked` and `assertion-on-parameters-checked` take
`declarations`, `fuel`, `expectation`, `predicate`, and index/indices. They
return `#f` if an index is not a positive position within the declaration
list. They validate the index only; direct checked compilation still requires
the predicate term to have been normalized. `smt-compile-query` normalizes all
attached assertions automatically.

This example asks for an integer `x` such that `x > 0` and `x + 1 = 5`:

```scheme
(import (chezscheme)
        (plutuss dsl)
        (plutuss smt compiler))

(z3-command "z3 -T:30 -smt2 -in")

(define declarations (list (symbolic-integer "x")))

(define plus-one
  (uplc ((builtin addInteger)
         (unquote (smt-parameter 1))
         (con integer 1))))

(define positive?
  (uplc (lam n
          ((builtin lessThanInteger) (con integer 0) n))))

(define source (asserted-term-of plus-one))
(define query
  (uplc-query-asserting
   (asserted-term-returns-int source 5)
   (assertion-on-parameter 80 positive? 1)))

(define result (solve-uplc-query 120 declarations query))
(display (and result (z3-result-status result)))
(newline)
```

The target has fuel `120`; the attached positivity assertion independently has
fuel `80`.

## Source-rooted query plans

An asserted term keeps the deployable source UPLC separate from verification
metadata:

| Procedure | Result |
| --- | --- |
| `(asserted-term-of term)` | Source with no attached assertions. |
| `(asserted-term-erase source)` | The original source term. |
| `(asserted-term-asserting source assertion)` | Source with one assertion appended. |
| `(asserted-term-asserting-all source assertions)` | Source with assertions appended in order. |

A query has a source, a source-rooted target plan, and an expectation. The
simple source observations are:

| Procedure | Target expectation |
| --- | --- |
| `(asserted-term-expecting source expectation)` | General expectation. |
| `(asserted-term-succeeds source)` | Any success. |
| `(asserted-term-returns-bool source expected)` | Exact Boolean. |
| `(asserted-term-returns-int source expected)` | Exact integer. |
| `(asserted-term-errors source)` | Runtime error. |

The target plan can transform the source without changing what is returned by
`asserted-term-erase` or `uplc-query-erase`:

| Procedure | Target plan |
| --- | --- |
| `(asserted-term-applied-with source expectation arguments)` | Apply source to arguments and observe the result. |
| `(asserted-term-applied source arguments)` | Apply source; require any success. |
| `(asserted-term-applied-to-declarations-with source expectation declarations)` | Apply source to every declaration in list order. |
| `(asserted-term-applied-to-declarations source declarations)` | Apply to declarations; require any success. |
| `(asserted-term-result-satisfies-with source expectation consumer)` | Apply `consumer` to the source result and use `expectation`. |
| `(asserted-term-result-satisfies source predicate)` | Apply predicate to source result; require Boolean `#t`. |
| `(asserted-term-applied-result-satisfies-with source expectation arguments consumer)` | Apply source to arguments, then feed that result to the consumer. |
| `(asserted-term-applied-result-satisfies source arguments predicate)` | Same, requiring Boolean `#t`. |

The query-level combinators make the same operations composable:

| Procedure | Effect |
| --- | --- |
| `(uplc-query-of-term term)` | Query source for any success. |
| `(uplc-query-of-term term expectation)` | Query source with an explicit expectation. |
| `(uplc-query-with-expectation query expectation)` | Replace only the final expectation. |
| `(uplc-query-apply-arguments query arguments)` | Apply the current target to more arguments. |
| `(uplc-query-consume-result query consumer)` | Replace the target with `(consumer target)`. |
| `(uplc-query-asserting query assertion)` | Append one source assertion. |
| `(uplc-query-asserting-all query assertions)` | Append source assertions. |
| `(uplc-query-target query)` | Resolve the plan to the UPLC term actually evaluated for the target. |
| `(uplc-query-erase query)` | Return the original deployable source term. |

`uplc-query-consume-result` preserves the query's existing expectation. If a
predicate must return `#t`, explicitly set `(expectation-bool #t)` or use one
of the `...result-satisfies` helpers. With the default success expectation,
Boolean `#f` is still a successful value.

### Matching arbitrary successful values

This query matches a ByteString result using `equalsByteString`. The endpoint
does not need a ByteString-specific query kind:

```scheme
(define bytes-source
  (asserted-term-of
   (uplc ((builtin appendByteString)
          (con bytestring "0102")
          (con bytestring "0304")))))

(define expected-bytes?
  (uplc (lam result
          ((builtin equalsByteString)
           result
           (con bytestring "01020304")))))

(define bytes-query
  (asserted-term-result-satisfies bytes-source expected-bytes?))

(define result (solve-uplc-query 100 '() bytes-query))
;; (z3-result-status result) => sat
```

A consumer can destructure or apply a result using any supported UPLC program.
This is also how to inspect a discharged closure: source-root the query, apply
the closure to arguments, and observe the resulting first-order value or
error. The SMT API does not assign a meaningful equality relation to closure
identity itself.

### Checking assertion satisfiability separately

If attached assertions are inconsistent, the target query is UNSAT regardless
of the target. Use the two-query API to distinguish that case:

```scheme
(define normalized (smt-normalize-query query))
(define bundle
  (and normalized
       (compile-uplc-query-queries-checked
        120 declarations normalized)))

(define assumptions-result
  (and bundle
       (solve-compiled-query
        (compiled-assertion-satisfiability bundle))))

(define target-result
  (and bundle
       (solve-compiled-query
        (compiled-assertion-target bundle))))
```

`compile-assertions-satisfiable-checked` compiles only an assertion list.
`compile-assertion-queries-checked` returns the same two-part bundle for a raw
term plus assertions. `compile-uplc-query-queries-checked` does so for a
normalized query.

## Compilation API

There is a checked layer and two provenance-specific convenience layers.

The checked layer accepts already-de-Bruijn UPLC and returns a sealed compiled
query or `#f`:

| Procedure | Observation |
| --- | --- |
| `(compile-checked expectation fuel declarations term)` | General expectation. |
| `(compile-succeeds fuel declarations term)` | Any success. |
| `(compile-bool-true fuel declarations term)` | Boolean `#t`. |
| `(compile-bool-equal fuel declarations term expected)` | Exact Boolean. |
| `(compile-int-equal fuel declarations term expected)` | Exact integer. |
| `(compile-error fuel declarations term)` | Runtime error. |
| `(compile-with-assertions-checked expectation fuel declarations assertions term)` | Assertions conjoined with a target. |
| `(compile-assertions-satisfiable-checked declarations assertions)` | Assertions only. |
| `(compile-assertion-queries-checked expectation fuel declarations assertions term)` | Assertions-only and assertions-plus-target bundle. |
| `(compile-uplc-query-checked fuel declarations query)` | One normalized source-rooted query. |
| `(compile-uplc-query-queries-checked fuel declarations query)` | Normalized query as a two-query bundle. |

The convenience layer normalizes closed named or mixed DSL input first:

| Procedure | Observation |
| --- | --- |
| `(smt-compile expectation fuel declarations term)` | General expectation. |
| `(smt-compile-succeeds fuel declarations term)` | Any success. |
| `(smt-compile-bool-true fuel declarations term)` | Boolean `#t`. |
| `(smt-compile-bool-equal fuel declarations term expected)` | Exact Boolean. |
| `(smt-compile-int-equal fuel declarations term expected)` | Exact integer. |
| `(smt-compile-error fuel declarations term)` | Runtime error. |
| `(smt-compile-query fuel declarations query)` | Normalize and compile a source-rooted query. |

The Flat convenience layer has the same primitive observations but selects
Flat constant semantics:

| Procedure | Observation |
| --- | --- |
| `(smt-compile-flat expectation fuel declarations term)` | General expectation. |
| `(smt-compile-flat-succeeds fuel declarations term)` | Any success. |
| `(smt-compile-flat-bool-true fuel declarations term)` | Boolean `#t`. |
| `(smt-compile-flat-bool-equal fuel declarations term expected)` | Exact Boolean. |
| `(smt-compile-flat-int-equal fuel declarations term expected)` | Exact integer. |
| `(smt-compile-flat-error fuel declarations term)` | Runtime error. |
| `(smt-compile-flat-query fuel declarations query)` | Normalize and compile an all-Flat source-rooted query. |

Use the default convenience layer for text and `(plutuss dsl)` terms, and the
Flat convenience layer for Flat-decoded terms. Use the checked layer when
another frontend already emits de Bruijn UPLC with exact constant provenance.
For a named assertion
bundle without a query wrapper, normalize each assertion with
`smt-normalize-assertion` before calling the checked assertion API.

Constructors such as `expectation-bool`, `expectation-int`,
`assertion-expecting`, and `smt-parameter` signal an assertion violation for
an invalid immediate argument. The compilation boundary itself catches
malformed compiler data and fails closed with `#f`.

## Compiled artifacts and SMT-LIB rendering

`compiled-smt-query?` recognizes the sealed production artifact. Its internal
command tree is not mutable through the public API:

| Procedure | Result |
| --- | --- |
| `(compiled-query-smtlib compiled)` | A fresh copy of the full DAG-rendered SMT-LIB string. |
| `(compiled-query-status-smtlib compiled)` | A fresh copy of the status-only script, without `get-model`. |
| `(compiled-query-script-copy compiled)` | A deep copy of the structural command script for inspection. |

For a script copy, the facade exposes `smt-command-script?`,
`smt-script-commands`, `smt-script-assertions`, `smt-render-script`, and
`smt-render-script-dag`. It also exposes the reference and DAG-aware expression
renderers:

```scheme
(define script (compiled-query-script-copy compiled))
(define readable-smtlib (smt-render-script script))
(define shared-smtlib (smt-render-script-dag script))

(define first-assertion (car (smt-script-assertions script)))
(define dag-result (smt-render-expr-dag-result first-assertion))
(define shared-text (smt-dag-render-text dag-result))
(define shared-binding-count (smt-dag-render-bindings dag-result))
```

`smt-dag-render-result?` recognizes that detailed rendering result.

`smt-render-expr` and `smt-render-script` are transparent reference renderers;
the `...-dag` variants recover repeated object-identity subexpressions as SMT
`let` bindings. Before validation and rendering, the checked compiler snapshots
nested caller-owned strings, bytevectors, pairs, and vectors, then seals the
DAG-rendered form. Mutating either an original input payload or an inspection
copy cannot alter the string consumed by the solver.

`compiled-assertion-queries?` recognizes the two-query bundle returned by the
assertion/query bundle compilers.

The open `(plutuss smt syntax)` library also contains low-level expression and
command constructors. Hand-built scripts are useful for tests and tooling, but
they are not equivalent to a checked compiler artifact and cannot be passed to
`solve-compiled-query`.

## Solver behavior

`z3-command` is a Chez parameter containing the complete trusted shell command.
Its default is:

```text
z3 -T:300 -smt2 -in
```

For a bounded core set, configure it before solving, for example:

```scheme
(z3-command "taskset -c 0-7 z3 -T:60 -smt2 -in")
```

Do not construct this command from untrusted input.

The convenience aggregate `(plutuss)` exports this same `z3-command` binding.
The older `(plutuss smt)` / `(plutuss compile)` stack is intentionally absent
from the aggregate and requires an explicit legacy-library import.

The process wrapper reports the child command's exit status on a dedicated
pipe after the solver reaches EOF. Solver stderr is merged into the transcript,
so extra, non-protocol diagnostic text contaminates the exact transcript and
makes strict parsing fail. This avoids racing Chez's process-port reaper with a
second, foreign `waitpid` call during long solve sequences.

`solve-compiled-query` uses a strict two-pass protocol:

1. It runs the status-only script and accepts only exit status zero, empty
   diagnostic output, and exactly `sat`, `unsat`, or `unknown`.
2. For `sat` only, it reruns the full script and accepts a model only if output
   starts with `sat`, contains no SMT error, and the remaining model is one
   balanced S-expression.

Thus a SAT solve invokes Z3 twice; UNSAT and UNKNOWN invoke it once. This avoids
treating a later status token as success after an earlier parser/type error and
avoids requesting an unavailable model after UNSAT.

`solve-compiled-query` returns a value recognized by `z3-result?`, or `#f`.

| Accessor | Result |
| --- | --- |
| `(z3-result-status result)` | One of `sat`, `unsat`, or `unknown`. |
| `(z3-result-model-output result)` | The model S-expression as a string for SAT; `#f` otherwise. |

`solve-uplc-query` is the convenience operation that text-normalizes, compiles,
and solves a source-rooted query. `solve-flat-uplc-query` provides the same
operation for an all-Flat query. Import these from `(plutuss smt compiler)`
when source normalization is desired. The lower-level
`(plutuss smt solver)` library exposes the de-Bruijn-only operation as
`solve-uplc-query-checked`, so importing both libraries is order-independent.

## Supported builtins

The checked compiler accepts 71 builtin names. The original 65 have both a
literal/static evaluation path and a symbolic lowering path. The six CIP-153
Value builtins use the same exact structural lowering for literal and symbolic
arguments.

Integer:

```text
addInteger subtractInteger multiplyInteger divideInteger quotientInteger
remainderInteger modInteger equalsInteger lessThanInteger
lessThanEqualsInteger
```

Basic ByteString:

```text
appendByteString consByteString sliceByteString lengthOfByteString
indexByteString equalsByteString lessThanByteString
lessThanEqualsByteString
```

String:

```text
appendString equalsString encodeUtf8 decodeUtf8
```

Control and pairs:

```text
ifThenElse chooseUnit trace fstPair sndPair
```

Lists:

```text
chooseList mkCons headList tailList nullList
```

Data:

```text
chooseData constrData mapData listData iData bData unConstrData unMapData
unListData unIData unBData equalsData mkPairData mkNilData mkNilPairData
```

Advanced ByteString/integer:

```text
integerToByteString byteStringToInteger andByteString orByteString
xorByteString complementByteString readBit writeBits replicateByte
shiftByteString rotateByteString countSetBits findFirstSetBit expModInteger
```

List/array conversion and access:

```text
dropList indexArray lengthOfArray listToArray
```

CIP-153 Value operations:

```text
insertCoin lookupCoin unionValue valueContains valueData unValueData
```

These operations use a canonical `Data`-map encoding in the symbolic IR. Map
validation, lookup, union, containment, and insertion are structural recursive
SMT definitions; malformed or non-canonical Value data remains an error path.

The checked boundary rejects every builtin outside that whitelist. In
particular, the compiler does not currently support:

- cryptographic hash and signature builtins;
- BLS12-381 builtins;
- `serialiseData`;
- `scaleValue`.

Builtin names are case-sensitive. An unsupported builtin causes compilation to
return `#f`; it is not encoded as an uninterpreted function.

## Compiler architecture

The implementation is split by runtime responsibility:

| Module | Responsibility |
| --- | --- |
| `(plutuss smt compiler)` | Stable public facade, DSL normalization, named/de Bruijn bridge, and convenience solve entry point. |
| `(plutuss smt syntax)` | Data-only SMT expression/command AST, exact CEK constant IR, smart constructors, and transparent renderer. |
| `(plutuss smt compiler value)` | Symbolic UPLC values, typed projections, guarded outcomes, literal encoding, and list-length hints. |
| `(plutuss smt compiler declarations)` | Symbolic input declarations and mandatory decoding assumptions. |
| `(plutuss smt compiler evaluation)` | Fueled symbolic CEK evaluation and static/symbolic builtin dispatch. |
| `(plutuss smt compiler recursion)` | Whole-UPLC discovery of Plutarch fixpoint shapes and closed recursive binding metadata. |
| `(plutuss smt compiler compaction)` | Join-point outcome compaction. |
| `(plutuss smt compiler query)` | Expectations, UPLC assertions, source-rooted query plans, and structural script assembly. |
| `(plutuss smt compiler prelude-forms)` | Fixed SMT prelude as Scheme S-expression trees. |
| `(plutuss smt compiler prelude)` | Prelude sections, dependency analysis, and demand selection. |
| `(plutuss smt compiler validation)` | Fail-closed source, declaration, expression, sort, totality, renderer, and command checks. |
| `(plutuss smt compiler checked)` | Opaque compiled artifacts and the production compilation boundary. |
| `(plutuss smt dag-render)` | Identity-sharing recovery and SMT `let` rendering. |
| `(plutuss smt solver)` | Strict Z3 subprocess and response handling. |

The facade and compiler modules do not import the refinement-type layer. The
Z3 process dependency is isolated in the solver module; compilation and
rendering can be used without starting Z3.

### Structural SMT prelude

The prelude is not stored as an SMT-LIB text blob. Every declaration,
datatype, recursive definition, and function definition is a Scheme
S-expression tree. The Z3 tactic is structural data as well. Prelude forms are
wrapped as typed `smt-form` commands and converted to text only by the final
renderer.

The low-level `smt-raw` command exists for compatibility in the open syntax
library, but the checked production boundary rejects raw text, comments,
arbitrary declarations, and arbitrary solver-control commands. Public prelude
accessors return fresh trees so caller mutation cannot change later compiler
runs.

### Native UPLC recursion

Native recursion is automatic on every production query path. After named UPLC
has been normalized and checked, the compiler scans the complete term for the
three alpha-equivalent fixpoint shapes used by Plutarch's
[`pfixHoisted`, `pfix`, and `pfixInline`](https://github.com/Plutonomicon/plutarch-plutus/blob/master/Plutarch/Internal/Fix.hs).
It also tracks the ordinary final-UPLC lambda application that binds the
hoisted `pfixHoisted` combinator before use. Each recognized point records its
arity, recursive body, and self-application convention; any number of
independent recognized points in one program are collected into one generated
`define-funs-rec` command.

This is a UPLC-to-SMT compiler path, not an API that accepts pre-extracted
Scheme functions. “Lowering builtins, force/delay, and applications” means the
compiler replaces only the recognized fixed-point value with a private
recursive callable, then sends the recursive body through the same symbolic
CEK machinery as the rest of the script:

- lambda/application nodes still build and apply the ordinary symbolic CEK
  environment;
- `delay` creates a thunk and `force` evaluates it, preserving UPLC lazy
  `ifThenElse` behavior;
- builtin descriptors still go through the existing static or symbolic builtin
  lowering, including type guards and runtime-error outcomes;
- a saturated call to the private recursive callable becomes an SMT recursive
  call rather than another Scheme-side expansion of the combinator.

The first optimized structural specialization is a closed unary recursion whose
outer lazy condition is `nullList` of its argument. The compiler emits typed
`ValList` and `DataList` functions plus a `Val` dispatcher. Lazy UPLC conditionals
inside the body are compiled as nested SMT `ite` expressions, so recursive
calls remain in the branch that executes them. A branch-local structural SMT
`let` shares the `NativeRecResult` among its success test, error test, and value
projection instead of asking Z3 to unfold the same call three times.

Two private datatypes preserve the existing bounded operational contract:

- `NativeRecResult` distinguishes `NativeOk Val`, `NativeError`, and
  `NativeTimeout`;
- `NativeFuel` is a structural zero/successor guard for list recursion. The
  compiler derives its finite constructor chain conservatively from the public
  integer CEK fuel and the measured base/recursive-call depths of the UPLC body.

Discovery is conservative per fixpoint. First-order outer captures are
lambda-lifted into generated SMT arguments, and closed, fully-forced builtin
aliases are inlined. Other function-valued captures, escaped recursive
closures, higher-order recursive arguments/results, ambiguous self use, and
unrecognized encodings remain ordinary UPLC and use bounded evaluation. This
permits one script to mix several native functions with a conservative fallback
for an unsupported helper. If compiling any selected native definition fails,
the compiler atomically discards the transformed plan and retries the complete
original term. Closed first-order non-list recursion has a generic guarded
native encoding; the list specialization is the path tuned for structural Z3
unfolding.

[`example-smt-native-recursion.ss`](../example-smt-native-recursion.ss) is the
minimal end-to-end demonstration. It supplies one fully named UPLC AST, binds
both `sorted` and `length` through the UPLC `pfixHoisted` shape, and asks for
the UPLC equivalent of `sorted n = true /\ length n = 10`. The public
`smt-compile-bool-true` call discovers both functions, emits one recursive group
(six typed internal functions), and solves the existential query as `sat`.

Native SMT recursion improves this class of query because the recursive body is
emitted once instead of being duplicated at every compiler fuel level. It is
not a blanket guarantee that every recursive query will solve faster. Z3
handles recursive definitions by incremental unfolding/iterative deepening and
does not add an induction principle, so a poor recursion guard or a query that
needs induction can still be slow or return `unknown`; see the
[Z3 recursive-functions guide](https://microsoft.github.io/z3guide/docs/logic/Recursive%20Functions/).

The companion
[`cip-143-prop` experiment](../cip-143-prop/README.md) records the more useful
measurement: the compiler processes the pinned production programmable-token
withdrawal UPLC together with recursive asset-quantity scans, and compares the
native path with an experiment-only bounded fallback. Treat those timings as a
checkout-specific feasibility result, not a portable performance guarantee.

## Optimizations

The compiler optimizes both formula generation and the SMT-LIB presented to
Z3.

### Exact static builtin folding

When a saturated builtin's arguments are all literals, it is evaluated before
symbolic lowering. Recursive constants preserve their CEK constructor identity
at every node: generic constant lists, Data lists, pair-Data lists, generic
pairs, pair-Data constants, and arrays are not collapsed into a source-type
approximation. A successful fold emits the resulting literal; a definite
runtime failure emits only an error outcome.

Text/DSL and Flat normalization select their different exact list/pair
constructors before this fold. Static evaluation never tries to recover that
lost origin from a bare `(BuiltinType . value)` payload.

Static folding applies even inside a larger symbolic program whenever a
saturated call becomes literal. Symbolic arguments take the corresponding
typed SMT lowering instead.

### Smart expression construction

Boolean identities remove known `true`/`false` branches, typed integer
arithmetic removes neutral zero/one operands, and bounded syntactic identity
checks simplify reflexive equality. These rewrites happen while expressions
are built, before rendering. They are deliberately conservative: equivalent
expressions are not subjected to an unbounded equivalence search in Scheme.

### Guarded paths and typed projections

Symbolic evaluation represents each possible CEK outcome with a path
condition. Typed projections pair a value expression with the guard proving
that a dynamic `Val` has the required constructor. Builtins reuse those guards
for both success and runtime-error outcomes, avoiding a duplicated whole-value
decision tree.

Disjunctions produced by `smt-any` are combined in pair rounds, keeping OR
depth logarithmic. Query conditions are grouped before script emission to
reduce top-level assertion overhead; declaration assumptions remain explicit.

### Outcome compaction

At application, force, and case join points, outcomes with the same
first-order representation are merged into guarded `ite` values. Integer,
Boolean, unit, ByteString, string, Data, supported list forms, arrays, and
dynamic `Val` outcomes can be compacted. Error paths and unresolved-tag paths are each
merged into one disjunction.

Closures, delays, partial builtins, source-level pairs, and constructors remain
separate where merging would erase operational structure. False-path outcomes
are pruned.

Constant-list literals carry an exact length hint. `mkCons` and `tailList`
update it, and compaction preserves it when both alternatives have the same
length. `chooseList` consults the validated hint to eliminate an impossible
nil or cons branch without asking Z3 to rediscover the length. Other list
builtins continue to use their ordinary guarded symbolic paths.

### Demand-selected prelude

The compiler scans generated assertion expressions and includes only the
required named prelude sections. The sections cover core Bytes/String sorts,
the value/Data datatypes, validity predicates, integer division, ByteString
ordering, list helpers, UTF-8, advanced ByteString operations, and modular
exponentiation.

Unknown expression heads fail conservatively to the full prelude. The
dependency scan also falls back to all sections after 100,000 visited nodes, so
an optimization budget cannot produce an under-specified script.

### DAG-aware rendering

The structural compiler deliberately reuses expression objects. The DAG
renderer counts repeated compound nodes by Scheme object identity and emits
each shared node once through nested SMT `let` bindings. Atomic nodes and
unshared compounds remain inline.

This is identity sharing, not global structural hash-consing: separately built
but structurally equal nodes are not automatically merged. The checked
artifact stores the DAG-rendered string, while the reference renderer remains
available for diagnostics and differential testing.

### Z3 query tactic

Production scripts use a structural `check-sat-using` tactic. It first tries a
bounded `simplify`/`propagate-values`/`smt` pipeline and falls back to parallel
solver alternatives, including context solver simplification and plain SMT.
The process-level `-T` option remains the hard outer timeout.

## Portability boundaries

Most of the compiler operates on small tagged records, lists, immutable vector
nodes, and structural SMT S-expressions. A port to another language can retain
the same phase boundaries:

1. Adapt that language's UPLC AST and builtin metadata to the normalized term
   tags used by the evaluator.
2. Port the exact recursive constant representation without inferring runtime
   constructor identity from source type annotations.
3. Port symbolic values, guarded outcomes, builtin lowering, compaction, and
   query assembly as pure data transformations.
4. Represent the fixed prelude as structural S-expressions or an equivalent
   typed SMT command AST; do not introduce an opaque text splice.
5. Keep rendering and solver subprocess management as replaceable boundary
   modules.

The Scheme implementation currently calls the existing Plutuss builtin runtime
for constructor-unambiguous literal leaf operations and uses a dedicated exact
adapter for compound constants and behavior that differs from the legacy
runtime. A non-Scheme port should replace that static adapter with its native
CEK builtin implementation while preserving the same exact constant tags.

Declaration assumptions are the one public escape hatch into SMT expression
syntax. UPLC assertions and source-rooted consumers are the more portable API
because they do not depend on the concrete SMT datatype encoding.

## Production checklist and common pitfalls

- Import `(plutuss smt compiler)` for named DSL compilation and its normalized
  `solve-uplc-query`; use `solve-uplc-query-checked` explicitly only for a
  query already normalized to the checked de Bruijn representation.
- Route text/DSL terms through the default `smt-compile-*` API and Flat-decoded
  terms through `smt-compile-flat-*`; use the matching whole-query APIs for
  all-Flat query plans. The raw constant payload does not retain enough
  information to choose later.
- Keep declaration order stable. Every `smt-parameter` and parameter assertion
  is positional and one-based.
- Use `smt-parameter`, not a raw numeric `var`, for a declaration reference
  underneath named lambdas.
- Supply the UPLC `force` nodes required by polymorphic builtins.
- Give target programs and each independently fueled assertion enough CEK
  fuel. Timeout is neither error nor success.
- Check for Scheme `#f` before reading a compiled artifact or solver result.
  Do not confuse boundary failure with Z3 `unknown`.
- Check assertion satisfiability separately when target UNSAT could be vacuous.
- Remember that SAT is existential. Search for a violating assignment and
  require UNSAT for a universal refinement claim.
- Use a UPLC consumer to match non-Boolean/non-integer results. A consumer with
  the default success expectation accepts Boolean `#f`; set an exact Boolean
  expectation for predicates.
- Treat `z3-command` as trusted configuration, not user input.
- Prefer `compiled-query-smtlib` for execution and
  `compiled-query-script-copy` for inspection. A hand-built script does not
  become a sealed query merely because it renders as valid SMT-LIB.
- Expect a SAT solve to start Z3 twice under the strict status/model protocol.
- Duplicate declaration names, unsupported builtins, cyclic AST data, free
  named variables, ill-sorted raw assumptions, and unsafe command syntax are
  rejected rather than approximated.
