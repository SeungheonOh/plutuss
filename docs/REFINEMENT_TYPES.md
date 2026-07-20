# Plutuss refinement verifier: design and implementation plan

## Purpose

This document is the contract for the replacement `(plutuss refine)` API. The
old refinement API is deliberately gone. There is no compatibility facade,
global predicate registry, marker-string protocol, raw SMT escape hatch,
legacy compiler fallback, silently inlined “summary” mode, or second UPLC DSL.

The refinement verifier is a client of `(plutuss smt compiler)`. The checked
compiler remains refinement-independent and accepts ordinary validated UPLC.
Predicate bodies, function bodies, clause arguments, exact calls, deployable
terms, and ordinary programs are all built with the existing `(plutuss dsl)`.

The Lean development in Moist is the semantic oracle for the compiler. Scheme
ports executable compiler behavior; it does not pretend to port Lean proofs.

## Release invariants

The implementation must preserve all of these invariants:

1. A satisfying definite public CEK-result observation denotes the
   corresponding actual CEK behavior with the identical decoded value, error,
   or result classification. The internal unresolved-frontier diagnostic is
   deliberately excluded: it is a compiler status, not a CEK result.
2. A universal `verified` result is enabled only when symbolic outcome coverage,
   the conservative unresolved frontier, result-condition complements, and the
   solver-UNSAT boundary together justify the universal conclusion.
3. Any unsupported builtin, malformed UPLC, unresolved symbolic frontier,
   solver `unknown`, solver/process failure, or missing proof coverage fails
   closed. None becomes a theorem.
4. Refinement code cannot inject SMT expressions, declarations, prelude forms,
   tactics, or unchecked solver text.
5. The checked compiled-query capability is sealed and opaque. Reflection and
   caller mutation cannot alter the text consumed by Z3 after validation.
6. A definition that deploys through the ordinary named DSL must have the same
   binding meaning when compiled symbolically. Raw or mixed numeric de Bruijn
   variables are rejected at refinement-descriptor ingress.

The Z3 executable remains an external trusted boundary. The compiler builds a
structural SMT-LIB S-expression tree and validates/renders a sealed snapshot;
the Scheme process bridge trusts Z3's `sat`/`unsat` answer after strict transcript
parsing. A future proof-producing solver path can reduce this trust boundary.

## Current release-gate state

The executable API tracks two independent Lean obligations:

1. production `evalSym` must emit a total and covered
   success/error/unresolved partition for every admitted represented model;
2. every concrete CEK value admitted by each public refinement kind must have
   an admissible SMT declaration assignment satisfying the generated validity
   assumptions.

The first theorem prevents a dropped symbolic path from making a bad-result
query spuriously UNSAT. It is not yet proved for production `evalSym`. The
second prevents an unrepresented CEK input from falling outside the solver's
quantification domain. It is now constructively proved in
`Moist.SMT.UPLC.Soundness.GeneratedInput.representable`, with exact kind guards
covered by `representable_resultKind`, for the primitive/symVal declaration
family emitted here. The checked Scheme boundary enforces the theorem's
distinct-sanitized-name and canonical-declaration premises.

Until outcome coverage is present and audited, an otherwise successful
universal check returns `inconclusive`. Both `soundness-gate` obligations remain
visible, but input representability is discharged and only production outcome
coverage has actual status `proof-unavailable`. Definite non-frontier SAT
violations are still reported as `counterexample` when their observation has a
proved SAT-to-CEK endpoint. An UNSAT input-domain query is likewise not promoted
to `vacuous` yet. No caller-facing flag can bypass the remaining gate.

## Semantic model

### Refinement predicates

A predicate is an ordinary closed UPLC function. For concrete CEK arguments,
membership means evaluation terminates successfully with exactly `Bool true`.

- `Bool false` does not satisfy the predicate.
- Runtime error does not satisfy it.
- Successful non-Boolean output does not satisfy it.
- A symbolic unresolved/fuel frontier does not establish it.

Before a predicate can be used as an assumption, the verifier checks it as a
total Boolean function on its declared first-order kinds. Each use site also
checks the complete applied predicate at its actual assertion fuel. Checking
the predicate and arguments independently is insufficient because the
call-by-value applications themselves consume fuel.

### Function contracts

For inputs `rho`, let `Pre(rho)` mean:

1. every input has its declared kind;
2. every requirement application is total Boolean; and
3. every requirement evaluates to `Bool true`.

For a total function, a counterexample is an input in `Pre` where:

- the body reaches CEK error;
- symbolic execution reaches the conservative unresolved frontier;
- a successful result is outside the declared result kind; or
- the complete postcondition program errors, becomes unresolved, returns a
  non-Boolean, or returns `Bool false`.

The domain is checked independently for satisfiability. An empty `Pre` is
reported as `vacuous`, not `verified`.

### Kinds

The supported refinement kinds are:

```text
integer  bool  bytestring  string  unit  data
list  data-list  pair-data-list  pair  pair-data
array  constructor  any
```

All are recursively first-order CEK values representable by the compiler's SMT
value model. `any` is the complete encodable first-order `Val` universe; it
excludes closures, delays, and partially applied builtins. It can include a
direct G1/G2/ML carrier constant even though the refinement API exposes no
crypto-specific kind and crypto operations remain unsupported. A constructor
containing a closure is not `constructor` and not `any` for refinement purposes.

A negative kind observation is the literal successful-value complement of the
positive observation:

```text
not-kind(k, v) = not (first-order(v) and outer-kind(v) = k)
not-kind(any,v) = not first-order(v)
```

This complement is essential. If nested higher-order values satisfied neither
positive nor negative, a universal result-kind query could miss them.

### Effects

`#:total` is the default and requires every admitted input to return a valid
result.

`#:may-error` permits CEK error but still rejects unresolved execution and a
wrong successful-result kind. It is currently accepted only with an empty
`#:ensures` list. Relational postconditions need a checked success-gated
consumer that evaluates the predicate only for successful source outcomes;
ordinary UPLC application cannot distinguish a permitted source error from a
consumer error. Nonempty partial postconditions are rejected until that
compiler endpoint and its Lean theorem exist.

`#:errors-when (predicate args...)` is an exact Boolean error partition:

- where it is true, the body must have no successful result;
- where it is false, the body must not error and every success must satisfy the
  result contract; and
- the complete error-domain application must be total Boolean under `Pre`.

An empty true partition is valid; `#:errors-when` with an always-false predicate
is simply a total contract.

## Public API

### Imports

```scheme
(import (plutuss dsl)
        (plutuss refine)
        (plutuss smt compiler))
```

The refinement facade intentionally does not reimplement or re-export a second
term language. The aggregate `(plutuss)` facade still re-exports the ordinary
DSL for convenience.

### Predicates

```scheme
(define-refinement (non-zero? (x integer))
  (force
   [[[(force (builtin ifThenElse))
      [(builtin equalsInteger) x (con integer 0)]]
     (delay (con bool #f))]
    (delay (con bool #t))]))
```

An optional predicate fuel is explicit and ordered:

```scheme
(define-refinement (bounded-predicate? (x integer)) #:fuel 400
  ...ordinary UPLC...)
```

The result is a sealed immutable predicate descriptor. Its body is expanded by
the existing `uplc` macro and wrapped in ordinary UPLC lambdas.

### Refined functions

```scheme
(define/refined (safe-divide (x integer) (y integer))
  #:requires ((non-zero? y))
  #:returns (result integer)
  #:ensures ()
  #:total
  [[(builtin divideInteger) x] y])
```

`#:requires`, `#:returns`, and `#:ensures` are mandatory, which keeps malformed
or ambiguous option order out of macro expansion. Empty clause lists are valid.
The effect is optional and defaults to `#:total`.

An explicit per-definition fuel follows an explicit effect:

```scheme
(define/refined (bounded-safe-divide (x integer) (y integer))
  #:requires ((non-zero? y))
  #:returns (result integer)
  #:ensures ()
  #:total
  #:fuel 1200
  [[(builtin divideInteger) x] y])
```

`#:errors-when` accepts `#:fuel` in the same position, after its predicate
clause. The captured fuel belongs to the immutable descriptor; it does not
depend on the verifier used later.

The removed legacy forms—including `define-upred`, `#:where`, `#:may-fail`,
`#:fails-when`, `define/refined-rec`, and `recur`—are not aliases.

### Exact calls and deployment

```scheme
(refined-call safe-divide x y)
(refined-function-term safe-divide)
(refined-apply safe-divide argument-terms)
```

`refined-call` has exactly one meaning: exact ordinary call-by-value UPLC
application. There is no `#:mode`, `#:inline`, or `#:summary`. It lowers
immediately to the callee's deployable UPLC application, including when used
directly in an ordinary `(uplc ...)` program; there is no refinement-only AST
marker to erase later.

`refined-function-term` and `refined-apply` return ordinary named UPLC accepted
by `uplc-eval`, `uplc-run`, the Flat pipeline, and the checked SMT compiler.

### Verification and reports

```scheme
(define verifier (make-refinement-verifier))
(define result (verify-refined safe-divide verifier))
(display-refinement-report result)
(verify-refined! safe-divide verifier)
```

Statuses are:

```text
verified            all required universal proof gates discharged
counterexample      a definite satisfiable semantic violation
vacuous             the input refinement domain is empty
inconclusive        unresolved frontier, Z3 unknown/failure, or proof gap
invalid             compiler rejection or unsupported contract operation
dependency-failed   a predicate dependency was not verified
```

A fuel/frontier witness is `inconclusive`, not automatically an executable CEK
counterexample. A definite non-fuel violation takes diagnostic priority when
both kinds of model exist.

`verified` and `vacuous` are semantic statuses reserved by the API, but the
current fail-closed build cannot produce either while production symbolic
outcome coverage is `proof-unavailable`.

SAT model text is retained as a copied diagnostic string. The current
implementation does not decode arbitrary models or replay them through the
concrete CEK, so reports must not call them replayed executable witnesses.

## Exact obligation pipeline

For each function, the backend currently performs these checks:

1. certify each distinct predicate descriptor by sealed object identity;
2. prove simple variable argument kinds statically where declared kinds imply
   the predicate parameter kind;
3. query nontrivial argument kinds through ordinary UPLC consumers;
4. prove complete precondition/effect applications do not error, become
   unresolved, or return a non-Boolean;
5. query input-domain satisfiability;
6. query body error and unresolved outcomes;
7. query the successful-result kind complement;
8. for total/outside-error-domain results, query complete postcondition error,
   unresolved, non-Boolean, and `Bool false` separately.
9. expose production outcome coverage and CEK-input representability as
   independent mandatory soundness obligations.

Separating postcondition categories prevents a permitted or conservative
frontier from being mislabeled as a false Boolean counterexample.

The backend deliberately uses only sealed queries produced by
`(plutuss smt compiler)`. No procedure accepts a raw SMT condition.

## Immutability, caching, and authority

Core descriptors are sealed and opaque. Mutable caller data is deeply copied;
cycles are rejected. Public accessors return snapshots where nested mutation
would otherwise reach stored UPLC.

Fingerprints are diagnostic content identifiers, not proof-relevant hashes.
Verification caches use exact sealed descriptor identity, so an FNV collision
cannot reuse another contract's result or skip predicate certification. The
complete `#:errors-when` clause is included in the definition fingerprint.

Only stable results (`verified`, `counterexample`, `vacuous`, `invalid`) are
cached. Solver `unknown`, process failure, and transient dependency failures
are retryable. Active dependency keys are removed on exceptions.

Checked SMT query records are sealed and opaque. Their private structural tree
and solver strings are snapshotted after validation; public accessors return
copies. Record reflection cannot recover the private strings for mutation.

## Module layout

```text
src/plutuss/refine/core.ss
    kinds, sealed descriptors, validation, snapshots, fingerprints

src/plutuss/refine/syntax.ss
    define-refinement, define/refined, refined-call via the existing UPLC DSL

src/plutuss/refine/lower.ss
    capture-safe symbolic parameters, substitution, clauses, declarations

src/plutuss/refine/backend.ss
    exact checked queries, effects, caching, solver orchestration, and the
    private constructors for opaque verification results

src/plutuss/refine/diagnostics.ss
    read-only report formatting over verifier-produced results

src/plutuss/refine.ss
    narrow public facade; no legacy exports
```

There are no fictional `obligations` or `termination` modules in the shipped
layout.

## Validation and QA

Frontend validation rejects duplicate names, result/input shadowing, bad kinds,
bad effects, nonpositive fuel, arity mismatch, free named variables, every raw
numeric de Bruijn variable, cyclic data, malformed UPLC, and unsupported
compiler input.

The dedicated suite covers:

- DSL expansion, immediate exact-call lowering, ordinary CEK deployment, and mutation
  isolation;
- positive, broken, vacuous, wrong-kind, higher-order, non-Boolean predicate,
  runtime error, and unsupported-builtin contracts;
- `#:may-error` result-kind behavior and intentional partial-post rejection;
- exact error partitions, empty partitions, ill-kinded arguments, partial
  argument expressions, and whole-application fuel holes;
- shared-verifier cache isolation for contracts differing only by error domain;
- positive/negative compiler observations for every result kind, including
  nested higher-order constructor rejection;
- opaque checked-query reflection attacks; and
- attempted verification-result forgery through implementation sublibraries;
- the complete public-kind declaration/result-guard matrix through Z3; and
- the complete pre-existing ground/symbolic builtin compiler matrix.

Run:

```sh
Test/Refine/run.sh
Test/SMT/run.sh
chez --script example-refinement.ss
```

Lean builds must be limited to eight cores in this workspace:

```sh
flock /tmp/moist-lean-build.lock \
  taskset -c 0-7 env LEAN_NUM_THREADS=8 lake build
```

## Implementation plan and status

| Stage | Deliverable | Status |
|---|---|---|
| 1 | Remove legacy API/examples and make the existing DSL the only term syntax | Implemented |
| 2 | Sealed immutable descriptors, strict validation, exact UPLC lowering | Implemented |
| 3 | Exact nonrecursive total contracts and structured diagnostics | Implemented |
| 4 | Exact error partitions and kind-only `#:may-error` | Implemented |
| 5 | Seal checked compiler artifacts against reflection/mutation | Implemented |
| 6 | Prove exact positive/negative first-order kind observations in Lean and keep Scheme identical | Implemented and axiom-audited |
| 7 | Prove conservative symbolic outcome coverage and universal UNSAT endpoint for each admissible represented model | Required release gate; fail-closed obligation shipped |
| 8 | Prove every public refinement-kind CEK input has an admissible SMT representation satisfying declaration assumptions | Implemented and axiom-audited |
| 9 | Add a success-gated consumer with Lean proof for relational `#:may-error` postconditions | Planned; API currently rejects |
| 10 | Share symbolic evaluation/SMT DAGs across obligations and combine bad categories without weakening diagnostics | Planned optimization |
| 11 | Add model decoding/replay, differential fuzzing, and broader all-kind refinement matrices | Planned QA |
| 12 | Design certificate-backed modular summaries | Future; no shipped syntax |
| 13 | Design a separate well-founded structural-recursion proof rule | Future; no shipped syntax |

Stages 12 and 13 must not be implemented as unproved uninterpreted summaries or
silent exact fallbacks. Until their proof-composition rules exist, exact calls
and ordinary fuel-bounded UPLC recursion are the only semantics.
