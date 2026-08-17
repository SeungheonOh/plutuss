# plutuss

A [UPLC](https://github.com/IntersectMBO/plutus) (Untyped Plutus Core) CEK machine
implemented in **Chez Scheme**, structurally equivalent to the Zig reference
[`utxo-company/plutuz`](https://github.com/utxo-company/plutuz).

It is a parser, CEK-machine evaluator, exact cost-model accountant, and pretty
printer for UPLC. It passes the **entire** IntersectMBO
[`plutus-conformance`](https://github.com/IntersectMBO/plutus/tree/master/plutus-conformance)
UPLC evaluation suite — **999/999 tests on both the result term (alpha-equivalence)
and the exact execution budget** (cpu + memory).

## Results

```
TOTAL=999  result-pass=999  full-pass(result+budget)=999
```

- 449 success tests — output term matches up to alpha-equivalence, and consumed
  `cpu`/`mem` match the golden budget exactly.
- 440 `evaluation failure` tests — evaluation fails as expected.
- 110 `parse error` tests — input is rejected at parse time as expected.

The cost model is the Cardano **cost-model variant E** (`DefaultFunSemanticsVariantE`),
which is what `defaultCostModelParamsForTesting` selects and what the conformance
budget golden files were generated with. The full builtin cost table
(`src/plutuss/cost-table.ss`, used by `(plutuss cost)`) is auto-generated
verbatim from `builtinCostModelE.json`.

## Requirements

- [Chez Scheme](https://cisco.github.io/ChezScheme/) 10.x
- Z3 (for symbolic and refinement checks)
- `libsodium` and `secp256k1` — only when using SHA-256/BLAKE2b/Ed25519 or
  ECDSA/Schnorr builtins
- `blst` — built locally by `./build-blst.sh`, only for BLS12-381 builtins

Crypto strategy: full native FFI to `libsodium` (SHA-256, BLAKE2b, Ed25519),
`libsecp256k1` (ECDSA + Schnorr), and `blst` (all BLS12-381 G1/G2/pairing ops).
`keccak-256`, `sha3-256`, and `ripemd-160` are pure-Scheme (no clean library
exposes Ethereum-padding Keccak or OpenSSL-3-legacy RIPEMD-160 without provider
juggling).

Native libraries are discovered using common macOS and Linux names and their
FFI procedures are created lazily. Integer/list-only programs therefore run
without the optional crypto dependencies.

## Build & run

```sh
./build-blst.sh                          # build blst/libblst.dylib once

# Evaluate a program (prints the result, or `evaluation failure` / `parse error`)
chez --script plutuss.ss program.uplc
chez --script plutuss.ss -b program.uplc   # also print consumed budget
chez --script plutuss.ss -p program.uplc   # pretty-print only, no eval

# Flat (binary on-chain) codec
chez --script plutuss.ss -f program.uplc   # encode to flat, print as hex
chez --script plutuss.ss -u script.flat    # decode a .flat file to textual UPLC

# Run the full conformance suite (expects the plutus repo cloned at ./plutus)
git clone --depth 1 https://github.com/intersectMBO/plutus.git
chez --script tools/conf.ss                  # 999/999
chez --script tools/conf.ss /builtin/semantics/addInteger   # a subset
```

## Syntax DSL (build ASTs from Scheme, no string parsing)

`(plutuss dsl)` is a macro front-end: where `(plutuss frontend)` tokenizes and parses a
*string*, the `uplc` macro builds the very same named AST directly from
s-expression syntax at macro-expansion time. UPLC's textual grammar is already
list-shaped, so it maps almost 1:1 (and Chez reads `[f a]` as `(f a)`, so the
application brackets work verbatim):

```scheme
(uplc (lam x [ [ (builtin addInteger) x ] (con integer 1) ]))   ; build a named AST

;; uplc-eval / uplc-run are FUNCTIONS over a built term:
(uplc-eval (uplc [ [ (builtin addInteger) (con integer 2) ]
                   [ [ (builtin multiplyInteger) (con integer 3) ] (con integer 4) ] ]))
;; => #(con (int 14))   (evaluates via the CEK machine)

;; build once, evaluate the value:
(define applyadd1 (uplc [ (builtin addInteger) (con integer 1) (con integer 2) ]))
(uplc-eval applyadd1)        ; => #(con (int 3))
(uplc-run  applyadd1)        ; => "(program 1.1.0 (con integer 3))"
```

Because it's a macro, constant values and `constr` tags can be arbitrary Scheme
expressions; `,e` splices a Scheme-built sub-term, and `,@e` splices a Scheme
list of terms into the list-shaped positions (`case` branches, `constr` fields,
application arguments — and `List`/`Map`/`Constr` data elements):

```scheme
(uplc (con integer (* 6 7)))                       ; 42
(uplc (con data (Constr 0 (I 1) (B (hex "ab")))))  ; data literals
(uplc (con (pair integer bool) (42 #t)))           ; pair / list constants
(let ((t (uplc (con integer 42)))) (uplc [ (lam x x) ,t ]))
(let ((branches (list (uplc (lam x x)))))
  (uplc (case (constr 0 (con integer 7)) ,@branches)))
(uplc (con data (Constr 0 ,@(map (lambda (n) (list 'I n)) '(1 2 3)))))
(uplc (lam ,(gensym->unique-string (gensym)) (con unit ())))  ; computed binder name
```

Entry points: `(uplc term)`, `(uplc-program (maj min pat) term)`, `(uplc-eval term)`,
`(uplc-run term)`. Every construct produces an AST alpha-equivalent to the
string parser's output, so it feeds the same `name->debruijn` + CEK pipeline.

## Current checked UPLC → SMT compiler

The current refinement-independent compiler is `(plutuss smt compiler)`. It
ports Moist's present symbolic compiler, uses the existing Plutuss UPLC AST and
`(plutuss dsl)`, preserves exact recursive constant constructors, supports
static and symbolic execution for the 65 modeled non-crypto/non-Value
builtins, emits a structural SMT-LIB command tree, and seals checked queries
before the strict Z3 boundary. Its fixed prelude and Z3 tactic are Scheme
S-expressions—not opaque SMT-LIB text.

See [docs/SMT_COMPILER.md](docs/SMT_COMPILER.md) for the complete API,
architecture, Flat-versus-text constant boundary, supported builtins,
optimizations, examples, and porting guide.

Recursive UPLC is evaluated with the same explicit fuel as the rest of the
symbolic CEK machine. Fixpoint combinators are therefore unrolled into guarded
SMT expressions; the compiler does not emit UPLC lambdas as native SMT
recursive functions. A satisfiable model is a concrete path within that
frontier, while an unsatisfiable result covers only the selected fuel.

## Legacy symbolic compiler

The APIs below describe the repository's older `(plutuss compile)` /
`(plutuss smt)` stack. They remain separate from the current checked compiler.
The refinement checker does not import or trust this legacy stack, and the
convenience `(plutuss)` aggregate does not re-export it.

`(plutuss compile)` is a **denotational compiler** from UPLC to SMT-LIB, and
`(plutuss smt)` is its target. Together they let you *prove* facts about a
validator for **all** inputs (or *find* an input meeting a goal), instead of
evaluating it on one concrete input.

`(plutuss smt)` is a small SMT-LIB v2 AST whose centrepiece is a **universal
value sort `Val`** — one datatype covering every first-order UPLC value
(`VInt`/`VBytes`/`VString`/`VBool`/`VUnit`/`VData`/`VList`/`VDataList`/
`VPairDataList`/`VPair`/`VPairData`/`VArray`/`VConstr`/BLS elements).
ByteStrings are `Bytes = (Seq Int)` with a `bytes_valid` well-formedness
predicate; Plutus `Data` is the sort `Data`, and builtin lists are datatypes
(`ValList`/`DataList`/`DataPairList`) so head/tail/null/chooseList are native
selectors. Higher-order values (closures, thunks, partial builtins) are not in
`Val` — the compiler keeps them structural at Scheme-eval time.

`(plutuss compile)` is a fuel-bounded **normalisation-by-evaluation** interpreter
— a structural clone of the big-step CEK evaluator — over the symbolic value
domain `SymVal`. Its result is a list of guarded outcomes:

* `ok pc value` — the term returns `value` under path condition `pc`.
* `error pc` — the precise UPLC error condition: type mismatch, division by
  zero, head-of-nil, out-of-range tag, and so on.
* `timeout pc` — the fuel bound was exhausted on that path.

Because outcomes are path-conditioned, one compiled result describes the whole
input space at once. Lazy symbolic branches are kept as separate guarded
outcomes, and branching on symbolic data becomes SMT conditions over those
outcomes rather than a Scheme-level fork.

It is a faithful Scheme port of the Lean development
[`utxo-company/moist`](https://github.com/utxo-company/moist)
(`Moist/SMT/Basic.lean` and `Moist/SMT/UPLC.lean`): `eval-sym`/`apply-sym`/
`force-sym`/`case-sym` mirror the machine transitions one-for-one, closures are
defunctionalized exactly as the CEK does (they never appear in the emitted SMT),
and unbounded recursion is handled by `fuel`.

```scheme
(import (chezscheme))
(library-directories (list "src"))
(import (plutuss smt) (plutuss compile))            ; FFI-free: no native crypto

;; Build UPLC terms directly (de Bruijn; Var 1 = the first symbolic input).
(define (intC n)   (vector 'con (cons 'integer n)))
(define (b2 op x y)(vector 'app (vector 'app (vector 'builtin op) x) y))

;; validator  0 <= x*x  (one symbolic integer input, x = Var 1)
(define validator
  (b2 'lessThanEqualsInteger (intC 0) (b2 'multiplyInteger (vector 'var 1) (vector 'var 1))))
(define c (uplc-symbolic-compile 10 (list (cons "x" 'integer)) validator))

;; prove it for ALL x by refuting "it returns false":
(z3-check (compiled->smtlib c (lambda (r) (goal-returns-bool r #f))))   ; => unsat

;; or solve for a witness — find x with  equalsInteger 10 (addInteger 5 x) = true:
(define c2 (uplc-symbolic-compile 10 (list (cons "x" 'integer))
             (b2 'equalsInteger (intC 10) (b2 'addInteger (intC 5) (vector 'var 1)))))
(z3-check (compiled->smtlib c2 (lambda (r) (goal-returns-bool r #t))))  ; => sat  (x = 5)
```

`uplc-symbolic-compile fuel inputs term` returns a compiled result; a **goal**
maps that result to SMT assertions, and `compiled->smtlib` emits the runnable
script. The goal builders are `goal-returns-bool`/`goal-returns-int`/
`goal-equals-v` (the value equals a target), `goal-succeeds`/`goal-errors`,
and `goal-indeterminate` (fuel timeout). `z3-check` returns `'sat` (a witness —
recover the model with `z3-model`/`run-z3`), `'unsat` (no such input), or
`'unknown`. Scripts mirror Moist: unlabelled assertions, `(check-sat)`, and
`(get-model)`. Before rendering, final assertions pass through the Boolean
normalizer proved against Moist's executable SMT semantics; it removes neutral
constants, double negations, and Boolean `ite` wrappers without using rewrites
that would hide an undefined or ill-sorted operand.

**Builtin coverage.** Precise SMT for integer ops (incl. floor/trunc div & mod),
bytestring ops including slicing, lexicographic comparison and indexing, string
ops, `ifThenElse`/`chooseUnit`/`trace`, pairs, lists, arrays, `Data`
constructors/destructors, value builtins, bitwise bytestring builtins,
`integerToByteString`/`byteStringToInteger`, `expModInteger`, hashes,
signatures, and BLS operations. Operations without native SMT definitions are
represented with uninterpreted functions plus the same guard/error conditions as
the current Moist model. Constant literals are first-order too
(`Integer`/`Bool`/`ByteString`/`String`/`Unit`/`Data` and list/pair/array
flavours), so they compose with symbolic builtins. Lambda, delay, force, apply,
`constr`, and `case` are supported; `case` dispatches on symbolic
`Bool`/`Integer`/list/pair/constr scrutinees by guarded outcomes.

**Partiality** is carried in `err`, never as a partial meaning, so the divide
builtins contribute `y = 0` to `err` and `(x*y)/y = x` is provable only once
`y ≠ 0` is assumed.

**Bounded recursion.** A recursive validator (built with the Z combinator)
unrolls up to the fuel budget. Within the unrolled depth, z3 can prove or refute
the requested property; beyond it the result contains `timeout` outcomes, so
`goal-indeterminate` can be used to ask whether some input is beyond the current
horizon. More fuel gives a deeper frontier. `prove-sum.ss` also shows the usual
induction pattern: abstract the recursive call as a symbolic input carrying the
induction hypothesis, then prove the one-step body for all inputs.

A builtin is identified by its UPLC name. A `(builtin desc)` node may carry a
real `(plutuss builtins)` descriptor (from the parser/`uplc` DSL, read via record
reflection) or a plain name string/symbol (for FFI-free programmatic use); both
work. Because it needs none of the native-crypto builtins, `(plutuss compile)`
imports neither `(plutuss builtins)` nor any FFI — it runs anywhere z3 is on
`PATH`.

### Examples & tools

```sh
chez --script example-symbolic.ss          # the worked suite (ported from moist's
chez --script example-symbolic.ss --emit   #   Test/Symbolic/Examples.lean), 15 cases
chez --script example-advanced-symbolic.ss # richer examples: Data, arrays, dynamic Val,
                                           #   bytestring constraints, hash congruence
chez --script prove-sum.ss                 # bounded model checking + an unbounded
                                           #   proof by induction (forall x. sum x >= 0)
chez --script example-find.ss              # higher-order recursive `find` over SOP
                                           #   List/Maybe, proved for ALL inputs

chez --script tools/z3.ss --demo           # a few example validators -> z3
chez --script tools/z3.ss --smt2 query.smt2  # run z3 on a raw SMT-LIB file
chez --script tools/test-smt-normalize.ss  # query-normalizer regression checks
```

## Refinement verification

`(plutuss refine)` is a new exact-inlining refinement checker built only on the
current checked SMT compiler. It has no compatibility layer for the removed
`define-upred`, old `define/refined` declaration shape, global predicate
registry, summary markers, or raw SMT escape hatches.

The replacement frontend and obligation engine are implemented. Lean now proves
CEK-input-to-SMT representability for the exact declaration family emitted by
this API. Universal success still fails closed until production symbolic
outcome coverage is proved: an otherwise discharged contract reports
`inconclusive` with that `proof-unavailable` soundness gate. Genuine SAT/CEK
counterexamples remain reportable. There is no switch to bypass the remaining
gate; see the implementation plan below.

Import the ordinary DSL alongside the refinement facade. Function bodies,
predicate bodies, clause arguments, refined calls, and non-refinement programs
all use the same `uplc` syntax and the same AST:

```scheme
(import (plutuss dsl)
        (plutuss refine)
        (plutuss smt compiler))

(define-refinement (non-negative? (x integer))
  (force
   [[[(force (builtin ifThenElse))
      [(builtin lessThanInteger) x (con integer 0)]]
     (delay (con bool #f))]
    (delay (con bool #t))]))

(define-refinement (same? (x integer) (y integer))
  [(builtin equalsInteger) x y])

(define/refined (identity (x integer))
  #:requires ((non-negative? x))
  #:returns (result integer)
  #:ensures ((same? result x))
  #:total
  x)

(define result (verify-refined identity))
(display-refinement-report result)
```

A refinement predicate holds only when ordinary UPLC evaluation succeeds with
exactly `Bool true`. False, runtime error, insufficient symbolic discharge,
and successful non-Boolean values do not satisfy a clause. Before a predicate
can become an assumption, the checker independently verifies that it is total
and Boolean on its declared first-order argument kinds. Every use site also
checks the complete predicate application—not merely its arguments—at the
actual clause fuel.

The total-function verifier checks domain non-vacuity, body error and fuel
frontiers, exact successful-result kind, and every relational postcondition.
`#:may-error` is supported when `#:ensures` is empty: errors are permitted, but
fuel frontiers and wrong successful-result kinds still fail. Relational
postconditions on `#:may-error` are rejected until the standalone checked
compiler has a proved success-gated consumer endpoint. `#:errors-when` checks
both sides of a total Boolean error-domain predicate; the true side must have
no successful result and the false side must not error. An empty error domain
is valid.

Use `#:fuel n` after an explicit `#:total`, `#:may-error`, or
`#:errors-when (...)` clause to capture a reproducible per-definition symbolic
budget.

`refined-call` always means exact ordinary UPLC application:

```scheme
(define/refined (identity-twice (x integer))
  #:requires ((non-negative? x))
  #:returns (result integer)
  #:ensures ((same? result x))
  #:total
  (refined-call identity (refined-call identity x)))
```

There is deliberately no call mode. Contract summaries and structural
induction require a separate certificate-composition design and are not
silently approximated by the shipped API.

### Multi-contract refinement workflows

Production Cardano applications normally coordinate several validators or
policy stages. Named invariant bundles let those definitions share one
auditable predicate inventory without changing their clauses or symbolic
meaning:

```scheme
(define counts
  (make-refinement-invariant-bundle 'counts (list non-negative?)))
(define limits
  (make-refinement-invariant-bundle 'limits (list positive?)))
(define treasury-inputs
  (compose-refinement-invariant-bundles
   'treasury-inputs (list counts limits)))

(define authorize-case
  (make-refinement-case
   'authorize-batch treasury-batch-decision
   (list
    (make-refinement-invariant-use 'requires treasury-inputs)
    (make-refinement-invariant-use 'ensures treasury-decision))))

(define workflow
  (make-refinement-workflow
   'treasury-batch (list authorize-case commit-case)))
(define workflow-result (verify-refinement-workflow workflow))
```

A bundle contains exact existing predicate descriptor identities, not labels,
instantiated clauses, or replacement theorems. Case construction checks
two-way identity coverage against the bound definition's `#:requires`,
`#:ensures`, and `#:errors-when` predicates. Clause arguments and repeated
applications remain owned and verified by that definition. Composition is
ordered and rejects empty inventories, overlaps, duplicate identities, and
ambiguous name reuse.

A workflow has at least two uniquely named cases targeting distinct definition
descriptors. It verifies every case, left to right, through one shared verifier.
Its conservative aggregate order is `invalid`, `counterexample`,
`dependency-failed`, `inconclusive`, `vacuous`, then `verified`; a witnessed
violation therefore remains visible even if another case has a dependency
failure.

An explicit interface entailment can check one producer-to-consumer handoff:

```scheme
(define state-handoff
  (make-refinement-interface-entailment
   'state-handoff workflow produce-state-case consume-state-case
   '((state . next-state)
     (config . config))))

(define verifier (make-refinement-verifier))
(define workflow-result
  (verify-refinement-workflow workflow verifier))
(define handoff-result
  (verify-refinement-interface-entailment
   state-handoff workflow-result verifier))
```

The association list maps every consumer input to one distinct producer input
or result, in exact declared kinds, and must use the producer result.
The generated obligation asks whether the producer's declared pre/post
interface entails the wired consumer preconditions; only a `verified` result
would establish that limited claim. Wiring is applied lexically, so nested
target lambdas cannot capture producer variables. Source, target, and synthetic
bridge results remain separate in evidence, and a bridge counterexample is
labeled an unreplayed `interface-gap-model` only when it originates in the
wired target consequent. A source-assumption totality failure is instead an
`interface-assumption-invalid-model` and makes no entailment conclusion.

Version 1 requires distinct source and target cases. Self-loop or same-case
invariant preservation is outside this cross-interface feature and needs a
separately reviewed extension.

This logical predicate entailment does not establish validator execution, UTxO
continuity, value or token conservation, `ScriptContext` facts, artifact
identity, concrete CEK replay, or liveness. Those properties must be explicit
in separately justified models. Until the production symbolic-coverage theorem
lands, an otherwise discharged bridge remains honestly `inconclusive`.

`refinement-evidence-sexp`, `refinement-evidence-string`, and
`write-refinement-evidence` provide a canonical S-expression containing every
case, obligation, retained model, and limitation. Repeated serialization of
the same sealed result is byte-identical; solver output is not bound, so this
does not claim cross-run reproducibility. Queries are never serialized.
Definition evidence labels its `backend-status`; workflow evidence separately
labels its `aggregate-status`, ordered case statuses, and independent-case
scope. Counterexample models are distinguished from input-domain witness
models, labeled `violation-model`, and given replay status `not-run`; no
cross-case theorem, artifact, or concrete-CEK provenance is invented. An
evidence `fingerprint` is only its subject descriptor's diagnostic,
non-cryptographic FNV-1a content identifier, not an identity or digest of the
solver run, proof, evidence, security claim, or deployable artifact. The
existing human `refinement-report` is unchanged.

Descriptors and verification results are sealed immutable records, and only
the verifier owns result constructors. Checked SMT artifacts are also sealed
and opaque, so record reflection cannot recover
and mutate the solver text after validation. `refined-function-term` and
`refined-apply` return ordinary UPLC for deployment through the normal DSL/CEK
path.

The Cardano-shaped executable examples remain decoded scalar kernels:
[the treasury workflow](example-refinement-workflow.ss) demonstrates
independent preparation/commit cases with an exact rejection partition, while
[the batched-order workflow](example-refinement-batched-order.ss) demonstrates
explicit route-interface entailment and a semantically swapped credential
wiring. They assume that an enclosing validator already decoded and
authenticated their fields; neither script models `ScriptContext`, Cardano
`Value`, UTxO continuity, or deployed validators.

See [docs/REFINEMENT_TYPES.md](docs/REFINEMENT_TYPES.md) for the complete
semantic contract, implementation plan, obligation matrix, limitations, and
test strategy. Run the executable examples and dedicated tests with:

```sh
chez --script example-refinement.ss
chez --script example-refinement-workflow.ss
chez --script example-refinement-batched-order.ss
Test/Refine/run.sh
```

## Flat (binary) codec

`(plutuss flat)` implements the bit-level **flat** serialization defined by the
Plutus Core specification — the on-chain encoding for Plutus scripts. It encodes
de-Bruijn programs MSB-first: 7-bit-chunked naturals, zigzag-encoded integers,
byte-aligned 255-byte-chunked byte arrays, 4-bit term tags, 7-bit builtin tags,
bit-prefixed type-tag/term lists, and a `0…01` filler. `data` constants are
nested CBOR (`serialiseData`-compatible encode + a full PlutusData CBOR decoder).

It is validated three ways:

- The reference byte vectors (`(error)` → `01000061`, `(con unit ())` →
  `0100004981`, `(builtin addInteger)` → `0100007001`, `(con integer 42)` →
  `010000481501`) all match.
- **All 78 real Cardano mainnet `.flat` scripts** bundled with plutuz decode and
  **re-encode byte-for-byte identically**.
- Every flat-serialisable conformance program round-trips
  `text → deBruijn → flat → deBruijn` up to alpha-equivalence (763/763; the rest
  hold non-serialisable constant types — BLS elements, arrays, Values — which the
  reference encoder rejects too). Zero codec mismatches.

## Pipeline

```mermaid
flowchart LR
  src["UPLC source"] --> lex["lexer<br/>tokenize"]
  lex --> parse["recursive-descent<br/>parser"]
  parse -->|"parse error"| pe["parse error"]
  parse --> db["name → deBruijn<br/>scope resolution"]
  db -->|"free var"| ef["evaluation failure"]
  db --> cek["CEK machine<br/>compute / return"]
  cek -->|"error / type mismatch"| ef
  cek --> budget["ExBudget<br/>steps + builtin costs"]
  cek --> discharge["discharge value<br/>→ result term"]
  discharge --> pp["pretty printer"]
```

The runner `tools/conf.ss` replicates the official `compareAlphaEq`: it parses
both the produced and expected programs to de-Bruijn terms and compares
structurally (ignoring binder names), and compares the budget exactly.

## Module structure

The implementation is a set of R6RS libraries under `src/plutuss/`, with an
aggregate `(plutuss)` (`src/plutuss.ss`) that re-exports the public API.
There is no `(load …)`: callers set the library directory and import:

```scheme
(import (chezscheme))
(library-directories (list "src"))
(import (plutuss))        ; or import individual sub-libraries
```

```mermaid
flowchart TB
  base["(plutuss base)<br/>errors · names · hex · byte utils · i64/sat · utf8"]
  value["(plutuss value)<br/>multi-asset Value ops"]
  cbor["(plutuss cbor)<br/>PlutusData CBOR encode/decode"]
  cost["(plutuss cost)<br/>ExMem · costing algebra · variant-E table · arity"]
  state["(plutuss state)<br/>execution budget + environment"]
  builtins["(plutuss builtins)<br/>all builtin groups + eval-builtin + FFI (crypto, blst)"]
  machine["(plutuss machine)<br/>CEK loop · contexts · discharge"]
  frontend["(plutuss frontend)<br/>lexer · parser · name→deBruijn"]
  output["(plutuss output)<br/>pretty printer · alpha-eq comparison"]
  flat["(plutuss flat)<br/>flat binary codec"]
  dsl["(plutuss dsl)<br/>uplc macro front-end"]
  smt["(plutuss smt)<br/>SMT-LIB v2 AST · universal value sort V · serializer · z3 bridge"]
  compile["(plutuss compile)<br/>symbolic NbE evaluator · guarded outcomes · UPLC→SMT"]

  base --> value --> cost --> state --> builtins --> machine --> dsl
  base --> cbor --> builtins
  builtins --> frontend --> dsl
  builtins --> output --> dsl
  cbor --> flat
  base --> smt --> compile
```

The builtin groups (arithmetic/bytestring/string/list, data, bitwise, value,
crypto, BLS) live inside `(plutuss builtins)` so they share helpers without a
mutable global dispatcher; `eval-builtin` composes them with explicit `or`.

`(plutuss smt)` and `(plutuss compile)` form a self-contained, FFI-free
verification stack that depends only on `(plutuss base)`: the symbolic compiler
identifies builtins by name (reading a real descriptor's name/arity/forces by
record reflection when one is present), so it never imports the native-crypto
`(plutuss builtins)`. They are also re-exported from the `(plutuss)` aggregate.

## Notes on tricky conformance details

- **Cost model = variant E.** Several builtins differ from older variants — e.g.
  `divideInteger`/`modInteger` use `above_and_below_diagonal` with `c11=960`, and
  the Value builtins have distinct params. The whole table is generated from the
  JSON so it stays exact.
- **String size measure.** Cost-relevant string arguments use
  `TextCostedByByteLength`: the size is `utf8_byte_length quot 4`, not character or
  byte count.
- **`shiftByteString` / `rotateByteString`** fail (evaluation failure) when the
  shift amount does not fit in a signed `Int64`.
- **BLS scalars** for `scalarMul` / `multiScalarMul` are bounded to 4096 bits
  (64 words); out-of-range scalars are an evaluation failure.
- **`unValueData`** strictly validates sorted, non-zero, non-empty, ≤32-byte keys.
- **Budget arithmetic** uses saturating i64 ops; the consumed budget is clamped to
  `maxBound :: Int64` per dimension, matching the reference.
```
