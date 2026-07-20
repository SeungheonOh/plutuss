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

## Legacy symbolic execution and refinement layer

The APIs below describe the repository's older `(plutuss compile)` /
`(plutuss smt)` stack, which the existing refinement layer still uses. They are
kept for compatibility and are separate from the current checked compiler
above.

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

## UPLC-predicate refinement checks

`(plutuss refine)` layers a small refinement checker on top of the symbolic
compiler. Refinement predicates are themselves UPLC terms: a predicate holds
only when symbolic UPLC evaluation succeeds with `Bool true`. Returning
`false`, erroring, timing out, or returning a non-Boolean value is treated as a
refinement violation.

The checker is FFI-free and uses the symbolic compiler's guarded outcomes
directly:

```scheme
(import (plutuss refine))

(define-upred notZero
  ((x integer))
  [[[(force (builtin ifThenElse))
     [[(builtin equalsInteger) x] (con integer 0)]]
    (con bool #f)]
   (con bool #t)])

(define/refined safeDiv
  ((x integer)
   (y integer #:where (notZero y)))
  #:returns (r integer)
  [[(builtin divideInteger) x] y])

(define result (verify/refine safeDiv))
(display-refinement-report result)
```

For each refined function, z3 checks that the input predicates are satisfiable,
the body cannot error or run out of fuel under those predicates, the result has
the declared first-order type, and every return predicate holds. Because
predicates are UPLC, constructor predicates compose with normal symbolic
branching:

```scheme
(define-upred isJust
  ((m anyV))
  (case m
    (con bool #f)
    (lam v (con bool #t))))

(define/refined fromJust
  ((m anyV #:where (isJust m)))
  #:returns (v anyV)
  (case m
    (error)
    (lam v v)))
```

Predicates may call other registered predicates, including themselves. Calls are
resolved when the predicate is evaluated, so forward and mutually recursive
definitions work as long as every predicate has been registered before
verification. Recursive evaluation is bounded by predicate fuel; exhausting the
bound produces the usual predicate timeout violation. `#:fuel` sets a bound for
an individual predicate.

For example, `sorted` recursively checks both ordering and the otherwise-erased
element kind of a builtin constant list:

```scheme
(define-upred sorted
  ((xs list))
  #:fuel 160
  (case xs
    (lam x
      (lam rest
        (case rest
          (lam y
            (lam ignored-tail
              (force
               [[[(force (builtin ifThenElse))
                  [(builtin lessThanEqualsInteger) x y]]
                 (delay (sorted rest))]
                (delay (con bool #f))])))
          [(builtin equalsInteger) x x])))
    (con bool #t)))

(define/refined keep-sorted
  ((xs list #:where (sorted xs)))
  #:returns (r list #:where (sorted r))
  xs)
```

Predicate arguments and UPLC lambda binders shadow registered predicate names,
and predicate calls must be fully applied.

Without `#:decreases`, recursive predicates retain the fueled semantics above:
they are useful for bounded checks, but proof cost grows with the amount of
unrolling. For a structural theorem, identify the list argument that strictly
decreases:

```scheme
(define-upred integerList
  ((xs list))
  #:decreases xs
  (case xs
    (lam head
      (lam tail
        (force
         [[[(force (builtin ifThenElse))
            [(builtin equalsInteger) head head]]
           (delay (integerList tail))]
          (delay (con bool #f))])))
    (con bool #t)))
```

Structural proof mode unfolds the current constructor once and represents the
predicate on an unknown tail as a compact SMT Boolean atom. It reduces any
constructor prefix built by the function, then stops at the first symbolic
tail. This makes the proof obligation depend on the function body rather than
the input length.

Recursive refined functions use the matching `define/refined-rec` and `recur`
forms:

```scheme
(define/refined-rec sort
  ((xs list #:where (integerList xs)))
  #:decreases xs
  #:returns (result list #:where (sorted result))
  (case xs
    (lam head
      (lam tail
        (refined-call #:summary insert head (recur tail))))
    (con (list integer) ())))
```

`recur` is accepted only when its declared decreasing argument is a tail bound
by a `case` on the original list (or a nested tail). The verifier checks one
body layer under the induction hypothesis supplied by the recursive summary;
a same-size recursive call is rejected before SMT solving. The generated UPLC
term remains an ordinary call-by-value fixed point for execution.

The current structural checker is intentionally narrow: the measure must be a
builtin constant-list argument, recursive calls must use syntactically tracked
tails, and structural predicate helpers must form an acyclic dependency graph
(self recursion is allowed). Arbitrary measures and mutually recursive
structural predicate groups need a stronger termination checker.

`example-refinement-sort.ss` remains the fueled, length-at-most-two example.
`example-refinement-sort-unbounded.ss` proves insertion sort total and sorted
for every finite integer list, then executes the generated UPLC on lists through
length 50. On the reference development machine the entire proof and runtime
regression complete in under a second and stay below 100 MB RSS.

Refined functions compose with `refined-call`. Calls inline the callee's exact
UPLC body by default, so the caller can use every relationship exposed by the
implementation:

```scheme
(define/refined composed
  ((x integer #:where (notZero x)))
  #:returns (r integer)
  (refined-call safeDiv x (con integer 1)))
```

Summary mode can be selected explicitly when modular verification is preferred.
It proves the callee once, checks its argument types and input predicates at the
guarded call site, and constrains a fresh result with the callee's declared return
type and predicates:

```scheme
(refined-call safeDiv x y)             ; exact UPLC body, the default
(refined-call #:inline safeDiv x y)    ; exact UPLC body explicitly
(refined-call #:summary safeDiv x y)   ; summarized contract
```

Inline calls expose implementation-specific relationships and increase symbolic
expansion. They do not create a callee verification dependency; the inlined body
is checked directly as part of the caller.

Calls written with a fully applied `refined-function-term` remain compatible and
are summarized as well. The term itself is still executable UPLC outside the
verifier. Callee verification is a dependency of the caller, so a false or
unverified callee contract cannot be used as an assumption.

Return predicates may relate the result to input arguments. This is required
for modular Boolean checkers whose `true` branch establishes a fact used later:

```scheme
(define-upred positiveWhenTrue
  ((ok bool) (x integer))
  (case ok
    (con bool #t)
    [(builtin lessThanInteger) (con integer 0) x]))

(define/refined is-positive
  ((x integer))
  #:returns (ok bool #:where (positiveWhenTrue ok x))
  [(builtin lessThanInteger) (con integer 0) x])
```

Partial functions can be specified explicitly. `#:may-fail` allows UPLC `error`
paths while still checking every successful return:

```scheme
(define/refined divide-may-fail
  ((x integer) (y integer))
  #:returns (q integer)
  #:may-fail
  [(builtin divideInteger) x y])
```

`#:fails-when` is stronger: the function must fail when the UPLC predicate is
true, and, unless `#:may-fail` is also present, the verifier still proves there
are no error paths outside the listed failure conditions:

```scheme
(define-upred isZero
  ((x integer))
  [(builtin equalsInteger) x (con integer 0)])

(define/refined divide-must-fail-on-zero
  ((x integer) (y integer))
  #:returns (q integer)
  #:fails-when (isZero y)
  [(builtin divideInteger) x y])
```

Run the self-checking refinement examples with:

```sh
chez --script example-refinement.ss
chez --script example-refinement.ss --verbose
chez --script example-refinement-usecases.ss
chez --script example-refinement-usecases.ss --verbose
chez --script example-refinement-complex-predicates.ss
chez --script example-refinement-complex-predicates.ss --verbose
chez --script example-refinement-branching.ss
chez --script example-refinement-branching.ss --verbose
chez --script example-refinement-direct-calls.ss
chez --script example-refinement-recursive-predicates.ss
chez --script example-refinement-sort.ss
chez --script example-refinement-sort-unbounded.ss
chez --script example-refinement-contract.ss
chez --script example-refinement-contract.ss --verbose
```

Refinement declarations use the same `uplc` and `define-uplc-syntax` expansion
system as `(plutuss dsl)`. The shared syntax layer emits symbolic builtin names,
so refinement-only programs remain FFI-free and run anywhere z3 is installed.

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
