# Reading the emitted CIP-143 SMT

These files are generated from the production WSC validator with native SMT
recursion enabled and CEK fuel 250. They contain a `validator succeeds` query,
not the programmable-token negative-property query.

## Files

- `unconstrained-symbolic-validator.raw.smt2` is the exact status-only input
  sent to Z3. It is 82,046,596 bytes.
- `unconstrained-symbolic-validator.readable.smt2` is the same query with
  whitespace added and external names consistently alpha-renamed from encoded
  names such as `$u$116_111_...` to names such as `|user::token_name|`.
- `fixed-1-2-2-validator.raw.smt2` and
  `fixed-1-2-2-validator.readable.smt2` are the corresponding fixture-free
  fixed-cardinality comparison: one input, two reference inputs, and two
  outputs.
- `unconstrained-symbolic-validator.smart-merge.raw.smt2` is regenerated with
  the compiler's redundant outcome-merging patterns removed. It is 53,005,537
  bytes.
- `unconstrained-symbolic-validator.smart-merge.exact-cse.smt2` additionally
  aliases cascading, byte-identical DAG bindings as a diagnostic post-pass.
  It is 48,563,837 bytes. This pass is not part of the compiler.

Both readable queries were accepted by Z3. The fixed query returned `sat`; the
unconstrained query parsed and ran until its deliberately short 10-second
timeout.

## Exact domain of the unconstrained dump

The outer `ScriptContext` constructor is still assembled outside UPLC so the
validator receives the intended top-level argument layout. Its transaction
inputs, reference inputs, outputs, transfer proofs, withdrawal-index lists,
owner-index lists, and mint-proof lists are arbitrary inductive `DataList`
values. Their cardinalities are unbounded in SMT.

The diagnostic query removes all `data_bounded` and `dlist_bounded`
assumptions and does not inject the Ledger/WSC schema predicates. It also
defines `bytes_valid_bounded` as `true`. The small scalar ranges used to build
the surrounding context—fee, mint quantity, reference index, and datum-map
slot count—remain present. Thus this isolates arbitrary transaction/proof
`Data` without disconnecting the validator from its `ScriptContext` argument.

## Reading order

Line references below refer to `unconstrained-symbolic-validator.readable.smt2`.

1. Lines 3–20 define `Data`, `DataList`, `Val`, and the other base SMT
   datatypes.
2. Lines 341–348 define `NativeRecResult`, `NativeFuel`, and the functions that
   derive structural recursion fuel from lists.
3. Lines 357–388 declare the symbolic context leaves. In particular:

   ```smt2
   (declare-const |user::ledger_tx_inputs_1| DataList)
   (declare-const |user::ledger_tx_reference_inputs_2| DataList)
   (declare-const |user::ledger_tx_outputs_3| DataList)
   ```

4. Lines 389–1241 contain the native recursive group. Names beginning with
   `$rec$` are UPLC fixed points extracted and emitted through
   `define-funs-rec`. Each returns `NativeOk`, `NativeError`, or
   `NativeTimeout`.
5. Lines 1242–1296 contain the remaining scalar assertions and the equality
   assembling the outer `ScriptContext`. Calls to `bytes_valid_bounded` here
   are semantically `true`, because its diagnostic definition is unconditional.
6. Line 1297 begins the compiler-generated CEK outcome assertion. It occupies
   the rest of the file through line 1,158,755, followed by `check-sat`.

The beginning of that assertion already shows the validator selecting a
reference input and decoding its nested constructors:

```smt2
(assert
  (let ((|moist.dag.0|
          (dlist_drop |user::ledger_params_reference_index_28|
                      |user::ledger_tx_reference_inputs_2|)))
  (let ((|moist.dag.1| (dhead |moist.dag.0|)))
  (let ((|moist.dag.2| (dataConstrFields |moist.dag.1|)))
  ...
```

The `moist.dag.*` bindings preserve shared subexpressions. They do not
represent UPLC recursion; the `$rec$...` definitions do.

## Where the size is

The exact raw query has 177 SMT commands. Its final compiled assertion alone
is 81,941,096 bytes—99.87% of the entire 82,046,596-byte file. The compact
domain declarations and assertions are therefore not the source of the size.

Counts inside the exact query:

| Construct | Occurrences |
|---|---:|
| DAG `let` bindings | 435,721 |
| `ite` branches | 834,225 |
| `and` applications | 1,448,480 |
| `or` applications | 181 |
| `DConstr` tests | 213 |
| `DNil` tests | 484 |

The 1/2/2 fixed-cardinality query is only 165,797 bytes. Its known constructor
spines let the compiler discard most decoder success/error alternatives before
rendering SMT; external solver constraints cannot provide that compile-time
specialization.

## Repetition investigation

Run the structural analyzer with:

```sh
python3 cip-143-prop/analyze-smt-repetition.py \
  cip-143-prop/smt-artifacts/unconstrained-symbolic-validator.raw.smt2
```

The original final assertion contains 435,683 DAG bindings. There are 405,990
distinct byte-exact right-hand sides, so ordinary one-pass CSE can remove at
most about 4.0 MB directly. Resolving aliases transitively exposes more exact
duplicates and reduces the complete query from 82,046,596 to 57,115,846 bytes.
A 30-second Z3 run nevertheless has essentially the same memory use and still
times out, which indicates that this is primarily serialization and parsing
compression. Z3 reconstructs effectively the same logical formula.

The compiler itself was producing two avoidable patterns before the DAG pass:

1. successful outcome paths were merged as `(ite path true rest-path)` rather
   than the equivalent `(or path rest-path)`;
2. symbolic Boolean cases were converted to `(ite condition 1 0)` and then
   immediately compared with 0 or 1.

It also only recognized identical atomic outcome values, so identical compound
values could acquire unnecessary conditional wrappers. Removing those patterns
reduces the actual compiler output to 53,005,537 bytes: 320,698 DAG bindings,
35.4% fewer total bytes than the original, and roughly 26% fewer bindings. The
diagnostic cascading CSE pass then reaches 48,563,837 bytes.

The optimized query still times out after both 30 and 90 seconds. Almost all of
its remaining bindings fall into only 199 parameterized operator shapes, but
their arguments are different symbolic values and path conditions. Those are
repeated templates, not identical subexpressions. Replacing them with SMT
`define-fun` macros would make the file shorter but would not remove the branch
cross-product Z3 must reason about. A solver-oriented improvement therefore
needs to keep decoder/evaluator alternatives behind function boundaries or
change how conditional outcomes are represented, rather than only deduplicate
the rendered text.
