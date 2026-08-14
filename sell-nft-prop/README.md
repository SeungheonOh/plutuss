# SellNFT existential acceptance benchmark

This directory runs the raw Plutus V2 `sell_nft.flat` artifact from
`input-output-hk/CardanoLedgerApiBlaster` at commit
`5dab3c43f042b8735b6d067223baaa8d32ed28a1`.

The query is:

    exists context : Data.
      sellNFT(fixedSellDatum, fixedUnusedRedeemer, context) succeeds

There is exactly one symbolic declaration: the raw `ScriptContext` `Data`.
It does not provide a context fixture, a Ledger API schema constraint, or a
Data/list size constraint. After the checked compiler accepts the declaration,
the runner removes its one recursive `data_valid` assertion. Plutuss represents
bytes as `Seq Int`; that assertion only constrains every byte element to
`0..255`, because the recursive `Data`, `DataList`, and `DataPairList` shapes
are already SMT datatypes. Removing it over-approximates ByteString values:
`unsat` remains sound, while a `sat` model must have its byte ranges checked or
be replayed concretely. The public compiler fuel remains 1,800, matching the
source repository's `#prep_uplc` setting.

The sale datum is ground because the raw V2 validator has three arguments,
not one: datum, redeemer, and context. It uses a public-key seller address and
price zero. Static inspection confirms that the redeemer argument is unused.

Run from the repository root:

    CHEZSCHEMELIBDIRS=src chez --script \
      sell-nft-prop/run-exists-input.ss sell-nft-prop/sell_nft.flat

The runner submits one complete SMT-LIB query to exactly one Z3 process. It
does not use the convenience SAT/model API because that API starts a second
process to fetch the model.

## Observed run

The final one-process run compiled the 730-byte Flat program in 20 ms,
recognized three recursion points, and emitted 131,535 bytes of non-constant
SMT-LIB. The single Z3 process returned `sat` with a model in 23 ms; total
wall-clock time, including Chez startup and compilation, was 0.71 seconds.
The model's only byte string contains 28 copies of integer 17, so this model
does not exploit the relaxed byte range.

The investigation also found and fixed a compiler correctness bug. Flat UPLC
constants of type `(list data)` and `(pair data data)` were incorrectly lowered
to generic constant containers. As a result, `listData` and `constrData` could
fail in SMT even when the concrete CEK accepted the same Flat program. Flat and
text normalization now both preserve the UPLC `BuiltinType`-directed runtime
containers.

Differential checks use a concrete, Ledger-shaped one-output context paying the
fixed zero-price seller. The raw CEK, native-recursion evaluator, and old
bounded evaluator all accept it, including at compiler fuel 250. At fuel 1,800
the ground query simplifies to `true`. Therefore the former unconditional
failure was constant normalization, not budget exhaustion.

With the constant bug fixed but the recursive byte-range assertion retained,
the same one-symbol query compiled in 18 ms to 131,621 bytes and Z3 still timed
out after 90 seconds. Removing only that assertion makes it return `sat`
immediately. This isolates the previous post-fix solver failure to the
recursive `Data`/`Seq Int` validity traversal, not UPLC recursion or CEK fuel.
