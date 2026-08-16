# SMT audit for the explicit-asset WSC query

## Scope

The executable query runs exactly one production program:

```text
generated/scripts/unapplied/prod/programmableLogicGlobal.json
```

It applies the protocol-parameters currency symbol and executes the
`TransferAct` rewarding/withdrawal-zero path. It does not execute the base
spending validator, an owner script, a transfer-logic script, a minting script,
the directory validator, or any other transaction script.

With the default cardinality settings, the negative-space obligation is:

```text
exists context, policyId, tokenName.
  boundedLedger/WSCStructuralDomain_5_5_5(context)
  and programmableLogicGlobal(protocolParamsCS, context) succeeds
  and productionCoherentProgrammablePolicy(context, policyId)
  and inputAtBase(context, policyId, tokenName)
        + signedMint(context, policyId, tokenName)
      > outputAtBase(context, policyId, tokenName)
  and bytesLength(policyId) = 28
  and bytesLength(tokenName) <= 32
```

All three observations are UPLC computations over one arbitrary symbolic
`Data` context. The host does not construct a ScriptContext fixture.

`boundedLedger/WSCStructuralDomain_5_5_5` is an executable UPLC predicate,
not an SMT-side context constructor. It requires the exact Plutus V3 outer
constructor layouts used by the withdrawal validator and adds these literal
cardinality ceilings:

- inputs, reference inputs, and outputs: at most 5 each;
- certificates, withdrawals, signatories, redeemers, datums, votes, proposal
  procedures, and each of the four `TransferAct` proof/index lists: at most 5;
- every individual input/reference/output `Value` and the mint `Value`: at
  most 2 currency-policy entries and at most 1 token-name entry per policy.

The list/map decisions are host-unrolled into finite UPLC syntax and reject a
nonempty tail at the ceiling. They do not use pfix and do not derive from CEK
fuel. The ceilings are configurable with `CIP143_MAX_INPUTS`,
`CIP143_MAX_REFERENCE_INPUTS`, `CIP143_MAX_OUTPUTS`, and
`CIP143_MAX_AUXILIARY_COLLECTION_SIZE`; the Value ceilings are the two Value
builtin unroll settings.

The domain also checks canonical nonnegative TxOut Values with a positive Ada
head, canonical signed mint without Ada, the relevant address/credential and
V3 interval encodings, a `TransferAct` redeemer, rewarding `ScriptInfo`, and
presence of the current redeemer in `TxInfo.redeemers`. Inline datums are
restricted to the two modeled WSC runtime layouts or the deliberately
unrelated datum `I 42` (while no datum and datum-hash alternatives remain
allowed).

This is not full Cardano phase-1 validation. In particular it does not derive
UTxO membership, signatures, fees, interval satisfaction, or whole-transaction
Value conservation from `ScriptContext`; several unused collection element
types are intentionally left opaque. Those omissions generally enlarge the
search domain. Conversely, the explicit collection/Value ceilings and the
WSC-or-`I 42` inline-datum rule restrict the theorem's scope and must be stated
as assumptions.

## Predicate correctness fixes

Two earlier encodings were not the stated property.

First, the original membership predicate scanned every transfer-proof index.
The production validator consumes proofs only in lockstep with aggregated
non-Ada input policies. An ignored trailing proof could therefore make the
property call a policy programmable even though production never included it.
The current predicate pairs input policies with transfer proofs and mint
policies with mint proofs exactly as production does.

Second, merely taking the disjunction of transfer membership and mint
membership admitted contradictory directory classifications. A ground replay
demonstrated this with `input = 1`, `mint = 1`, and `output = 1`: a covering
non-member transfer node excluded the input policy, while a `Member` mint proof
included only the minted unit. The production withdrawal validator succeeded
and the old negative predicate returned true. The context was structurally
well-formed but could not come from one coherent linked-list state.

`productionCoherentProgrammablePolicy` now requires every occurrence of the
selected policy in the aggregated base inputs or mint map to be retained by
its corresponding production walk. This is the selected-policy consequence
of a reachable, coherent directory state. The same ground mutation is now
rejected while the upstream coherent positive-mint context is still accepted.

## Generated SMT

Before adding input-domain ceilings, validator/ledger/counterexample fuel
`100/160/100`, Value policy frontier 2, and token frontier 1 produced a
496,206-byte exact-sequence encoding. Rendering the three observations
separately attributed it as follows:

| Observation | SMT bytes |
| --- | ---: |
| UPLC Ledger/WSC structural domain | 232,332 |
| production `programmableLogicGlobal` | 177,948 |
| coherent membership plus quantity violation | 98,706 |

The split rows are larger than the grouped query because the grouped DAG shares
about 15.6 KB across observations. The grouped formula contains 338 calls to
`bytes_lt`. Parsing is fast; recursive sequence ordering and the resulting
datatype/arithmetic case search dominate solving.

Ordinary common-subexpression elimination cannot remove most of the remaining
text. The repeated shapes operate on different symbolic list cells and Value
states, so they are not identical SMT terms.

## ByteString abstraction

The proof runner uses a guarded, solver-facing ByteString abstraction by
default. It replaces:

- concrete `Seq Int` ByteStrings with an uninterpreted `Bytes` sort;
- `seq.len` with an uninterpreted `bytes_len` function;
- lexicographic comparison with integer comparison of `bytes_rank`; and
- the empty and fixed protocol-parameter byte literals with atoms.

This is a sound over-approximation for the finite, fully unrolled formula. For
any concrete model, only finitely many byte values occur as arguments to byte
observations. Those values can be mapped to atoms, their real lengths, and
integer ranks in their concrete lexicographic order. The abstract formula also
admits impossible lengths, collisions, and byte orders, so it can create
spurious SAT models but cannot remove a concrete model. Therefore UNSAT of the
abstract query implies UNSAT of the exact ByteString query.

The transformation fails closed unless the emitted query uses only byte
equality, length, empty/fixed literals, and ordering. Set
`CIP143_EXACT_BYTES=1` to retain the concrete sequence encoding for diagnostics.

The old unbounded-collection solver query was 494,395 bytes. With all explicit
ceilings above and Ledger fuel raised to 240, the current solver query is
523,750 bytes. The important ByteString gain is theory simplification rather
than textual size reduction.

## Result

Reproduction command:

```sh
CIP143_VALUE_TOKEN_UNROLL_LIMIT=1 \
CIP143_EXPLICIT_SMT_OUT=/tmp/cip143-bounded-proof.smt2 \
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
chez --script cip-143-prop/run-explicit-asset-property.ss \
  100 60 240 100 80 100 2
```

On Z3 4.13.3, the bounded query compiled in about 3.8 seconds and solved in
about 24 seconds:

```text
SMT-LIB bytes: 523750
status: unsat
```

Setting `CIP143_ACCEPTANCE_ONLY=1` produces a 441,740-byte query and returns
`sat` for
`boundedDomain(context) && programmableLogicGlobal(context) succeeds`. Since
the solver-facing byte domain is an over-approximation, that SAT result alone
is only a candidate. Non-vacuity was also checked concretely: replacing the
upstream positive-mint fixture's deliberately empty (and hence non-Ledger)
second-output Value with an Ada-only Value makes the bounded UPLC domain return
`true`, while the real CEK evaluator still returns `unit` from the production
withdrawal script. The explicit violation predicate returns `false` for that
concrete context.

This remains a valid UNSAT result only for executions that complete inside the
stated CEK and Value frontiers. The separate coverage run:

```sh
CIP143_FUEL_DIAGNOSTIC=1 \
CIP143_VALUE_TOKEN_UNROLL_LIMIT=1 \
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
chez --script cip-143-prop/run-explicit-asset-property.ss \
  100 60 240 100 80 100 2
```

now returns `unsat` for the Ledger/WSC context-check timeout frontier: the
literal cardinality assumptions successfully close that stage. The production
validator timeout frontier is still `sat` at validator fuel 100 (and remains
`sat` at 120); at fuel 130 its roughly 959 KB frontier query is not decided in
30 seconds. Consequently this is not yet a complete proof even over the stated
five-element domain. The remaining coverage gap is production-validator
execution depth/solver cost, not an unbounded context collection hidden in the
Ledger predicate.
