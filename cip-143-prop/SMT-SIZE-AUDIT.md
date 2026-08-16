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

The negative-space obligation is:

```text
exists context, policyId, tokenName.
  ledger/WSCStructuralDomain(context)
  and programmableLogicGlobal(protocolParamsCS, context) succeeds
  and productionCoherentProgrammablePolicy(context, policyId)
  and inputAtBase(context, policyId, tokenName)
        + signedMint(context, policyId, tokenName)
      > outputAtBase(context, policyId, tokenName)
```

All three observations are UPLC computations over one arbitrary symbolic
`Data` context. The host does not construct a ScriptContext fixture.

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

With validator/ledger/counterexample fuel `100/160/100`, Value policy frontier
2, and token frontier 1, the exact-sequence encoding is 496,206 bytes. Rendering
the three observations separately attributes it as follows:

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

The resulting solver query is 494,395 bytes. The important gain is theory
simplification rather than textual size reduction.

## Result

Reproduction command:

```sh
CIP143_VALUE_TOKEN_UNROLL_LIMIT=1 \
CIP143_EXPLICIT_SMT_OUT=/tmp/cip143-proof.smt2 \
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
chez --script cip-143-prop/run-explicit-asset-property.ss \
  100 60 160 100 80 100 2
```

On Z3 4.13.3, compilation took 2.434 seconds and solving took 21.840 seconds:

```text
SMT-LIB bytes: 494395
status: unsat
```

This is a valid UNSAT result for all executions that complete inside the stated
CEK and Value frontiers. It is not yet an unbounded-transaction theorem. The
separate coverage run:

```sh
CIP143_FUEL_DIAGNOSTIC=1 \
CIP143_VALUE_TOKEN_UNROLL_LIMIT=1 \
CHEZSCHEMELIBDIRS=src:cip-143-prop/lib \
chez --script cip-143-prop/run-explicit-asset-property.ss \
  100 60 160 100 80 100 2
```

returns SAT for the Ledger structural-check timeout frontier. Arbitrarily long
symbolic collections can exceed every finite unrolling fuel. Consequently the
runner correctly reports the universal, unbounded claim as inconclusive rather
than presenting the bounded UNSAT result as a complete proof.
