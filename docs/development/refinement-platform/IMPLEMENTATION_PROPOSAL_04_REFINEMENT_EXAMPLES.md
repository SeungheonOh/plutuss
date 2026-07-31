# Implementation Proposal 04: refinement workflow examples

Status: accepted and integrated bounded example slice; not release-eligible
Date: 2026-07-30

## Outcome

Add one small, coherent Cardano-shaped example slice without pretending that
the missing typed Cardano domain layer already exists:

1. keep `example-refinement.ss` unchanged as the language/compiler smoke;
2. evolve `example-refinement-workflow.ss` into a decoded treasury kernel for
   authorization, inclusive validity, and continuing-balance conservation; and
3. add `example-refinement-batched-order.ss` for route resolution, exact
   settlement rejection, and explicit producer-to-consumer interface
   entailment.

These are decoded scalar kernels. They assume that an enclosing validator has
already decoded and authenticated the represented fields. They are not
validators, transaction models, or deployment artifacts.

## Frozen implementation scope

Keep unchanged:

- `example-refinement.ss`

Modify:

- `example-refinement-workflow.ss`
- `README.md`, only to link the two Cardano-shaped examples and their commands
- `docs/REFINEMENT_TYPES.md`, only to state their scope and link their commands

Add:

- `example-refinement-batched-order.ss`

Do not modify:

- refinement, workflow, interface-entailment, diagnostics, SMT, CEK, Flat, or
  facade implementation;
- Moist, proofs, coverage flags, solver behavior, caches, or statuses;
- existing focused tests or test runners; or
- deployment, schema, CLI, JSON, SARIF, budget, or replay tooling.

No unit-test matrix is added. Both changed example scripts self-check their
small acceptance set, and the existing Refine and SMT suites remain regression
gates.

## Shared example rules

Each script:

- imports the ordinary UPLC DSL, refinement facade, and checked SMT compiler;
- sets the existing `z3 -T:30 -smt2 -in` command;
- constructs exactly one refinement verifier and reuses it for every
  verification in that script;
- builds predicates and executable bodies only from ordinary UPLC terms;
- raises an error when an expected status, evidence role, bridge-domain
  result, concrete success, or concrete error is absent; and
- prints a short status summary rather than a full solver transcript.

Every sound definition, workflow, and honest interface is expected to be
`inconclusive`, not `verified`, because production symbolic-outcome coverage
is still unavailable. A definite semantic interface violation may remain
`counterexample` under the existing backend vocabulary, but the example must
call its evidence an unreplayed `interface-gap-model`.

The generic `example-refinement.ss` continues to demonstrate local
`#:requires`, `#:ensures`, a broken postcondition, exact refined calls, and
concrete CEK application. It is not counted as Cardano workflow coverage.

## Treasury workflow

### Decoded contract shape

Use integers as already-decoded counts, slots, lovelace-like scalar balances,
and payout amounts. The example has two distinct definitions:

```text
prepare-treasury-balance
  (available-balance, payout) -> expected-continuing-balance

commit-treasury-withdrawal
  (approvals, threshold, current-slot, valid-from, valid-until,
   available-balance, payout, continuing-balance) -> Unit or error
```

The frozen predicate signatures and meanings are:

```text
treasury-plan-domain?(available, payout)
  = 0 <= payout <= available

treasury-balance-conserved?(expected, available, payout)
  = expected = available - payout

treasury-commit-domain?(
  approvals, threshold, current, valid-from, valid-until,
  available, payout, continuing)
  = every integer is non-negative
    and 0 < threshold
    and valid-from <= valid-until
    and payout <= available

treasury-rejected?(
  approvals, threshold, current, valid-from, valid-until,
  available, payout, continuing)
  = not (
      threshold <= approvals
      and valid-from <= current
      and current <= valid-until
      and continuing = available - payout)
```

All comparisons, subtraction, Boolean conjunction, and negation are ordinary
UPLC builtin applications. `current = valid-from` and
`current = valid-until` are accepted; validity is deliberately inclusive.
Authorization, time, and balance failures remain inside
`treasury-commit-domain?`, so they are observable by the exact error
partition rather than excluded as failed preconditions.

The exact contracts are:

```scheme
(define/refined
    (prepare-treasury-balance
     (available-balance integer)
     (payout integer))
  #:requires
  ((treasury-plan-domain? available-balance payout))
  #:returns (expected-continuing-balance integer)
  #:ensures
  ((treasury-balance-conserved?
    expected-continuing-balance available-balance payout))
  #:total
  ;; subtractInteger available-balance payout
  ...)

(define/refined
    (commit-treasury-withdrawal
     (approvals integer)
     (threshold integer)
     (current-slot integer)
     (valid-from integer)
     (valid-until integer)
     (available-balance integer)
     (payout integer)
     (continuing-balance integer))
  #:requires
  ((treasury-commit-domain?
    approvals threshold current-slot valid-from valid-until
    available-balance payout continuing-balance))
  #:returns (accepted unit)
  #:ensures ()
  #:errors-when
  (treasury-rejected?
   approvals threshold current-slot valid-from valid-until
   available-balance payout continuing-balance)
  ;; Unit exactly when treasury-rejected? is false; error otherwise
  ...)
```

Create four exact predicate inventories:

```text
treasury-plan-domain-invariants       = [treasury-plan-domain?]
treasury-conservation-invariants      = [treasury-balance-conserved?]
treasury-commit-domain-invariants     = [treasury-commit-domain?]
treasury-rejection-invariants         = [treasury-rejected?]
```

Bind them to the matching `requires`, `ensures`, and `errors-when` phases of
`prepare-balance-case` and `commit-withdrawal-case`, then construct
`treasury-withdrawal-workflow` in that order. Workflow aggregation continues
to mean independent all-case verification. It does not prove that the
preparation result reaches the commit input.

### Sparse concrete checks

Use one shared helper for concrete application and one guarded helper that
recognizes concrete CEK failure. The script must self-check:

| Check | Concrete values | Expected |
| --- | --- | --- |
| preparation | available 1000, payout 250 | integer 750 |
| exact authorization and upper validity boundary | approvals 2, threshold 2, current 100, interval 90..100, available 1000, payout 250, continuing 750 | Unit |
| conservation falsifier | same accepted inputs, continuing 751 | CEK error |
| authorization falsifier | approvals 1, threshold 2; otherwise accepted inputs | CEK error |
| validity falsifier | current 101, interval 90..100; otherwise accepted inputs | CEK error |

Both child verifications and the workflow aggregate must be
`inconclusive`. No concrete check is solver-model replay.

## Batched-order interface

### Decoded contract shape

This example models fields that a real order validator and settlement stage
would use after decoding. It deliberately separates route preconditions from
minimum-return and expiry rejection:

```text
resolve-order-route
  (order-index, redeemer-index, expected-pool, expected-batcher,
   actual-return, minimum-return, current-slot, expiry-slot)
  -> resolved-pool

settle-batched-order
  (selected-pool, required-pool, batcher-credential,
   resolved-index, declared-index,
   actual-return, minimum-return, current-slot, expiry-slot)
  -> Unit or error
```

`expected-pool`, `expected-batcher`, and `resolved-pool` have refinement kind
`bytestring`. All other inputs have kind `integer`. The frozen predicates are:

```text
route-request?(
  order-index, redeemer-index, expected-pool, expected-batcher)
  = 0 <= order-index
    and 0 <= redeemer-index
    and order-index = redeemer-index
    and expected-pool != expected-batcher

settlement-domain?(actual, minimum, current, expiry)
  = 0 <= actual and 0 <= minimum and 0 <= current and 0 <= expiry

resolved-route?(
  selected-pool, required-pool, batcher, resolved-index, declared-index)
  = selected-pool = required-pool
    and required-pool != batcher
    and resolved-index = declared-index

settlement-rejected?(actual, minimum, current, expiry)
  = actual < minimum or expiry < current
```

Byte-string equality and inequality use `equalsByteString`; integer equality
and ordering use their ordinary UPLC builtins. The error predicate admits
`actual = minimum` and `current = expiry`.

The exact source contract is total:

```scheme
(define/refined
    (resolve-order-route
     (order-index integer)
     (redeemer-index integer)
     (expected-pool bytestring)
     (expected-batcher bytestring)
     (actual-return integer)
     (minimum-return integer)
     (current-slot integer)
     (expiry-slot integer))
  #:requires
  ((route-request?
    order-index redeemer-index expected-pool expected-batcher)
   (settlement-domain?
    actual-return minimum-return current-slot expiry-slot))
  #:returns (resolved-pool bytestring)
  #:ensures
  ((resolved-route?
    resolved-pool expected-pool expected-batcher
    redeemer-index order-index))
  #:total
  expected-pool)
```

The target consumes that route but owns a separate exact error partition:

```scheme
(define/refined
    (settle-batched-order
     (selected-pool bytestring)
     (required-pool bytestring)
     (batcher-credential bytestring)
     (resolved-index integer)
     (declared-index integer)
     (actual-return integer)
     (minimum-return integer)
     (current-slot integer)
     (expiry-slot integer))
  #:requires
  ((resolved-route?
    selected-pool required-pool batcher-credential
    resolved-index declared-index)
   (settlement-domain?
    actual-return minimum-return current-slot expiry-slot))
  #:returns (accepted unit)
  #:ensures ()
  #:errors-when
  (settlement-rejected?
   actual-return minimum-return current-slot expiry-slot)
  ;; Unit exactly when settlement-rejected? is false; error otherwise
  ...)
```

Create named inventories for `route-request?`, `settlement-domain?`,
`resolved-route?`, and `settlement-rejected?`. Compose the route-request and
settlement-domain inventories for the source `requires` phase. Compose the
resolved-route and settlement-domain inventories for the target `requires`
phase. Bind the remaining inventories to source `ensures` and target
`errors-when`. Construct `resolve-route-case`, `settle-order-case`, and
`batched-order-workflow` in that order.

### Honest interface

Construct the complete target-to-source wiring in target declaration order:

```scheme
'((selected-pool . resolved-pool)
  (required-pool . expected-pool)
  (batcher-credential . expected-batcher)
  (resolved-index . redeemer-index)
  (declared-index . order-index)
  (actual-return . actual-return)
  (minimum-return . minimum-return)
  (current-slot . current-slot)
  (expiry-slot . expiry-slot))
```

Every source slot is used once, every kind matches, and the source result is
consumed. Verify the workflow once with the shared verifier and pass that
exact result and verifier to interface verification. Required observations:

- workflow aggregate: `inconclusive`;
- honest interface aggregate and bridge: `inconclusive`;
- honest bridge non-vacuity: `sat`; and
- honest evidence contains no `interface-gap-model`.

The minimum-return and expiry inputs are forwarded, but they occur in the
target error partition rather than its preconditions. Consequently, honest
interface entailment checks route admission only; it does not claim that every
admitted settlement succeeds.

### Semantic credential-swap falsifier

Construct a second descriptor with only these two wiring changes:

```scheme
;; honest                              ;; swapped
(selected-pool . resolved-pool)        (selected-pool . expected-batcher)
(batcher-credential . expected-batcher) (batcher-credential . resolved-pool)
```

All other pairs remain byte-for-byte equal to the honest wiring. This is a
complete, injective, result-using, same-kind bytestring swap, so construction
must succeed. Under the source domain, `resolved-pool = expected-pool` and
`expected-pool != expected-batcher`; the swapped target route predicate
therefore fails. Required observations are:

- swapped aggregate and bridge: backend `counterexample`;
- swapped bridge non-vacuity: `sat`;
- evidence kind: `interface-gap-model`;
- claim:
  `declared-source-interface-does-not-entail-target-precondition`; and
- replay status: `not-run`.

The script must reject accidental success, a structural constructor rejection,
an `interface-assumption-invalid-model`, or any runtime/Cardano-counterexample
label.

### Sparse concrete checks

Use distinct byte strings such as pool `"aa"` and batcher `"bb"`, equal order
and redeemer indices, and non-negative amounts/slots. Direct target CEK
application must self-check:

| Check | Settlement values | Expected |
| --- | --- | --- |
| exact boundaries | actual 100, minimum 100, current 50, expiry 50 | Unit |
| minimum-return failure | actual 99, minimum 100, current 50, expiry 50 | CEK error |
| expiry failure | actual 100, minimum 100, current 51, expiry 50 | CEK error |

These calls use a correct route. They show that an interface-compatible target
may still reject inside its admitted error partition.

## Required nonclaims

Both Cardano-shaped scripts must state that they do not establish:

- Datum, Redeemer, `ScriptContext`, `Value`, asset-map, or CBOR decoding;
- authentic signers, credentials, validity intervals, input/redeemer indices,
  or output selection;
- continuing-output existence, state-thread-token use, mint/burn rules,
  value conservation, fees, or multi-asset accounting;
- unique input consumption, absence of double satisfaction, UTxO continuity,
  cross-validator execution, or whole-protocol safety;
- artifact, solver-session, cost-model, budget, proof-attestation, or
  deployment identity; or
- decoded/replayed models, liveness, or a stable/production/release claim.

`continuing-balance` is one decoded integer equality, not Cardano `Value`
conservation. `current-slot` is a decoded representative point, not proof of
ledger interval containment. Credential byte strings are assumed authentic;
their names do not connect them to a `ScriptContext`.

## Deferred examples

- **CDP liquidation:** requires a versioned oracle, collateral/debt asset
  accounting, liquidation ratios and rounding, mint/burn rules, and continuing
  state. A scalar inequality would hide the important trust boundaries.
- **Merkle authenticated state:** requires typed `Data`/CBOR, structural
  recursion or a checked bounded-summary rule, and hash-semantics policy before
  it can be more than a toy.
- **Parametric insurance:** requires oracle attestation, policy time windows,
  claim-state tokens, payout `Value`, and transaction-context authorization.
  Reusing only the treasury threshold kernel would add names, not coverage.

Standalone AMM pricing is also excluded from this wave: without typed assets,
fees, rounding, and pool-state `Value`, it would duplicate generic arithmetic
rather than demonstrate a new refinement boundary.

## Acceptance and rejection

Implementation is accepted only when:

1. all three example commands terminate successfully;
2. all sound statuses and the honest interface remain `inconclusive`;
3. the honest bridge domain is `sat`;
4. the credential swap constructs successfully and produces only the required
   unreplayed interface-gap evidence;
5. every listed concrete success and exact-error path is self-checked;
6. `Test/Refine/run.sh` and `Test/SMT/run.sh` pass unchanged;
7. `git diff --check` passes for the bounded path set; and
8. independent product and adversarial reviewers accept the final source,
   output, nonclaims, and exact hashes.

Reject the wave if an example calls itself a validator, expects `verified`,
puts minimum-return or expiry failure outside the admitted target domain,
uses malformed wiring as the security demonstration, calls a raw model a
runtime/transaction counterexample, claims workflow state transfer, adds
product semantics or broad tests, or weakens any existing gate.

Minimal commands:

```sh
chez --script example-refinement.ss
chez --script example-refinement-workflow.ss
chez --script example-refinement-batched-order.ss
Test/Refine/run.sh
Test/SMT/run.sh
```

## Integration result

D-015 accepts the implementation exactly as scoped. The feature-only patch
changes the two example files plus their two user-facing documentation links:
34,480 bytes, SHA-256
`2f9aac050bf25d3f6c936756697cdcc34790468bd73f64c9b4d57d20712a909a`.
It changes no refinement/compiler semantics, test, or runner.

Final target hashes:

```text
README.md
  d76f7532336a451fd1fcc73d8fffca1ea3c1c72cc36108f39953946f25e89d63
docs/REFINEMENT_TYPES.md
  5500b2ca4aa28bfa3f8335624b670604331cdb939629a37ea94b203f3d3ae13e
example-refinement-workflow.ss
  b42b354df6898d45d729eec48769ed1e7c2f6aae0cffd7f00d39e8c04bcfe946
example-refinement-batched-order.ss
  3e0d45560b0dcb5651f77050f954d62373b35bb4a14959812425f93ce29bcb77
```

All three examples and the unchanged full Refine/SMT suites passed from the
shared worktree. Independent product and adversarial reviews accepted the
final scope, behavior, progression, and nonclaims. Adversarial review rejected
one unconditional `interface proof` phrase in the first batched-order
candidate; the accepted source says `interface check` and preserves the
coverage-gated `inconclusive` status and unreplayed model boundary.

This acceptance closes no risk. R-008 remains open, as do artifact/session
identity, model replay, production outcome coverage, typed Cardano schemas,
and every stable/production/release gate. No next protocol example starts
until the W3 typed Cardano domain layer is reviewed.
