# Implementation proposal 01: refined builtin artifact parity

Status: implemented, validated, and post-code accepted
Priority: P0
Scope: one narrow Plutuss patch; no Moist changes

Adversarial pre-code verdict: **accept with required changes**. All required
changes are incorporated below and remain mandatory implementation gates.

## Claim enabled

A supported refined definition containing an ordinary UPLC builtin can be
serialized directly from its immutable refinement snapshot, decoded, and
executed as the same program. This removes the current concrete blocker between
refinement checking and a deployable Flat artifact.

This proposal does **not** claim:

- complete source-to-deployment verification;
- correct list/pair provenance semantics;
- production symbolic-outcome coverage;
- solver reproducibility; or
- stable Cardano project support.

Those gates remain open and visible.

## Reproduced defect

`src/plutuss/refine/core.ss` converts a `bdesc` to an immutable builtin-name
symbol while snapshotting. Both `machine.ss` and the checked SMT compiler
already resolve descriptor, symbol, and string forms. `src/plutuss/flat.ss`
does not: it calls `bdesc-index` directly.

An exact refined `addInteger` term returns 42 for input 41, then fails during
Flat encoding:

```text
Exception in bdesc-index: addInteger is not of type bdesc
```

## Product-code scope

### Modify

`src/plutuss/flat.ss`

- Add one private resolver adjacent to the encoder.
- Accept a `bdesc` unchanged.
- For a symbol, convert with `symbol->string` and resolve through
  `builtin-lookup`.
- For a string, resolve through `builtin-lookup`.
- Reject an unknown name or invalid object with `assertion-violation` naming
  the stable public phase `flat-encode-program` and the offending value.
- In the builtin branch, resolve and validate the descriptor **before**
  writing that node's four-bit builtin term tag, then call `bdesc-index` only
  on the validated result and write the tag/index.

The resolver should mirror the accepted representation boundary in
`src/plutuss/machine.ss` and
`src/plutuss/smt/compiler/evaluation.ss`; do not export it and do not mutate the
input AST. This is local duplication at a trust boundary by design: do not
refactor these modules to share a resolver in this patch.

Failure atomicity is defined at the public API: an invalid builtin makes
`flat-encode-program` raise and return no bytevector. The encoder may already
hold private prefix bits for an earlier node; no partial bytevector is exposed.
Do not add an AST-wide validation prepass merely to claim that no internal bit
was ever written.

### Do not modify

- `src/plutuss/refine/core.ss`: immutable symbolic snapshots are intentional.
- builtin registration or indices;
- the concrete CEK or symbolic semantics;
- refinement syntax, effects, status aggregation, or coverage gates;
- optimizer behavior;
- Moist;
- unrelated Flat constant encoding.
- a shared builtin resolver or cross-module refactor;
- an AST-wide prevalidation pass;
- numeric builtin aliases or any new accepted representation;
- a builtin matrix; or
- any product file beyond `src/plutuss/flat.ss` and one focused test plus its
  existing harness entry.

### Test scope

Add one focused case to the refinement suite, either in a new
`Test/Refine/artifact-parity.ss` added to `Test/Refine/run.sh`, or as one
clearly isolated block in `Test/Refine/frontend.ss` if the reviewer judges a
new script unnecessary.

The single compact regression defines a refined `plus-one` with `addInteger`
and checks all of the following:

1. `uplc-eval` of `refined-apply` on 41 concretely succeeds with 42 before
   serialization;
2. the immutable snapshot contains the builtin-name symbol and
   `name->debruijn (refined-function-term plus-one)` produces the de Bruijn
   term—the accessor itself performs no conversion;
3. direct Flat encodes of the same builtin represented as `bdesc`, symbol,
   immutable string, and mutable string produce identical bytes;
4. the refined snapshot-symbol term Flat-encodes without an AST repair;
5. Flat decode succeeds, and `machine-run` of the decoded function applied to
   41 concretely returns 42;
6. decode followed by re-encode produces byte-identical output;
7. after encoding a direct mutable-string builtin name, mutating the caller's
   string cannot change the returned bytes or a subsequent decode/re-encode;
8. an unknown builtin name and a non-name/non-descriptor object each raise an
   assertion condition whose stable `who` is `flat-encode-program` and whose
   condition/message identifies the builtin-resolution/Flat phase; and
9. neither invalid call returns or exposes a partial bytevector.

Do not add a builtin matrix. One supported builtin and the two distinct invalid
input classes cover the success, representation-parity, no-alias, and
fail-closed boundaries.

## Acceptance gates

### Implementation gate

- Diff is limited to the Flat resolver and one focused regression/harness
  registration.
- No caller mutation or out-of-band AST rewrite occurs.
- Descriptor, immutable symbol, immutable string, and mutable string forms
  serialize to the same builtin index and Flat bytes.
- The descriptor is resolved before the builtin node tag is written.
- Unknown names and invalid objects make the public call fail atomically:
  `flat-encode-program` returns no bytevector and reports stable
  `who`/condition/phase information.
- The decoded refined application concretely evaluates to 42 and its artifact
  re-encodes byte-identically.

### Independent review gate

A separate reviewer must inspect:

- resolver parity with machine and symbolic compiler name handling;
- resolution before the builtin-node tag write;
- error behavior and phase attribution;
- public failure atomicity without an AST-wide prepass;
- preservation of builtin indices;
- absence of refinement snapshot weakening;
- test economy; and
- the complete diff for unrelated changes.

### Validation gate

Run:

```sh
Test/Refine/run.sh
Test/SMT/run.sh
chez --script example-refinement.ss
```

Then rerun the original minimal reproduction. Record revisions, commands, and
results in `VALIDATION_LEDGER.md`.

### Adversarial gate

Attempt:

- a valid descriptor, symbol, immutable string, and mutable caller string for
  the same builtin, requiring identical Flat bytes;
- an unknown symbol and string;
- a non-name/non-descriptor object;
- mutation of a direct caller-owned string after encoder return, checking
  returned-byte no-alias behavior;
- `uplc-eval` before serialization and `machine-run` after decode, both
  producing 42; and
- encode/decode/re-encode byte equality and stable invalid-condition
  `who`/phase assertions.

Reject the patch if it exposes a partial bytevector, resolves after writing the
invalid node's tag, weakens snapshots, adds an AST-wide prepass, factors a
shared resolver, accepts numeric or other aliases, changes a builtin mapping,
adds a builtin matrix, or changes anything beyond `src/plutuss/flat.ss`, the
single focused regression, and its harness entry.

## Sequencing

1. Assign implementation to a Plutuss code agent.
2. In parallel, begin design of W0.2 canonical typed list/pair semantics in
   Moist; do not mix that broad semantic repair into this patch.
3. Assign this patch's diff/test review to a different agent.
4. Assign adversarial attacks to `/root/adversarial_lead`.
5. Merge/accept only after both review gates and ledger update.
6. Land the reviewed Moist oracle repair before production-coverage work.
7. Port the repaired Moist semantics to Scheme and replace the currently wrong
   provenance expectations.
8. Deliver the truthful outcome/session-manifest slice before a broad Cardano
   project framework.

## Follow-on dependency

This patch makes refined builtin artifacts serializable but does not make the
Flat symbolic path trustworthy. W0.2 must correct typed list/pair semantics and
establish a compact cross-engine parity matrix before exact artifact identity
can be treated as a verification gate.
