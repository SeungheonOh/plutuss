# Stage 1 concrete denotational checkpoint

This directory defines a documentation-only, pre-code checkpoint for the
concrete Moist half of Proposal 02. It does not modify the accepted Stage-0
records, create a worktree, authorize a merge, or claim that W0.2, Stage 0, or
the refinement platform is complete.

The checkpoint deliberately keeps the constructor-local representation:
`ConstList t xs`, `Pair a b (x, y)`, and `ConstArray t xs`. The executable and
propositional invariant lives in `Moist/Plutus/Term.lean`; this resolves the
review choice in favor of the smallest import closure. A new sidecar validation
module is not authorized. Public Flat encoding is checked and fallible; raw
payload and term encoders must become internal. This resolves the encoder API
review in favor of fail-closed bytes rather than source compatibility.

The implementation, if both pre-code reviewers accept the exact manifest, must
use the isolated worktree and branch named there. The shared Moist checkout
remains untouched. Focused concrete builds and 58 unchanged deployed
conformance cases are evidence for this checkpoint only. The generic
constructor migration intentionally leaves deferred symbolic and proof modules
source-incompatible, so the default `lake build` is not a Stage-1 gate and must
not be represented as passing. It becomes mandatory before the later atomic
symbolic/proof integration can be accepted.

The inventory is mechanical. Its reproduction commands and exact source/test
allowlist are bound in
`concrete-denotational-checkpoint-manifest.json`. Any need to edit an
unlisted path, add a compatibility constructor, weaken checked ingress, or
touch Scheme/SMT/proof/coverage/cost work rejects and rolls back this stage.
