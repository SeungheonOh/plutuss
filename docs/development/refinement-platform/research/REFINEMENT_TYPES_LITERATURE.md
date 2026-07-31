# Refinement Types and Verified-Programming Literature

Status: research input for the Plutuss refinement-platform roadmap

Research date: 2026-07-29

## Research question

How have refinement types and SMT-backed verification been made usable in real
programming systems, and which practices transfer to an explicitly controlled
Cardano smart-contract language?

The recurring answer is not "add a stronger prover." Successful systems combine
a deliberately restricted logical fragment, reusable abstractions, precise
diagnostics, counterexample validation, visible assumptions, and reproducible
proof environments.

## Liquid types: decidable automation with a controlled vocabulary

[Liquid Types](https://goto.ucsd.edu/~rjhala/papers/liquid_types.html) introduced
predicate abstraction over a user-provided qualifier set to infer refinements
while keeping checking decidable. This reduced annotation burden without
turning the verifier into unrestricted theorem proving.

[Abstract Refinement Types](https://goto.ucsd.edu/~rjhala/papers/abstract_refinement_types.html)
made refinements reusable and polymorphic. Library authors can express
container, index, recursive, and inductive invariants once and instantiate them
at clients.

[Bounded Refinement Types](https://goto.ucsd.edu/~nvazou/icfp15/main.pdf)
showed how constraints over abstract refinements support compositional
pre/postcondition reasoning, including refined state-transformer patterns,
while retaining SMT-based checking.

[Refinement Reflection](https://ranjitjhala.github.io/static/refinement_reflection.pdf)
reflects terminating program definitions into refinements and uses proof by
logical evaluation for predictable automation. Reflection is powerful only when
the reflected definition, termination argument, and SMT encoding remain in the
trusted story.

[Real-World Liquid Haskell](https://goto.ucsd.edu/~rjhala/papers/real_world_liquid.pdf)
reports refinement checking of substantial Haskell libraries and highlights
totality, termination, and data-structure invariants as practical concerns.
LiquidHaskell's current
[specification documentation](https://ucsd-progsys.github.io/liquidhaskell/specifications/)
also makes the risk of unchecked `assume`-style escape hatches explicit.

Transfer to Plutuss:

- ship small, versioned Cardano qualifier/measure packs for `Value`, assets,
  intervals, outputs, and datum shapes;
- keep predicates explicit and inspectable; inference may propose, but must not
  hide, a security property;
- support reusable abstract refinements for container and transition libraries;
- reflect only compiler definitions whose semantics and termination are inside
  the checked fragment;
- treat every assumption or unchecked invariant as taint propagated into the
  final report.

Non-transfer:

- do not infer broad contract intent from qualifiers and display it as a proof;
- do not enable arbitrary reflection while the exact source-to-Flat semantic
  connection is unavailable.

## Gradual adoption and actionable failures

[Gradual Liquid Type Inference](https://arxiv.org/abs/1807.02132) addresses
migration and global inference when some refinements are initially imprecise.
It searches safe concretizations rather than requiring a whole module to be
fully annotated at once.

[Type Targeted Testing](https://arxiv.org/abs/1410.5370) turns refinements into
targeted concrete tests through a query-decode-check loop. This is particularly
relevant when an SMT model is easier to understand as an executable input.

[Dynamic Witnesses for Static Type Errors](https://arxiv.org/abs/1606.07557)
uses witness execution to explain why a type error occurs, rather than showing
only the end of an abstract constraint chain.

[Refinement Type Refutations](https://doi.org/10.1145/3689745) derives concrete
must-instantiations from refinement constraints and presents an interactive
refutation tree. This supports an obligation-rooted explanation: which
assumptions and path choices are necessary for the failed result?

Transfer to Plutuss:

- allow partial adoption per definition, module, validator, and deployment
  profile;
- make `unchecked`, `violation-model`, `counterexample`, `inconclusive`,
  `invalid`, `dependency-failed`, and eventually `verified` distinct states;
- decode a satisfiable model into ledger-oriented values, then evaluate it on
  the exact CEK artifact before promoting it from `violation-model` to
  `counterexample`;
- show the path, required assumptions, failing source clause, and runtime
  outcome as a refutation tree;
- save a validated witness as a focused regression fixture.

The gradual workflow must be epistemically strict: missing precision is not
verification, and a solver model that cannot be represented or replayed remains
a `violation-model`.

## F*: modular verification and proof reproducibility

F* uses dependent/refinement types, effects, SMT automation, and extraction in
large verified systems ([F*](https://fstar-lang.org/)).
Its module
[interfaces](https://fstar-lang.org/tutorial/book/part3/part3_interfaces.html)
separate abstract logical models from implementations; an interface without a
checked implementation is effectively an axiom and belongs in the trusted
boundary.

The F* tutorial's
[SMT chapter](https://fstar-lang.org/tutorial/book/under_the_hood/uth_smt.html)
exposes query statistics, fuel, solver options/seeds, and unsat-core-related
diagnostics because proof performance and stability are engineering concerns.
Its discussion of
[assumptions and admits](https://fstar-lang.org/tutorial/book/part1/part1_prop_assertions.html)
reinforces that a proof is unfinished while such holes remain.

[Project Everest](https://www.microsoft.com/en-us/research/project/project-everest-verified-secure-implementations-https-ecosystem/)
and its HACL*/EverCrypt work demonstrate that modular verified specifications
can produce deployed cryptographic components. The
[HACL* paper](https://www.microsoft.com/en-us/research/wp-content/uploads/2018/08/tmp536.pdf)
also makes the trusted computing base concrete: typechecker, solver, compiler,
and runtime correspondence still matter.

Transfer to Plutuss:

- introduce checked module summaries only when their implementations and
  dependencies are linked by a content-addressed certificate;
- record solver/version/options/seed, query digest, prelude digest, fuel,
  timeout, and proof dependencies;
- admit solver evidence only through a pinned-digest, structured no-shell
  runner with bounded output/resources, fail-closed parsing/exits, and
  same-session `check-sat`/`get-value`;
- report assumptions/admissions as release-blocking taint under strict profiles;
- include compiler, Flat codec, CEK evaluator, builtin model, and cost-model
  version in the trusted-computing-base section of each assurance report;
- monitor proof-resource variance separately from on-chain execution cost.

## Dafny and SPARK: verification as an IDE and CI product

Dafny presents verification failures at source assertions and supports
incremental IDE feedback
([reference manual](https://dafny.org/dafny/DafnyRef/DafnyRef)).
Its
[proof dependency analysis](https://dafny.org/blog/2023/10/27/proof-dependencies/)
uses solver dependency information to identify contradictory, redundant, or
unused assumptions—a practical defense against vacuous success. Its
[verification optimization guide](https://dafny.org/v4.9.1/VerificationOptimization/VerificationOptimization)
recommends splitting proof batches and tracking resource use because a proof
that succeeds accidentally under one solver schedule can be brittle.

SPARK gives unproved checks a useful reason taxonomy: code, assertion,
specification, model, timeout, or prover issue
([investigation guide](https://docs.adacore.com/R/docs/gnat-25.1/spark2014/html/spark2014_ug/en/source/how_to_investigate_unproved_checks.html)).
Its usage scenarios define explicit assurance levels from basic language safety
through stronger functional guarantees
([usage scenarios](https://docs.adacore.com/spark2014-docs/html/ug/en/usage_scenarios.html)).
SPARK also emits machine-consumable results and checks whether proposed
counterexamples are genuine when possible.

Transfer to Plutuss:

- assign a stable ID and source range to each refinement clause and generated
  obligation;
- split obligations by assertion/branch so one difficult query does not obscure
  all results;
- diagnose an empty admitted input domain as vacuity, and report unused
  assumptions or unreachable specification clauses separately;
- classify inconclusive results as unsupported semantics, encoding gap,
  representation gap, timeout, symbolic frontier at an explicitly recorded
  bound, solver unknown, dependency failure, or artifact-parity failure;
- define assurance profiles from concrete execution only to exact-artifact
  universal verification; show coverage per validator rather than one project
  badge;
- emit deterministic JSON plus human output, with optional SARIF/JUnit adapters.

## Stainless: close the verification/runtime loop

Stainless supports watch mode, caching, JSON output, per-condition timeouts,
multiple solvers, test generation, and evaluator checking of counterexamples
([options](https://epfl-lara.github.io/stainless/options.html)).
Its published
[limitations](https://epfl-lara.github.io/stainless/limitations.html) explicitly
call out the need for correspondence between runtime and verification semantics.
Its
[Neon mode](https://epfl-lara.github.io/stainless/neon.html) splits proof checks
and aims for simple counterexamples.

Transfer to Plutuss:

- persist results using a cache key that includes artifact, obligation,
  semantic-prelude, solver, and configuration digests;
- always replay a violation model with the production CEK evaluator before
  promotion;
- expose semantic limitations as structured data, not a footnote;
- defer minimization until exact-artifact replay and model decoding are stable;
- implement watch/project mode after deterministic dependency keys exist.

This literature directly supports treating current text-versus-Flat semantic
differences as a release gate rather than an implementation detail.

## Refinements combined with ownership, state, and resources

[Flux](https://arxiv.org/abs/2207.04034) factors invariants into refinements
while relying on Rust ownership for aliasing and mutation guarantees.
[RefinedC](https://plv.mpi-sws.org/refinedc/paper.pdf) similarly combines
ownership and refinement reasoning for modular C verification.

[Nomos](https://arxiv.org/abs/1902.06056) uses resource-aware session types for
smart contracts, connecting protocol state and resource consumption.
[Liquid Resource Types](https://nikivazou.github.io/static/liquidate-popl20.pdf)
shows that functional correctness and exact resource reasoning can coexist.

Transfer to Plutuss:

- encode ledger-guaranteed uniqueness and ownership facts in trusted domain
  types rather than reproving raw map/list facts in every validator;
- represent protocol transitions and state-thread tokens explicitly;
- eventually allow cost predicates and protocol typestate, but begin with
  measured budget baselines and transition refinements;
- keep user-controlled UPLC representation and sharing decisions visible.

These are later-stage directions. They depend on sound modular summaries,
ledger-domain semantics, and exact artifact parity.

## Refinement approaches for smart contracts

[SolType](https://arxiv.org/abs/2110.00677) infers refinements over Solidity
aggregates such as mappings to prove arithmetic safety. This suggests useful
Cardano measures over nested `Value` maps: per-policy totals, per-asset
quantities, nonzero entries, and conservation relations.

[Helmholtz](https://arxiv.org/abs/2108.12971) gives Michelson contracts
preconditions, normal postconditions, and abnormal postconditions with an SMT
backend. Its single-contract boundary is a caution for EUTxO protocols:
validator-local verification is necessary but insufficient.

Cardano-specific research makes the composition requirement sharper:

- [Validity, Liquidity, and Fidelity](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.FMBC.2025.6)
  separates three properties that are often conflated: accepted transitions
  are valid, intended actions can progress, and the implementation matches its
  model.
- [Structured Contracts in the EUTxO Model](https://drops.dagstuhl.de/storage/01oasics/oasics-vol118-fmbc2024/OASIcs.FMBC.2024.10/OASIcs.FMBC.2024.10.pdf)
  relates a high-level contract model to distributed ledger state and
  interacting scripts.
- The
  [EUTxO paper](https://plutus.cardano.intersectmbo.org/resources/eutxo-paper.pdf)
  models contract transitions as constraints over consumed and produced
  outputs.
- [EUTXOma](https://plutus.cardano.intersectmbo.org/resources/eutxoma-paper.pdf)
  develops state-thread/NFT patterns and trace-level properties.

Transfer to Plutuss:

- distinguish local validator validity, protocol transition fidelity, and
  progress/liquidity evidence in reports;
- provide normal and abnormal postconditions;
- add aggregates/measures for `Value`, transactions, and script purposes;
- model workflows as transitions over named protocol states and whole
  transactions;
- connect each validator refinement to the branches of the high-level
  transition it implements;
- do not claim protocol verification from isolated leaf-function proofs.

## Consolidated design principles

1. **Decidable core, explicit frontier.** Restrict and version the symbolic
   fragment; identify every operation outside it.
2. **Exact artifact or no universal claim.** Verify the fully parameterized
   Flat-decoded program that is hashed and deployed.
3. **Violation models need executable confirmation.** Decode and CEK-replay
   models before promoting them to counterexamples; minimization comes later.
4. **Assumptions are contagious.** Track them through modules, scripts, profiles,
   and deployment graphs.
5. **Vacuity has a narrow meaning.** An empty admitted input domain is a failed
   assurance result; unused premises and unreachable specification branches are
   separate coverage diagnostics.
6. **Specifications should compose.** Reusable measures and checked summaries
   are essential, but certificates must precede trust.
7. **Diagnostics are part of soundness.** Stable obligation IDs, source ranges,
   path conditions, and precise reason codes prevent users from
   misinterpreting partial results.
8. **Verification has two budgets.** Track SMT stability separately from on-chain
   CPU, memory, and size.
9. **Adoption is gradual, status is not.** Partial coverage is useful only when
   `unchecked`, `inconclusive`, and `verified` remain unambiguous.
10. **Automation proposes; users retain control.** Plutuss should recommend
    qualifiers, fixtures, sharing, or proof decompositions without silently
    optimizing UPLC or inventing protocol intent.

## Consequences for the current implementation

Useful work that can be built now:

- repair the typed list/pair/Data builtin model against official Plutus
  conformance and attest the Moist-to-Scheme port;
- source-labelled, structured obligations and a reason taxonomy;
- one deterministic evidence report with assumption/dependency reporting;
- one exact artifact manifest and Flat round-trip/concrete parity vertical;
- checked declared-value decoding and CEK validation;
- Cardano domain schemas and explicit invariant libraries that retain honest
  `violation-model` or `inconclusive` outcomes;
- concrete budget and proof-stability baselines.

Project-wide discovery, matrices, adapters, and caches should follow the
semantic and artifact spine rather than precede it.

Work that must wait for missing foundations:

- emitting `verified` while universal symbolic coverage is uncertified;
- trusting a refinement term that cannot survive Flat encoding and decoding;
- success-gated postconditions for partial computations until modeled
  correctly;
- certificate-backed modular summaries until dependency proof objects exist;
- unbounded recursion/termination claims;
- whole-protocol theorems from isolated validator obligations.
