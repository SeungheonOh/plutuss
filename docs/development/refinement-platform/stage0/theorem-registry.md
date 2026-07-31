# W0.2 planned theorem registry

Status: frozen names and statement schemas; declarations do not exist at the
Stage-0 baseline

This registry prevents proofs from being named or weakened after implementation.
An implementation may strengthen or split a statement, but it may not remove
the named root or weaken the schema without a versioned design review. The
post-implementation checkpoint records Lean-normalized statement digests and
`#print axioms` output for every concrete root.

## Frozen executable vocabulary

- `Moist.Plutus.Term.TypedConstCanonical : BuiltinType -> Const -> Prop`
- `Moist.Plutus.Term.typedConstCanonical : BuiltinType -> Const -> Bool`
- `Moist.SMT.Compiler.Validation.WholeTermProfileValid : Term -> Prop`
- `Moist.SMT.Compiler.Validation.wholeTermProfileValid : Term -> Bool`
- `Moist.SMT.Compiler.inputAccepted : List SymDecl -> Term -> Bool` remains
  the common Lean production preflight and must call
  `wholeTermProfileValid` before `scriptFor` or `evalSym`.
- Scheme procedure `(plutuss smt compiler validation) input-accepted?`
  remains the common Scheme production preflight and must recursively validate
  the target, declaration-carried values, assertions, consumers, dead branches,
  and delayed terms before optimization, CEK, or symbolic evaluation.

`TypedConstCanonical ty c` means exact recursive type agreement, canonical
representation, and membership in the checked type allowlist. The allowlist
contains integer, bytestring, string, unit, bool, Data, and recursively valid
list/pair/array types. It excludes direct or nested G1, G2, MLResult, and Value.
`WholeTermProfileValid t` quantifies over every syntactic subterm and enforces
typed-constant canonicality, the official 65-name checked builtin policy,
`defaultUniSize <= 32`, and at most 1024 `Constr` fields.

## Required logical roots

| ID | Frozen fully-qualified root(s) | Frozen statement schema |
| --- | --- | --- |
| T01 | `Moist.Plutus.Term.typedConstCanonical_eq_true_iff` | For every `ty c`, `typedConstCanonical ty c = true` iff `TypedConstCanonical ty c`. |
| T02 | `Moist.CEK.UplcParser.parseConstant_typedConstCanonical` | Every successful text constant parse returns `(c, ty)` satisfying `TypedConstCanonical ty c`; Value/BLS rejection occurs before payload acceptance. |
| T03 | `Moist.Plutus.Decode.decodeConst_typedConstCanonical` | Every successful canonical Flat constant decode returns `(c, ty)` satisfying `TypedConstCanonical ty c` and consumes the entire type-tag program. |
| T04 | `Moist.Plutus.Decode.decodeConst_encodeTypedConst_exact`; `Moist.Plutus.Encode.encodeTypedConst_decodeConst_exact` | Expected-type-directed encoding of a canonical `(ty,c)` decodes to the same type and constant; decoding canonical bytes and re-encoding returns the exact consumed bytes. |
| T05 | `Moist.CEK.Readback.readback_typedConstCanonical`; `Moist.CEK.DecidableEq.typedConst_beq_eq_true_iff` | Readback preserves the recursive type tag exactly; typed equality is true exactly for equal recursive type-and-payload pairs and distinguishes unequal metadata even for empty compounds. |
| T06 | `Moist.SMT.UPLC.Soundness.inputAccepted_wholeTermProfileValid` | `Moist.SMT.Compiler.inputAccepted declarations term = true` entails `WholeTermProfileValid term` and the corresponding profile validity of every declaration-carried constant. |
| T07 | `Moist.SMT.UPLC.Soundness.wholeTermProfileValid_allSubterms` | Profile validity projects to every dead, delayed, alternative, assertion, consumer, and declaration-carried subterm and entails both phase-1 bounds at each node. |
| T08 | `Moist.SMT.UPLC.Soundness.symbolicEncode_typedConstCanonical`; `Moist.SMT.UPLC.Soundness.modelDecode_typedConstCanonical` | Symbolic encoding and model decoding preserve exact recursive list/pair/array tags and cannot construct a checked-disallowed BLS/Value type. |
| T09 | `Moist.SMT.UPLC.Soundness.compactOutcomes_preserves_typedConstCanonical` | Compaction preserves the interpretation and recursive type tag of every guarded successful constant outcome. |
| T10 | The 66 builtin roots defined below | For every affected builtin, retain its named active-success and active-error simulation roots and add a named successful-result canonicality root. |
| T11 | `Moist.SMT.UPLC.Soundness.evalBuiltin_UnConstrData_some_exact`; `Moist.SMT.UPLC.Soundness.evalBuiltin_UnConstrData_none_exact` | Success returns exactly `pair integer (list data)` with the original constructor tag and fields; every non-constructor or wrong-arity/type case fails. |
| T12 | `Moist.SMT.UPLC.Soundness.evalBuiltin_Array_success_exact`; `Moist.SMT.UPLC.Soundness.evalBuiltin_IndexArray_bounds_error`; `Moist.SMT.UPLC.Soundness.evalBuiltin_ListToArray_homogeneity_error`; `Moist.SMT.UPLC.Soundness.evalBuiltin_Array_preserves_element_type` | Array construction/index/length results match CEK exactly; out-of-bounds and heterogeneous conversion fail; every successful result preserves the declared element type. |
| T13 | `Moist.SMT.UPLC.Soundness.evalBuiltin_DropList_empty_preserves_element_type` | Dropping at or beyond length returns an empty list carrying the input element type. |
| T14 | `Moist.SMT.UPLC.Soundness.evalBuiltin_MkCons_type_mismatch_error`; `Moist.SMT.UPLC.Soundness.evalBuiltin_WriteBits_type_mismatch_error` | A head/index-list element whose recursive type differs from the consumer metadata produces the ledger error path. |
| T15 | `Moist.SMT.UPLC.Soundness.caseConstant_Unit_success`; `caseConstant_Unit_error`; `caseConstant_Bool_success`; `caseConstant_Bool_error`; `caseConstant_Integer_success`; `caseConstant_Integer_error`; `caseConstant_List_success`; `caseConstant_List_error`; `caseConstant_Pair_success`; `caseConstant_Pair_error` (all in namespace `Moist.SMT.UPLC.Soundness`) | Each of the five PV11-caseable constant universes selects the exact branch/arguments when in range and follows the exact error path for missing or malformed alternatives. |
| T16 | `Moist.SMT.UPLC.Soundness.caseConstant_Data_error`; `caseConstant_Array_error`; `caseConstant_ByteString_error`; `caseConstant_String_error` (same namespace) | Each listed non-caseable universe always follows the ledger error path; no branch is silently selected. |
| T17 | `Moist.SMT.UPLC.Soundness.evalSym_profile_activeOk_sound`; `Moist.SMT.UPLC.Soundness.evalSym_profile_activeError_sound` | For preflight-accepted inputs, every active symbolic success/error is simulated by the exact concrete CEK result after the recursive-type and profile repair. |

## T10 exact builtin-root expansion

For each literal `B` in the set below, the registry contains these exact roots:

- `Moist.SMT.UPLC.Soundness.evalBuiltinSym_active_ok_B`
- `Moist.SMT.UPLC.Soundness.evalBuiltinSym_active_error_B`
- `Moist.SMT.UPLC.Soundness.evalBuiltinSym_active_ok_typed_B`

The first two names already exist at baseline and must remain individually
audited after their statements change. The third is new and states that every
active successful outcome satisfies `TypedConstCanonical` at the builtin's
exact result type.

```text
FstPair SndPair ChooseList MkCons HeadList TailList NullList
ConstrData MapData ListData UnConstrData UnMapData UnListData
MkPairData MkNilData MkNilPairData WriteBits DropList
IndexArray LengthOfArray ListToArray ExpModInteger
```

Literal substitution is part of this registry: wildcard or aggregate-only
roots do not satisfy T10. The two aggregate dispatchers
`Moist.SMT.UPLC.Soundness.evalBuiltinSym_active_ok` and
`Moist.SMT.UPLC.Soundness.evalBuiltinSym_active_error` remain additional
controlling roots.

## Axiom and statement gate

The only approved foundation axioms are `propext`, `Classical.choice`, and
`Quot.sound`. At the implementation checkpoint:

1. all concrete names above must resolve;
2. Lean-normalized types and SHA-256 digests must be recorded per root;
3. every root's exact `#print axioms` output must be recorded;
4. the local transitive import/declaration closure must be regenerated; and
5. the closure must contain no project `axiom`, `sorry`, `admit`, or `sorryAx`.

The baseline 132-root inventory is separately frozen in `axiom-roots.txt`.
