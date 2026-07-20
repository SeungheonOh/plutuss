;;; (plutuss) — convenience aggregate: re-exports the public API so callers can
;;; just (import (plutuss)) instead of importing each sub-library.
(library (plutuss)
  (export ;; front-end / machine
          parse-program name->debruijn machine-run
          ;; output
          pretty-program pretty-term term-alpha-eq? const-eq? bytevector->hex
          ;; flat / cbor codecs
          flat-encode-program flat-decode-program cbor-encode cbor-decode
          ;; syntax DSL (+ auxiliary keywords)
          uplc uplc-program uplc-eval uplc-run hex ->bytes
          define-uplc-syntax
          lam con builtin constr I B List Map Constr
          integer bytestring bool unit data pair
          ;; budget + errors + misc
          get-cpu-spent get-mem-spent get-mach-logs i64-max i64-min
          parse-err? eval-fail? parse-err-msg eval-fail-msg
          parse-error eval-failure builtin-lookup hex->bytevector
          ;; SMT-LIB v2 target (universal value sort V + z3 bridge)
          s-int s-bool s-str s-atom s-app s-tag
          sNot sAnd sOr sImplies sIte sEq sNe sAll sAny sOrs s-beq s-render
          ssort-render sanitize
          v-int v-as-int v-bool v-as-bool v-bs v-as-bs v-str v-as-str v-unit
          v-data v-as-data v-list v-as-list v-dlist v-as-dl v-pdlist v-as-dm
          v-arr v-as-arr v-pair v-fst v-snd v-paird v-fst-d v-snd-d
          v-constr v-ctag v-cargs v-g1 v-as-g1 v-g2 v-as-g2 v-ml v-as-ml
          v-is-con v-con-name v-sis-con
          d-constr d-map d-list d-i d-b d-tag d-args d-entries d-elems d-ival d-bval
          vl-nil vl-cons vl-hd vl-tl vl-is-nil vl-of-list vl-sis-nil vl-shd vl-stl
          dl-nil dl-cons dl-hd dl-tl dl-is-nil dl-of-list dl-sis-nil dl-shd dl-stl
          dm-nil dm-cons dm-key dm-val dm-tl dm-is-nil dm-of-list
          seq-empty seq-empty-sort seq-unit seq-len seq-nth seq-append seq-extract seq-of-bytes
          str-append op-add op-sub op-mul op-div op-mod op-lt op-le op-gt op-ge op-neg
          prelude datatype-preamble opaque-ufs ufdecl-render
          make-smt-script make-smt-script/decls
          smt-script-consts smt-script-side smt-script-asserts smt-script-decls
          smt-script->smtlib z3-command run-z3 z3-check z3-model
          ;; UPLC -> SMT denotational symbolic compiler
          sv-const sv-dyn sv-fo sv-pair sv-lam sv-delay sv-constr sv-builtin sv-choice symv-tag
          sc-integer sc-bytes sc-string sc-bool sc-unit sc-data sc-const-list
          sc-data-list sc-pair-data-list sc-pair-data sc-array sc-g1 sc-g2 sc-ml
          outcome-tag outcome-pc outcome-val ok err timeout bind-out map-pc
          encode-val? as-int as-bytes as-string as-bool as-data as-const-list
          as-data-list as-pair-data-list as-array
          symr symr-inc symr-err symr-val junk
          merge-val sym-merge reify-fo reify-v reify-err
          const->sexpr data->sexpr const-literal sym-lookup
          builtin-name builtin-spec expected-args
          make-assumption-call assumption-call? current-assumption-fuel
          sym-eval eval-sym sym-apply apply-sym sym-force force-sym sym-case case-sym
          eval-builtin-sym
          mk-input uplc-symbolic-compile default-fuel
          compiled-result compiled-consts compiled-sides
          okBoolTrueCond okBoolCond okIntEqCond okValEqCond errorCond timeoutCond
          goal-equals-v goal-returns-bool goal-returns-int
          goal-errors goal-succeeds goal-indeterminate
          compiled->script compiled->smtlib
          ;; Current refinement-independent UPLC -> SMT compiler
          smt-parameter smt-normalize-term smt-normalize-text-term
          smt-normalize-flat-term smt-normalize-assertion
          smt-normalize-flat-assertion smt-normalize-query
          smt-normalize-flat-query
          symbolic-integer symbolic-boolean symbolic-bytes symbolic-string
          symbolic-data symbolic-value symbolic-constructor-tag
          symbolic-declaration? symbolic-declaration-name
          symbolic-declaration-sort symbolic-declaration-value
          symbolic-declaration-assumptions
          symbolic-declaration-with-assumptions
          expectation-succeeds expectation-error expectation-bool expectation-int
          assertion-expecting assertion-succeeds assertion-returns-bool
          assertion-returns-int assertion-errors assertion-applied-with
          assertion-applied assertion-result-satisfies
          assertion-result-satisfies-with assertion-on-parameter
          assertion-on-parameter-with assertion-on-parameters
          assertion-on-parameters-with assertion-result-and-parameters-satisfy
          assertion-result-and-parameters-satisfy-with
          assertion-on-parameter-checked assertion-on-parameters-checked
          asserted-term-of asserted-term-erase asserted-term-asserting
          asserted-term-asserting-all asserted-term-expecting
          asserted-term-succeeds asserted-term-returns-bool
          asserted-term-returns-int asserted-term-errors
          asserted-term-applied-with asserted-term-applied
          asserted-term-applied-to-declarations-with
          asserted-term-applied-to-declarations
          asserted-term-result-satisfies-with asserted-term-result-satisfies
          asserted-term-applied-result-satisfies-with
          asserted-term-applied-result-satisfies
          uplc-query-of-term uplc-query-erase uplc-query-target
          uplc-query-with-expectation uplc-query-apply-arguments
          uplc-query-consume-result uplc-query-asserting
          uplc-query-asserting-all
          compile-checked compile-succeeds compile-bool-true
          compile-bool-equal compile-int-equal compile-error
          compile-with-assertions-checked
          compile-assertions-satisfiable-checked
          compile-assertion-queries-checked compile-uplc-query-checked
          compile-uplc-query-queries-checked
          smt-compile smt-compile-succeeds smt-compile-bool-true
          smt-compile-bool-equal smt-compile-int-equal smt-compile-error
          smt-compile-flat smt-compile-flat-succeeds
          smt-compile-flat-bool-true smt-compile-flat-bool-equal
          smt-compile-flat-int-equal smt-compile-flat-error
          smt-compile-query smt-compile-flat-query
          compiled-smt-query? compiled-query-smtlib
          compiled-query-status-smtlib compiled-query-script-copy
          compiled-assertion-queries? compiled-assertion-satisfiability
          compiled-assertion-target
          smt-command-script? smt-script-commands smt-script-assertions
          smt-render-script smt-render-script-dag
          smt-render-expr smt-render-expr-dag smt-render-expr-dag-result
          smt-dag-render-result? smt-dag-render-text
          smt-dag-render-bindings
          solve-compiled-query solve-uplc-query solve-flat-uplc-query z3-result?
          z3-result-status z3-result-model-output smt-z3-command
          ;; UPLC-predicate refinement checker
          current-refinement-fuel clear-refinements!
          define-upred define/refined define-refined define/refined-rec
          refined-call recur verify/refine
          register-upred! register-upred-structural! lookup-upred upred?
          register-refined! register-refined-rec! lookup-refined refined-function?
          refined-function-term refined-function-inline-term refined-function-body
          refined-may-fail? refined-fails-when
          eval-predicate eval-predicate-call
          predicate-true-cond predicate-false-cond predicate-error-cond
          predicate-timeout-cond predicate-non-bool-cond predicate-violation-cond
          check-refinement verify-refined-function
          refinement-verification? refinement-verification-name refinement-verification-ok?
          refinement-verification-obligations refinement-verification-compiled
          refinement-obligation? refinement-obligation-name refinement-obligation-kind
          refinement-obligation-expected refinement-obligation-actual
          refinement-obligation-ok? refinement-obligation-smtlib
          refinement-report display-refinement-report
          term->debruijn/free normalize-refinement-spec normalize-return-spec)
  (import (plutuss base) (plutuss value) (plutuss cbor) (plutuss cost)
          (plutuss state) (plutuss builtins) (plutuss machine)
          (plutuss frontend) (plutuss output) (plutuss flat) (plutuss dsl)
          (plutuss smt) (plutuss compile) (plutuss refine)
          (rename (plutuss smt compiler)
                  (z3-command smt-z3-command))))
