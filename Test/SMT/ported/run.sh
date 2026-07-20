#!/usr/bin/env bash
set -euo pipefail

test_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
compiler_source="${PLUTUSS_SMT_COMPILER_SOURCE:-${test_root}/src}"
chez="${CHEZ:-/home/sho/.local/bin/chez}"

if [[ ! -x "${chez}" ]]; then
  chez="$(command -v chez)"
fi

export CHEZSCHEMELIBDIRS="${compiler_source}${CHEZSCHEMELIBDIRS:+:${CHEZSCHEMELIBDIRS}}"

tests=(
  Test/SMT/ported/builtin-policy.ss
  Test/SMT/ported/checked-boundary.ss
  Test/SMT/ported/prelude-dag-z3.ss
  Test/SMT/ported/recursive-const-identity.ss
  Test/SMT/ported/query-assertions-z3.ss
  Test/SMT/ported/solver-strict.ss
  Test/SMT/ported/solver-api-order.ss
  Test/SMT/ported/general-observations-z3.ss
  Test/SMT/ported/ground-builtins-z3.ss
  Test/SMT/ported/symbolic-builtins-z3.ss
)

cd "${test_root}"
for test in "${tests[@]}"; do
  printf 'RUN %s\n' "${test}"
  if command -v taskset >/dev/null 2>&1; then
    taskset -c 0-7 "${chez}" --script "${test}"
  else
    "${chez}" --script "${test}"
  fi
done
