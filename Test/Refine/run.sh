#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd "$(dirname "$0")/../.." && pwd)
scheme=${CHEZ:-/home/sho/.local/bin/chez}

if [[ ! -x "$scheme" ]]; then
  scheme=$(command -v chez)
fi

export CHEZSCHEMELIBDIRS="$repo_root/src${CHEZSCHEMELIBDIRS:+:$CHEZSCHEMELIBDIRS}"

cd "$repo_root"
for test in \
  Test/Refine/aggregate-facade.ss \
  Test/Refine/frontend.ss \
  Test/Refine/artifact-parity.ss \
  Test/Refine/workflow-z3.ss \
  Test/Refine/interface-entailment-z3.ss \
  Test/Refine/exact-z3.ss \
  Test/Refine/all-kinds-z3.ss \
  Test/Refine/semantics-z3.ss \
  Test/Refine/cache-z3.ss \
  Test/Refine/solver-retry-z3.ss
do
  echo "RUN $test"
  if command -v taskset >/dev/null 2>&1; then
    taskset -c 0-7 "$scheme" --script "$test"
  else
    "$scheme" --script "$test"
  fi
done
