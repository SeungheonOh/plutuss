#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd "$(dirname "$0")/../.." && pwd)
scheme=${CHEZ:-/home/sho/.local/bin/chez}

if [[ ! -x "$scheme" ]]; then
  scheme=$(command -v chez)
fi

if [[ -n "${CHEZSCHEMELIBDIRS:-}" ]]; then
  export CHEZSCHEMELIBDIRS="$repo_root/src:$CHEZSCHEMELIBDIRS"
else
  export CHEZSCHEMELIBDIRS="$repo_root/src"
fi

cd "$repo_root"

for test in \
  Test/SMT/compiler-syntax-smoke.ss \
  Test/SMT/aggregate-facade.ss \
  Test/SMT/constant-provenance.ss \
  Test/SMT/constant-provenance-matrix.ss \
  Test/SMT/structural-prelude.ss
do
  echo "RUN $test"
  "$scheme" --script "$test"
done

PLUTUSS_SMT_COMPILER_SOURCE="$repo_root/src" \
  CHEZ="$scheme" \
  Test/SMT/ported/run.sh
