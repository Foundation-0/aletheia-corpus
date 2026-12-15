#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
build=$(mktemp -d ./verification/lean.XXXXXXXX)
trap 'rm -rf "$build"' EXIT
LAKE_SERIAL=1 flock /tmp/lean_build.lock lean --version | tee verification/lean-version.log
for name in BalaSupercongruence HypAtiyahSutcliffe; do
    if grep -nE '\b(sorry|admit|axiom)\b' "$name.lean"; then exit 1; fi
    LAKE_SERIAL=1 flock /tmp/lean_build.lock lean "$name.lean" 2>&1 | tee "verification/$name.log"
    if grep -v 'does not depend on any axioms$' "verification/$name.log"; then exit 1; fi
    test "$(grep -c '^#print axioms ' "$name.lean")" = "$(wc -l < "verification/$name.log")"
    LAKE_SERIAL=1 flock /tmp/lean_build.lock lean -o "$build/$name.olean" "$name.lean" >/dev/null
done
LEAN_PATH="$build" LAKE_SERIAL=1 flock /tmp/lean_build.lock lean verification/CheckAxioms.lean 2>&1 | tee verification/axioms.log
if grep -iE 'warning|error' verification/axioms.log; then exit 1; fi
