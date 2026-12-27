#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
if [ -z "${LEAN_PATH:-}" ]; then
  LEAN_PATH=$(lake env printenv LEAN_PATH)
  export LEAN_PATH
fi
mkdir -p .lake/build/lib/lean
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
if ! lean -j2 -o .lake/build/lib/lean/UniversalCert.olean UniversalCert.lean >"$log" 2>&1; then
  cat "$log"
  exit 1
fi
cat "$log"
if grep -Eq '\b(sorry|admit|axiom|unsafe|native_decide)\b' UniversalCert.lean; then exit 1; fi
for name in $(sed -n 's/^theorem \([a-z_]*\) .*/\1/p' UniversalCert.lean); do
  grep -Eq "^'UniversalCert\.$name' (depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" "$log"
done
checker=${LEAN_CHECKER:-"$HOME/.local/bin/leanchecker"}
if [ ! -x "$checker" ]; then checker=leanchecker; fi
"$checker" --fresh -v UniversalCert
echo "Fresh replay passed for $(grep -c '^theorem ' UniversalCert.lean) theorems"
