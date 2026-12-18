#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1"
if [ "$#" -eq 0 ]; then set -- Growth Early Wide Bridge; fi
exec timeout -k 5 1900 bwrap --unshare-all --new-session --die-with-parent --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --chdir /tmp --setenv LEAN_PATH /tmp --setenv LEAN_SYSROOT "$tc" /usr/bin/bash -euc '
src=$1
bin=$2
shift 2
timeout -k 5 15 "$bin/lean" --version
for module in "$@"; do
  echo "Checking $module"
  cp "$src/$module.lean" .
  timeout -k 5 250 "$bin/lean" -o "$module.olean" "$module.lean"
  timeout -k 5 300 "$bin/leanchecker" --fresh --verbose "$module"
  echo "leanchecker --fresh $module RC=0"
done
' lean-check "$PWD" "$tc/bin" "$@"
