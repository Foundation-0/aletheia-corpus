#!/usr/bin/env bash
# Verify saved certificates. To regenerate them first use bash forms/generate.sh.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
bin=$(mktemp -d "$PWD/.replay.XXXXXXXX")
trap 'rm -rf "$bin"' EXIT
compile() {
  g++ -O3 -std=c++20 -Wall -Wextra "$1" -lgmpxx -lgmp -o "$bin/$2"
}
compile forms/check.cpp check
compile forms/base.cpp base
compile local/runge.cpp runge
compile runs/chains.cpp chains
python -B -I controls/compare.py | diff -u controls/controls.log -
bash lean/run.sh | diff -u lean/result.log -
(
  cd forms
  "$bin/check" | diff -u check.log -
  python -B -I mutate.py "$bin/check" | diff -u mutations.log -
  "$bin/base" | diff -u base.log -
  "$bin/base" divides | diff -u divides.log -
)
"$bin/runge" 8 22 64 | diff -u local/base.csv -
"$bin/chains" | diff -u runs/chains.log -
echo 'PASS controls, Lean lemma, all form certificates, base ranges, divisor chains'
if [ "${1:-}" = full ]; then
  "$bin/runge" 8 150 | diff -u local/runge.csv -
  bash crt/reproduce.sh
  echo 'PASS rational powers and segmented sieve'
fi
