#!/bin/bash
set -euo pipefail
for opts in '-I -B' '-I -O -B' '-I -B -W error'; do
  python3 $opts choose.py
  python3 $opts assemble.py
  python3 $opts verify.py
  for script in books fixture; do
     "$HOME/.venvs/aletheia-gpu/bin/python3" $opts "deliverable/src/$script.py"
  done
done
for name in README BENCHMARK; do
    python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py "deliverable/$name.md" --dupes --strict | tee "logs/$name.gate"
    grep -q '0 failure(s), 0 warning(s)' "logs/$name.gate"
done
(
    cd deliverable
    find . -type f ! -name SHA256SUMS -print0 | LC_ALL=C sort -z | xargs -0 sha256sum >SHA256SUMS
    ./reproduce_cpu.sh >../logs/reproduction
    sha256sum -c SHA256SUMS >../logs/sha
    sha256sum SHA256SUMS
)
for opts in '-I -B' '-I -O -B' '-I -B -W error'; do
   python3 $opts receipt.py
done
wc -l GPU_STRIKE3_RECEIPT.md logs/sha
