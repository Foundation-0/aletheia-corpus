# Replaying the restricted results

From the directory containing this file, use Bash and an x86-64 C++20 compiler with OpenMP and unsigned 128-bit integers. The two prior files used in the edit calculations remain in the adjacent directory `../full_solve_151`. The Lean project is pinned to 4.37.1 and uses only Init.

```bash
set -euo pipefail
sha256sum --check SHA256SUMS
timeout -k 5 420 bash edits/replay.sh
(
  cd cayley
  tmp=$(mktemp -d)
  trap 'rm -- "$tmp/verify" && rmdir "$tmp"' EXIT
  timeout -k 5 30 g++ -std=c++20 -march=native -O3 verify.cpp -o "$tmp/verify"
  gzip -dc certificates.txt.gz | timeout -k 5 180 "$tmp/verify" 2 45 | diff verification.txt -
  timeout -k 5 30 python -I -B check_binary.py | diff checked-binary.log -
)
timeout -k 5 300 bash folkman/replay.sh | diff folkman/parity.log -
timeout -k 5 350 bash lean/replay.sh
```

The [Cayley notes](cayley/README.md) also describe optional regeneration of the compressed witnesses. The [hand proof](proof/THEOREM.md), [diamond estimate](proof/DIAMONDS.md), [other families](proof/FAMILIES.md) and noncomputational parts of the other notes require mathematical review. Passing the commands does not establish the full conjecture.
