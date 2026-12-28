#!/usr/bin/env bash
set -euo pipefail
test "$(tail -n1 evidence/normal.txt)" = PASS
cmp evidence/normal.txt evidence/optimized.txt
cmp evidence/normal.txt evidence/warnings.txt
test "$(tail -n1 evidence/ubsan.txt)" = PASS
sha256sum -c evidence/oeis.sha256
python3 -I -B lock.py
lean +leanprover/lean4:v4.37.1 -j1 deliverable/src/Blocks.lean
python3 -I -B "$HOME/Projects/expedition/tools/sop27_generative_gate.py" --files WHY_COUNT.md WHY_ROTATIONS.md --modules count forward rotations Blocks endpoints check remainders --derived equal_scores_iff internal_score > evidence/why.json
cd deliverable
if grep -Enr '(^|[^[:alnum:]_])assert([^[:alnum:]_]|$)|[.][.]/|/home/|/Users/|/tmp/|LPI-|SOP-|ASTRA_|BRIEF_|sprint_dec24|oeis_a380592' .; then exit 1; fi
test -z "$(find . \( -name __pycache__ -o -name '*.pyc' -o -type l \) -print)"
find . -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS | tee ../evidence/checksums.txt
cd ..
python3 -I -B report.py
test "$(wc -l < ASTRA_A380592_REPORT.md)" -le 45
gate="$HOME/.agents/skills/apros/scripts/verify_apros_gate.py"
if ! test -f "$gate"; then gate="$HOME/Projects/expedition/scripts/verify_apros_gate.py"; fi
python3 -I -B "$gate" --dupes --strict deliverable/README.md deliverable/RESULTS.md ASTRA_A380592_REPORT.md deliverable/BOUND.md | tee evidence/apros.txt
grep -F '0 failure(s), 0 warning(s)' evidence/apros.txt
