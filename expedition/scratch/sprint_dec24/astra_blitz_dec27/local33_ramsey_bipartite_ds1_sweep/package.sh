#!/bin/bash
set -eu -o pipefail
grep -q '^rc 0 ' cleanchecker.log
test "$(grep -c "^summary: 0 failure(s), 0 warning(s)" prose.log)" -eq 4
{
echo 'Verification on 27 December 2026'
echo 'CPU affinity restricted to two logical CPUs. Device visibility disabled.'
echo 'OMP_NUM_THREADS=2 and LEAN_NUM_THREADS=1'
echo 'Resident memory sampled over the process tree at 35 ms intervals, in KiB.'
echo ''
echo 'Lean 4.37.1, clean lake build --wfail'
cat clean.log
echo ''
echo 'Fresh replay of Ramsey'
cat cleanchecker.log
echo ''
echo 'Independent C++17 and Python verification'
echo 'Run 1 uses C++17. Runs 2 to 4 use sets.py. Runs 5 to 7 use faces.py.'
echo 'For each script the flags are -I -B, -I -O -B, then -I -B -W error.'
cat finalaudit.log
echo ''
echo 'Structural counts'
cat aux.log
echo ''
echo 'Public writing checks'
sed 's#deliverable/##' prose.log
} >deliverable/verification.txt
mv deliverable/lean/.lake working/clean-build
(
 cd deliverable
 find . -type f ! -name SHA256SUMS -print0 |LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
 sha256sum -c SHA256SUMS > ../in_place.log
)
tar --sort=name --owner=0 --group=0 --numeric-owner -czf ramsey-extensions.tar.gz deliverable
mkdir -p unpacked
tar -xzf ramsey-extensions.tar.gz -C unpacked
(cd unpacked/deliverable && sha256sum -c SHA256SUMS >../../extracted.log)
diff -r deliverable unpacked/deliverable
cmp in_place.log extracted.log
wc -l deliverable/SHA256SUMS in_place.log extracted.log
sha256sum deliverable/SHA256SUMS ramsey-extensions.tar.gz
