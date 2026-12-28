set -eu
cd "$W"
sed -E -n 's/^theorem ([a-zA-Z0-9_]+).*/#print axioms BlockSquare.\1/p' "$F" > names
cat "$F" names > test.lean
systemd-run --user --scope -p MemoryMax=480M -p MemorySwapMax=0 -p CPUQuota=200% --quiet lean -M375 -j1 test.lean > test.log || { grep -v 'does not depend on any axioms' test.log | head -120; exit 1; }
grep -v 'does not depend on any axioms' test.log | head -30 || true
wc -l names
