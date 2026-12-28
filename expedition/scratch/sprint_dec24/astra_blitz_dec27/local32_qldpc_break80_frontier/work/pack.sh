#!/usr/bin/env bash
set -euo pipefail
test "$(pwd -P)" = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier"
grep -F 'fresh RC=0' work/formalrc
grep -F 'nextpy -W error verified' work/nextrc
grep -F 'matched audit.txt' work/allreplay
python3 -I -B work/reconcile.py all
bash deliverable/verify.sh audit
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict |tee work/prose.log
for f in deliverable/METHODS.md deliverable/WHY_PEEL.md; do
  python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$f" --dupes --strict |tee -a work/prose.log
done
rm -rf -- deliverable/lean/.lake
(
  cd deliverable
  test ! -e lean/.lake
  test -z "$(find . -name __pycache__ -o -type l -o -name .git -o -name '*.olean' -o -name '.verify*')"
  find . -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
  sha256sum -c SHA256SUMS >../work/check-inplace
  python3 -I -B src/export.py ../work/check.zip |cmp results/export.txt -
  cmp ../work/check.zip ../challenge-codes.zip
)
tar --sort=name --owner=0 --group=0 --numeric-owner --mtime='2026-12-27 00:00:00Z' -cf - deliverable |gzip -n -9 >deliverable.tar.gz
d=$(mktemp -d "$PWD/work/verify.XXXXXXXX")
tar -xzf deliverable.tar.gz -C "$d"
(cd "$d/deliverable" && sha256sum -c SHA256SUMS >../../check-unpacked && bash verify.sh audit)
diff -rq deliverable "$d/deliverable"
cmp work/check-inplace work/check-unpacked
wc -l deliverable/SHA256SUMS work/check-inplace work/check-unpacked
sha256sum deliverable/SHA256SUMS deliverable.tar.gz challenge-codes.zip
