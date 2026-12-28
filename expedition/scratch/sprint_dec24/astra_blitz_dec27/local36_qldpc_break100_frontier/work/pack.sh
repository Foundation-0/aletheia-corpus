set -euo pipefail
test "$PWD" = "$W"
grep -q "fresh RC=0" work/formalrc
test ! -e deliverable/lean/.lake
cmp work/repeat.csv deliverable/results/discovery.csv
cmp work/axioms.tmp deliverable/results/axioms.csv
cmp work/end.csv deliverable/data/board.csv
python3 -I -B work/recheck.py
python3 -I -B work/checkfiles.py
(
  cd deliverable
  python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" *.md --dupes --strict |cmp results/apros.txt -
  grep -F '0 failure(s), 0 warning(s)' results/apros.txt
  python3 -I -B src/export.py ../work/last.zip |cmp results/export.txt -
  cmp ../work/last.zip ../challenge-codes.zip
  uv run --no-project --with jsonschema python -I -B src/schema.py ../work/end-schema.json |cmp results/schema.txt -
  bash verify.sh audit
  find . -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
  sha256sum -c SHA256SUMS >../work/verified
  cut -c67- SHA256SUMS | LC_ALL=C sort -c
)
tar --sort=name --owner=0 --group=0 --numeric-owner --mtime='2026-12-27 00:00:00Z' -cf - deliverable | gzip -n -9 >deliverable.tar.gz
temp=$(mktemp -d "$W/work/extracted.XXXXXXXX")
tar -xzf deliverable.tar.gz -C "$temp"
diff -rq deliverable "$temp/deliverable"
(cd "$temp/deliverable" && sha256sum -c SHA256SUMS > "$W/work/extracted-check" && bash verify.sh audit)
diff -rq deliverable "$temp/deliverable"
cmp work/verified work/extracted-check
wc -l deliverable/SHA256SUMS work/verified work/extracted-check
sha256sum deliverable/SHA256SUMS deliverable.tar.gz challenge-codes.zip
