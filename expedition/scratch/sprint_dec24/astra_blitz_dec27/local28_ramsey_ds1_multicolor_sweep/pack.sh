set -euo pipefail
rm -rf deliverable/lean/.lake
test -z "$(find deliverable \( -name .lake -o -name __pycache__ -o -name '*.olean' -o -name '*.pyc' -o -type l \) -print)"
(cd deliverable && find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort | xargs sha256sum > SHA256SUMS && sha256sum -c SHA256SUMS) > runs/inplace.log
archive=biclique-ramsey-49-61.tar.gz
tar --sort=name --mtime='2026-12-27 00:00:00Z' --owner=0 --group=0 --numeric-owner -cf - deliverable | gzip -n > "$archive"
out=$(mktemp -d "$PWD/tmp/extracted.XXXXXXXX")
tar xzf "$archive" -C "$out"
(cd "$out/deliverable" && sha256sum -c SHA256SUMS && python3 -I -B -W error rebuild.py) > runs/extracted.log
diff -r deliverable "$out/deliverable"
wc -l deliverable/SHA256SUMS
grep -c ': OK$' runs/inplace.log
grep -c ': OK$' runs/extracted.log
sha256sum deliverable/SHA256SUMS "$archive"
