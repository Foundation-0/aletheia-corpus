set -eu
export LC_ALL=C
cd deliverable
test ! -e lean/.lake
if find . \( -type l -o -name '*.o' -o -name '*.pyc' -o -name '*.html' -o -name '.lake' -o -name '__pycache__' \) | grep .; then exit 1; fi
if grep -rIniE '—|\.lake/|__pycache__|\.pyc\b|\.html\b|/home/|/Users/|LOCAL[0-9]|LPI-|SOP-|Track S|EXP-Q|AUDIT-|CS-|OpenAI|Anthropic|Codex|Claude|ChatGPT|Gemini|deepseek|grok|llama' .; then exit 1; fi
find . -type f ! -name SHA256SUMS -printf '%P\n' | sort | xargs sha256sum >SHA256SUMS
sha256sum -c SHA256SUMS > ../inplace
count=$(wc -l < SHA256SUMS)
digest=$(sha256sum SHA256SUMS | cut -d' ' -f1)
cd ..
archive=ramsey-ds1-wave2.tar.gz
tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner -czf "$archive" deliverable
arhash=$(sha256sum "$archive" | cut -d' ' -f1)
dest=$(mktemp -d "$PWD/extract.XXXXXXXX")
tar -xzf "$archive" -C "$dest"
diff -r --no-dereference deliverable "$dest/deliverable"
(cd "$dest/deliverable" && sha256sum -c SHA256SUMS) >extracted
cmp inplace extracted
receipt=ASTRA_LOCAL38_RECEIPT.md
sed -e "s/COUNT/$count/g" -e "s/MANIFEST/$digest/g" -e "s/ARCHIVE/$arhash/g" receipt.template > "$receipt"
test "$(wc -l < "$receipt")" -le 35
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict "$receipt" deliverable/README.md >prose.log || { cat prose.log; exit 1; }
cat prose.log
wc -l "$receipt" inplace extracted
sha256sum deliverable/SHA256SUMS "$archive"
date -u
