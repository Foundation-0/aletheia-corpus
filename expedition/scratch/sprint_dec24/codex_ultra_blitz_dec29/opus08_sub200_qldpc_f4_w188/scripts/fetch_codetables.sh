#!/usr/bin/env bash
# Fetch live codetables.de GF(4) BKLC pages for a list of "n k" lines.
# Raw HTML is stored as untrusted data in live_codetables_raw/ (never executed).
set -u
LIST="$1"; OUT="$2"
mkdir -p "$OUT"
while read -r n k; do
  f="$OUT/q4_n${n}_k${k}.html"
  if [ -s "$f" ]; then continue; fi
  curl -s -m 40 -A "Mozilla/5.0 (academic-bounds-check)" \
    "https://www.codetables.de/BKLC/BKLC.php?q=4&n=${n}&k=${k}" -o "$f.tmp" && mv "$f.tmp" "$f"
  sleep 1.2
done < "$LIST"
echo FETCH_DONE
