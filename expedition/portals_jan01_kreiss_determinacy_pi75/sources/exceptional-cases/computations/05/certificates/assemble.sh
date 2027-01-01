#!/usr/bin/env bash
# From the chunk directory, after job.sh and check-chunk.sh have finished.
set -euo pipefail
dest=$1
mkdir -p "$dest"
export LC_ALL=C
test "$(ls chunk.????.zst|wc -l)" = 256
test "$(ls .checks/chunk.????|wc -l)" = 256
printf 'chunk\trows\tboundary\tdecompositions\texception\toffset\tbytes\tsha256\n' > "$dest/ranges.tsv"
offs=0
for a in chunk.????; do
  read -r n b d e < ".checks/$a"
  read -r _ _ nw _ bw _ s _ l _ < <(tail -n1 ".wlogs/$a")
  test "$n" = "$nw"
  test "$b" = "$bw"
  test "$n" = "$((b+d+e))"
  test "$n" = "$((b+s+l))"
  bytes=$(stat -c%s "$a.zst")
  sha=$(sha256sum "$a.zst" | cut -c 1-64)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$a" "$n" "$b" "$d" "$e" "$offs" "$bytes" "$sha" >> "$dest/ranges.tsv"
  offs=$((offs+bytes))
done
awk 'NR>1{n+=$2;b+=$3;d+=$4;e+=$5} END {print "rows",n,"boundary",b,"decompositions",d,"exception",e; if(n!=33832326||e!=1||n!=b+d+e)exit 1}' "$dest/ranges.tsv" |tee "$dest/summary.txt"
cat chunk.????.zst > "$dest/E7-witnesses.zst"
cd "$dest"
test "$(stat -c%s E7-witnesses.zst)" = "$offs"
zstd -qt E7-witnesses.zst
sha256sum E7-witnesses.zst ranges.tsv summary.txt > SHA256SUMS
cat SHA256SUMS
