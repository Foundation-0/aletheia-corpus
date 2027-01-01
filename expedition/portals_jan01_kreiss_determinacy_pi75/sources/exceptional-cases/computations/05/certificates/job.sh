set -eo pipefail
./witness thin2 <"$1" 2>".wlogs/$1" | zstd -q -3 -c >"$1.result"
test "$(stat -c%s "$1")" = "$(zstd -cdq "$1.result" |wc -c)"
mv "$1.result" "$1.zst"
