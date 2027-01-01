set -euo pipefail
while ! test -f "$1.zst"; do sleep 4; done
zstd -cdq "$1.zst" | ./verify "$1" >".checks/$1.part"
mv ".checks/$1.part" ".checks/$1"
