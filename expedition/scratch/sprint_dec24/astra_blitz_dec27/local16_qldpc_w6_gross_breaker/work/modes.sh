set -euo pipefail
cd deliverable
sha256sum oracle*.py data/codes/*.json >../work/inputs.sha
run_mode(){
 local side=$1 mode=$2
 shift 2
 nice -n 14 python3 "$@" "oracle_$side.py" >"../work/$side.$mode" 2>"../work/$side.$mode.err"
}
for s in a b; do
 run_mode "$s" 1 -I -B &
 run_mode "$s" 2 -I -O -B &
 run_mode "$s" 3 -I -B -W error &
done
wait
for s in a b; do
 cmp ../work/$s.1 ../work/$s.2
 cmp ../work/$s.1 ../work/$s.3
 test "$(wc -l < ../work/$s.1)" = "$(ls data/codes|wc -l)"
 sha256sum ../work/$s.[123]
done
