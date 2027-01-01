#!/bin/bash
set -euo pipefail
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r rect inputs proofs descent drop *.cpp linear.hpp "$tmp"
cd "$tmp"
mkdir bin
case $1 in
rect)
cd rect
g++ -O3 -march=native -std=c++17 walk.cpp -o walk
mkdir new
mv runs old
mv new runs
for log in old/r[12]_445*.log; do
 (read -r prefix _ _ _ _ _ seed _ steps _ extra _ period _ cap _ attempts _ restart _ stop < "$log"
 shape=${prefix#runs/r?_}; shape=${shape%%_*}
 ./walk "$seed" "$steps" "$extra" "$period" "$cap" "$attempts" "$restart" "$prefix" "$stop" <"$shape.in" >"$prefix.log"
 cmp "$log" "$prefix.log") &
done
for pid in $(jobs -p); do wait "$pid"; done
g++ -O3 -march=native -std=c++17 lift.cpp -o lift
./lift runs/*.in | tee lifts
for f in old/*.lifts;do grep "^runs/$(basename "$f" .lifts)_" lifts >"runs/${f#old/}";done
for f in old/r[12]_445*;do cmp "$f" "runs/${f#old/}";done;;
proofs)
g++ -O3 -march=native -std=c++20 circuit.cpp -o bin/circuit
for f in proofs/*.json descent/*_J.json;do
 read -r path m n p < <(python3 -c 'import json,sys;x=json.load(open(sys.argv[1]));print(x["input"],*x["shape"])' "$f")
 bin/circuit "$path" new 1 "$m" "$n" "$p"
 python3 -c 'import json,sys;a,b=[json.load(open(f)) for f in ("new",sys.argv[1])];assert all(a[k]==b[k] for k in ("jacobian_rank","defect","terms_bitmasks"));assert b["defect"] or a==b' "$f"
done
g++ -O3 -march=native -std=c++20 descent_path.cpp -o bin/path
bin/path >new; cmp new descent/path.json
bash "$root/ghost.sh"
for f in descent/*ghost.json;do cmp "$f" "$root/$f";done;;
esac
echo PASS
