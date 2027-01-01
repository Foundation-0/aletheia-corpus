#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
old="$src/../base"
work="$(mktemp -d)"
echo "working in $work" >&2
cd "$work"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cp "$src"/{RA2,RA3,RA4,RA5,RA6,RD4,RD5,lower.py,head.in,queue.in,bounds.py,cover.py,audit.py,execute.py,expand.py,sector?.py,verify.py,followq.sh,stageq.py} .
cp "$old"/{RE6,RD6} .
gzip -dc "$src/thin2.gz" >thin2
g++ -O3 -ftrapv -std=c++17 "$old/facets.cpp" -o facets
g++ -O3 -ftrapv -std=c++17 "$old/slice.cpp" -o scheck
g++ -O3 -march=native -std=c++17 "$src/quick.cpp" -o quick
g++ -O3 -march=native -std=c++17 -fno-strict-aliasing "$src/strong.cpp" -o strong
for f in smallcone smallcone2;do
 g++ -O3 -march=native -std=c++17 -fPIC -shared "$src/$f.cpp" -o "$f.so"
done
for g in A2 A3 A4 A5 A6 D4 D5 D6 E6 E7;do ./facets "$g" >"$g";done
bash "$src/regular.sh"
python3 lower.py
for g in D6 E6;do python3 "$old/basis.py" "$g" cover 1;done
./scheck <thin2
python3 "$src/disjoint.py" "$src/disjoint7.gz"
./scheck <disjoint.rows
python3 bounds.py
python3 cover.py
python3 execute.py "${1:-1}"
python3 audit.py
./scheck <final.rows
