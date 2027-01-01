#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
old="$src/../base"
work="$(mktemp -d)"
echo "working in $work" >&2
cd "$work"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cp "$old/RQ4" "$old/MQ4" "$src/m4solve.py" .
g++ -std=c++17 -O3 -ftrapv "$old/facets.cpp" -o facets
g++ -std=c++17 -O3 -ftrapv "$old/slice.cpp" -o scheck
g++ -std=c++17 -O3 -march=native -I"$old" "$src/m4fast.cpp" -o m4split
./facets E7 >E7
bash "$src/regular.sh"
python3 "$old/slice.py" 4 --supports | tee cover.log
grep '^node 4 rays 21169 facets 36150 necessary 311456' cover.log
python3 "$src/rank.py"
python3 - <<'PY'
exec(open("m4solve.py").read().split("J=[")[0])
np.savetxt("m4rays",X,fmt="%d")
PY
./scheck <m4rays
python3 m4solve.py -1 6 0 1 5 2 4 3
cat m4cand-1 m4cand6 m4cand0 m4cand1 m4cand5 m4cand2 m4cand4 m4cand3 | ./m4split >m4left
cmp m4left "$src/m4left"
./scheck <m4left
