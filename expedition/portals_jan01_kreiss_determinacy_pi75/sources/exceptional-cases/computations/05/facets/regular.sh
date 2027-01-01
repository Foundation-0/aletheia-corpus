#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
g++ -O3 -std=c++17 -ftrapv -DPRIME=1000003 "$src/exact.cpp" -o exact1
g++ -O3 -std=c++17 -ftrapv -DPRIME=1000033 "$src/exact.cpp" -o exact2
./exact1 E7 >A7r
./exact2 E7 >A7check
cmp A7r A7check
python3 - <<'PY'
import numpy as np,itertools as it
A=set()
for l in open('A7r'):
 if l.startswith('A '):
  a=np.array(list(map(int,l.split()[1:]))).reshape(3,7)
  A.update(tuple(a[list(p)].ravel()) for p in it.permutations(range(3)))
assert len(A)==396120
assert A==set(map(tuple,np.loadtxt('E7',dtype=int)))
print('regular rows verified',len(A))
PY
