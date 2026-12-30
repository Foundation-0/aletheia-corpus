#!/usr/bin/env bash
set -eu
export CUDA_VISIBLE_DEVICES="" TMPDIR="$PWD" OMP_NUM_THREADS=4
python3 -I -B - <<'PY' > numerical_input.txt
import gzip,json,pathlib
doc=json.loads(gzip.decompress((pathlib.Path.home()/'.cache/aletheia-snaps/kg3_werner_blinded_r1/kg3_certificate.json.gz').read_bytes()))
for weight,ab in doc['pairs']:
    print(weight)
    for s in ab:
        print(s['M'])
        for row in s['coef']:
            print(*row)
PY
g++ -O3 -march=native -mprefer-vector-width=512 -fopenmp numerical.cpp -o numerical
./numerical
