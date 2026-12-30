#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export PYTHONUNBUFFERED=1
prog=verify_pr102_wave6_independent.py
mkdir -p receipts
python3 -I -B -c 'import ast,sys;sys.exit(any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(open(sys.argv[1]).read()))))' "$prog"
python3 -I -B -c 'import numpy,scipy,sys;print(sys.version, numpy.__version__,scipy.__version__)' > receipts/environment.txt
g++ --version | head -1 >> receipts/environment.txt
python3 -I -B "$prog" > receipts/normal.stdout 2> receipts/normal.stderr & a=$!
python3 -I -O -B "$prog" > receipts/optimized.stdout 2> receipts/optimized.stderr & b=$!
python3 -I -B -W error "$prog" > receipts/warnings.stdout 2> receipts/warnings.stderr & c=$!
wait "$a"
wait "$b"
wait "$c"
for tag in normal optimized warnings; do
    cmp receipts/normal.stdout "receipts/$tag.stdout"
    test ! -s "receipts/$tag.stderr"
done
sha256sum "$prog" receipts/*.stdout | tee receipts/r4.sha256
echo "R4 passed 3/3, no Assert nodes, stderr empty"
