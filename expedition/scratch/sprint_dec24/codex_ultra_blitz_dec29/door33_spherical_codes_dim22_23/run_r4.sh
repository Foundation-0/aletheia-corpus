#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES=""
mkdir -p receipts
python -I -B -W error - <<'PY'
import ast
from pathlib import Path
for f in Path('.').rglob('*.py'):
    tree=ast.parse(f.read_text())
    for node in ast.walk(tree):
        if isinstance(node,ast.Assert):
            raise ValueError(f'{f} contains an assertion')
        if f.name.startswith('verify_') and ((isinstance(node,ast.Constant) and type(node.value) in (float,complex)) or (isinstance(node,ast.Name) and node.id in ('float','complex'))):
            raise ValueError(f'{f} contains inexact arithmetic')
print('Source audit passed')
PY
run_checks() {
    local name="$1"
    shift
    python "$@" verify_door33_spherical_codes.py > "receipts/$name.txt"
    python "$@" prior_art/literature/screen.py > "receipts/literature-$name.txt"
}
run_checks isolated -I -B
run_checks optimized -I -O -B
run_checks warnings -I -B -W error
for prefix in '' literature-; do
    cmp "receipts/${prefix}isolated.txt" "receipts/${prefix}optimized.txt"
    cmp "receipts/${prefix}isolated.txt" "receipts/${prefix}warnings.txt"
done
(cd codes && sha256sum --check --quiet SHA256SUMS)
(cd prior_art/literature && sha256sum --check --quiet SHA256SUMS)
{
    date -u +%FT%TZ
    python --version
    echo 'CUDA_VISIBLE_DEVICES=""'
    echo 'python -I -B | python -I -O -B | python -I -B -W error'
    sha256sum verify_door33_spherical_codes.py codes/SHA256SUMS comparisons.csv review_integer_directions.zip
    sha256sum receipts/{isolated,optimized,warnings,literature-isolated,literature-optimized,literature-warnings}.txt
    tail -2 receipts/isolated.txt
    echo '3/3 exit zero and byte-identical stdout for both scripts, no bare assertions'
} | tee receipts/R4.txt
