#!/bin/bash
set -euo pipefail
source env.sh
root=$PWD
export LC_ALL=C
export CUDA_VISIBLE_DEVICES=""
sha256sum -c prereg.sha
cd deliverable
mkdir -p ../generated
python3 -I -B -W error src/replay.py ../generated > ../preflight.txt
cp ../generated/RESULTS.md .
cp ../generated/{summary.json,paired.svg} results/
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" README.md RESULTS.md --dupes --strict |tee ../prose.txt
grep -q '0 failure(s), 0 warning(s)' ../prose.txt
if grep -En 'GPU_STRIKE|EXP-Q|SOP-|LPI-|CS-|Track S|/home/|—|[Dd]ory|NVIDIA|OpenAI|[Cc]odex|[Gg]emini' README.md RESULTS.md; then exit 1; fi
if grep -rIl '/home/' .; then exit 1; fi
if find . \( -name '*.pt' -o -name '*.pth' -o -name '*.bin' -o -name '*.safetensors' -o -name '*.npy' -o -name '*.npz' -o -name '*.log' -o -name '*.pyc' -o -name '__pycache__' -o -name '*.so' -o -name '*.o' -o -type l \) -print -quit |grep -q .; then exit 1; fi
"$BLOCK_CACHE/lint/bin/ruff" check --no-cache --select F,PLW2901,S101,B023 src
python3 -I -B - <<'PY'
import ast,pathlib,xml.etree.ElementTree as ET
ET.parse("results/paired.svg")
for p in pathlib.Path('src').glob('*.py'):
    tree=ast.parse(p.read_text())
    for n in ast.walk(tree):
        if isinstance(n,ast.Assert):raise ValueError((p,n.lineno))
        if isinstance(n,(ast.For,ast.AsyncFor)):
            def names(x):
                return {v.id for v in ast.walk(x.target) if isinstance(v,ast.Name)}
            for c in ast.walk(n):
                if c!=n and isinstance(c,(ast.For,ast.AsyncFor,ast.comprehension)) and names(n)&names(c):
                    raise ValueError((p,n.lineno,names(n)&names(c)))
PY
find . -type f ! -name SHA256SUMS -printf '%P\0'|sort -z|xargs -0 sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS > ../manifest.txt
wc -l SHA256SUMS
du -sb .
test "$(du -sb .|cut -f1)" -lt 15728640
./reproduce_cpu.sh > ../cold.txt
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
    python3 $flags src/replay.py ../generated |sha256sum
done |tee ../parity.txt
sha256sum ../cold.txt SHA256SUMS
sha256sum --quiet -c SHA256SUMS
