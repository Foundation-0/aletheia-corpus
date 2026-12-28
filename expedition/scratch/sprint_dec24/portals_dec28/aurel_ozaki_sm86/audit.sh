#!/bin/bash
set -euo pipefail
p="$HOME/.venvs/aletheia-gpu/bin/python3"
export PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD/work" CUDA_VISIBLE_DEVICES=""
(cd deliverable && find . -maxdepth 1 -type f ! -name SHA256SUMS -printf '%f\n' | LC_ALL=C sort | xargs sha256sum > SHA256SUMS && sha256sum -c SHA256SUMS)
i=0
for opts in '-I -B' '-I -O -B' '-I -B -W error'; do
    "$p" $opts deliverable/verify.py > "parity$i.log"
    cmp parity0.log "parity$i.log"
    "$p" $opts deliverable/graph.py ../../play3_unified_arch/deliverable/src/unified_graph_engine/memory.py | cmp - deliverable/graph.jsonl
    "$p" $opts deliverable/span.py | cmp - deliverable/span.jsonl
    echo "parity $opts"
    i=$((i+1))
done
python3 -I -B ../../../../scripts/verify_apros_gate.py --dupes --strict --dir deliverable
"$p" -I -B - <<'PY'
import re,ast,pathlib
root=pathlib.Path('deliverable')
for p in root.rglob('*'):
    if p.is_symlink() or not p.is_file() or p.suffix not in ('.md','.py','.cu','.csv','.jsonl','.sha256','.sh','.aurel',''):
        raise RuntimeError(p)
    s=p.read_text()
    if re.search(r'(?i)(/home/|/tmp/|/root/|/mnt/|sprint_dec|GPU_STRIKE|shahid|LPI-\d|SOP-\d|ASTRA|K-06|[\w.-]+@[\w-]+\.|\.venvs|—|__pycache__|hf_[a-zA-Z0-9]{24}|gh[pousr]_[a-zA-Z0-9]{24}|BEGIN .*PRIVATE KEY|\x00)',s):
        raise RuntimeError(p)
    if p.suffix=='.py':
        compile(s,p.name,'exec')
        if any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(s))):
            raise RuntimeError(p)
print('zero path, ID, token or cache matches, zero bare asserts, text only')
PY
sha256sum deliverable/SHA256SUMS parity*.log
