set -euo pipefail
for d in "$K" "$S" "$Z"; do
  cd "$d"
  python3 -I -B "$GATE" --dupes --strict README.md
  python3 -I -B - <<'PY'
from pathlib import Path
import ast
for file in Path('.').glob('*.py'):
 tree=ast.parse(file.read_text())
 if any(isinstance(x,ast.Assert) for x in ast.walk(tree)):
  raise RuntimeError(file)
 print(file,'0 bare asserts')
PY
  bash -n check.sh
  sha256sum README.md check.sh *.py $(test ! -f GPU_BENCH_RESULTS_V6.json || echo GPU_BENCH_RESULTS_V6.json) | sort -k2 >SHA256SUMS
  git diff --check
done
