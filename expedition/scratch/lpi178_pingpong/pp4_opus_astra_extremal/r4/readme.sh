set -eu
build=$(mktemp -d)
cp EvenRowBipartiteRamsey.lean manifest.json "$build/"
(
  cd "$build"
  export LEAN_PATH="$PWD"
  lean -j3 -DwarningAsError=true -o EvenRowBipartiteRamsey.olean EvenRowBipartiteRamsey.lean
  python3 -I -B - <<'PY' > Audit.lean
import json
from pathlib import Path
print("import EvenRowBipartiteRamsey")
for name in json.loads(Path("manifest.json").read_text())["theorems"]:
    print("#print axioms", name)
PY
  lean -DwarningAsError=true Audit.lean
  leanchecker -v EvenRowBipartiteRamsey
  leanchecker --fresh -v EvenRowBipartiteRamsey
)
python3 -I -B verify_even_row_bipartite_ramsey.py > "$build/normal"
python3 -I -O -B verify_even_row_bipartite_ramsey.py > "$build/optimized"
python3 -I -B -W error verify_even_row_bipartite_ramsey.py > "$build/strict"
cmp "$build/normal" "$build/optimized"
cmp "$build/normal" "$build/strict"
sha256sum "$build/normal"
