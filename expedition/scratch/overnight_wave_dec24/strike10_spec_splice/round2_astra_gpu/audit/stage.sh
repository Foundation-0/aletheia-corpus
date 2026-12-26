set -eu
src=$PWD
repo=/tmp/wt_strike10_spec_splice
target=tools/schur-spec-credit
mkdir -p "$repo/$target"
cp pack/* "$repo/$target/"
cd "$repo"
git add "$target"
git diff --cached --check
git diff --cached --stat
git diff --cached --name-only |sort > "$src/audit/actual.paths"
if grep -Fx -f "$src/audit/actual.paths" "$src"/audit/paths5*; then exit 1; fi
if git diff --cached --name-only | grep -v "^$target/"; then exit 1; fi
python3 -I -B scripts/check_lanes.py
python3 -I -B scripts/check_test_coverage.py
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --check-code --dir "$target"
cd "$target"
if grep -nEi '—|&mdash;|textemdash|/home/|LPI-|SOP-|KG-|strike[ _-]*[0-9]+|round[ _-]*[0-9]+|Neon|Astra|Opus|Claude' *; then exit 1; fi
if find . -type f | grep -E '\.(safetensors|pt|pth|bin|ckpt|pkl|onnx|npz|gguf)$'; then exit 1; fi
echo WEIGHTS=0
"$src/audit/gitleaks" dir --no-banner --redact .
sha256sum -c SHA256SUMS
