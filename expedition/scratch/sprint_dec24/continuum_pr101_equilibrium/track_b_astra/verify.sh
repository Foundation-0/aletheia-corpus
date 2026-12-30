#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 WEIGHTS=0
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 BLIS_NUM_THREADS=1
export TMPDIR="$PWD"
ulimit -v 1700000
{
python3 -I -B -c 'import sys,numpy;print(sys.version.split()[0],numpy.__version__)'
printf 'CUDA_VISIBLE_DEVICES="%s" HF_HUB_OFFLINE=%s PYTHONDONTWRITEBYTECODE=%s WEIGHTS=%s virtual_KiB=%s\n' "$CUDA_VISIBLE_DEVICES" "$HF_HUB_OFFLINE" "$PYTHONDONTWRITEBYTECODE" "$WEIGHTS" "$(ulimit -v)"
for py in *.py; do
  case "$py" in
    indep*) stem=s0;;
    exp_m1*) stem=m1;;
    exp_m2*) stem=m2;;
    paired.py) stem=paired;;
    *) exit 1;;
  esac
  sha256sum "$py"
  for mode in plain opt warn; do
    case "$mode" in
      plain) args=(-I -B);;
      opt) args=(-I -O -B);;
      warn) args=(-I -B -W error);;
    esac
    printf 'python3 %s %s  ' "${args[*]}" "$py"
    python3 "${args[@]}" "$py" > "$stem.$mode.json"
    sha256sum "$stem.$mode.json"
  done
  cmp "$stem.plain.json" "$stem.opt.json"
  cmp "$stem.plain.json" "$stem.warn.json"
  mv "$stem.plain.json" "$stem.json"
  rm "$stem.opt.json" "$stem.warn.json"
  printf 'PASS 3/3 %s\n' "$py"
done
python3 -I -B -W error -c 'import ast,json,pathlib
root=pathlib.Path(".")
scripts=list(root.glob("*.py"))
n=sum(isinstance(v,ast.Assert) for f in scripts for v in ast.walk(ast.parse(f.read_text())))
for f in root.glob("*.json"):
    json.loads(f.read_text())
bad=[str(p) for p in root.rglob("*") if p.name=="__pycache__" or p.suffix in {".pyc",".pyo",".pt",".pth",".safetensors",".bin",".gguf",".ckpt",".onnx",".npz",".npy"}]
print("scripts",len(scripts),"bare_asserts",n,"cache_or_weight_paths_in_track",bad)
if n or bad: raise SystemExit(1)'
} > R4.log
cat R4.log
