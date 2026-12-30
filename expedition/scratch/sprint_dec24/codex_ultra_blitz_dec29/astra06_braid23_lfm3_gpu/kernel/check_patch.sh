#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source_root="$here/../../../gpu_strike20_gauss_seidel_deconv/deliverable"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
dir=studies/lfm3-1.7b-lut4-deconv-v2
mkdir -p "$dir"
cp "$source_root/runtime.py" "$dir/runtime.py"
cp "$HOME/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/lut4.py" .
cmp lut4.py "$dir/runtime.py"
for name in runtime.py lut4.py; do
    git apply --check "$here/$name.patch"
    git apply "$here/$name.patch"
done
cmp "$dir/runtime.py" lut4.py
cmp "$dir/runtime.py" "$here/runtime.py"
cp "$here/test_relabel.py" "$dir/"
env CUDA_VISIBLE_DEVICES='' OMP_NUM_THREADS=2 HF_HUB_OFFLINE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$dir/test_relabel.py"
sha256sum "$dir/runtime.py" lut4.py
