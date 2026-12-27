#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
cd "$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2"
exec 9>.run.lock
flock -n 9
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=0
export TRITON_DEFAULT_FP_FUSION=1 CUBLAS_WORKSPACE_CONFIG=:4096:8
export OMP_NUM_THREADS=3 TOKENIZERS_PARALLELISM=false PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
unset TRITON_INTERPRET
work=$(mktemp -d "$PWD/chat.XXXXXXXX")
echo "$work"
inventory_weights() {
 find "$HOME/Projects/expedition" -type f -regextype posix-extended -iregex '.*\.(safetensors|pt|pth|bin|gguf|slqi|slqw|slhs|slgb|ckpt)' -printf '%p\t%s\t%T@\n' | LC_ALL=C sort
}
inventory_weights > "$work/before"
rc=0
python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- "$HOME/.venvs/aletheia-gpu/bin/python" -I -B -u "$here/chat_eval.py" "$work" || rc=$?
mib=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits | tr -d '[:space:]')
echo "POST_EXIT_VRAM_MIB=$mib"
echo "$mib" > "$work/post_exit"
[[ "$mib" =~ ^[0-9]+$ && "$mib" -lt 50 ]] || exit 1
(( rc == 0 )) || exit "$rc"
inventory_weights > "$work/after"
cmp "$work/before" "$work/after"
sha256sum tier2_cuda_metal_ih4/model.safetensors > "$work/post_sha"
