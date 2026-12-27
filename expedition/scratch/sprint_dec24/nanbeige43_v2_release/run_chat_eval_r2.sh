#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
cd "$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2"
exec 9<.run.lock
flock -n 9
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=0
export TRITON_DEFAULT_FP_FUSION=1 CUBLAS_WORKSPACE_CONFIG=:4096:8
export OMP_NUM_THREADS=3 TOKENIZERS_PARALLELISM=false PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
unset TRITON_INTERPRET
work=$(mktemp -d "$PWD/chat-r2.XXXXXXXX")
echo "$work"
inventory_weights() {
 find "$HOME/Projects/expedition" -type f -regextype posix-extended -iregex '.*\.(safetensors|pt|pth|bin|gguf|slqi|slqw|slhs|slgb|ckpt)' -printf '%p\t%s\t%T@\n' | LC_ALL=C sort
}
guarded() {
 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- "$@"
}
inventory_weights > "$work/before"
sha256sum tier2_cuda_metal_ih4/model.safetensors > "$work/pre_sha"
rc=0
start=$SECONDS
guarded "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B -u "$here/chat_eval_r2.py" "$work" || rc=$?
echo "$((SECONDS-start))" > "$work/wall_seconds"
guarded nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits > "$work/post_exit"
mib=$(tr -d '[:space:]' < "$work/post_exit")
echo "POST_EXIT_VRAM_MIB=$mib"
inventory_weights > "$work/after"
sha256sum tier2_cuda_metal_ih4/model.safetensors > "$work/post_sha"
cmp "$work/before" "$work/after"
cmp "$work/pre_sha" "$work/post_sha"
cat "$work/post_sha"
[[ "$mib" =~ ^[0-9]+$ && "$mib" -lt 50 ]] || exit 1
(( rc == 0 )) || exit "$rc"
echo SUCCESS > "$work/status"
