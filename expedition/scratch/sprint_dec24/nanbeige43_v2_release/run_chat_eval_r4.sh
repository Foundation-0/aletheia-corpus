#!/bin/bash
# R4 read-only evaluation. Keep temporary logs outside the release.
set -euo pipefail
cd "$(dirname "$0")"
root="$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2"
exec 9<"$root/.run.lock"
flock -n 9
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export CUDA_VISIBLE_DEVICES=0 CUBLAS_WORKSPACE_CONFIG=:4096:8 TRITON_DEFAULT_FP_FUSION=1
export OMP_NUM_THREADS=3 TOKENIZERS_PARALLELISM=false
unset TRITON_INTERPRET
py="$HOME/.venvs/aletheia-gpu/bin/python3"
work=$(mktemp -d /tmp/nanbeige-r4.XXXXXXXX)
echo "$work"
guarded() {
    python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
        --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- "$@"
}
inventory_weights() {
    find "$HOME/Projects/expedition" -type f -regextype posix-extended \
        -iregex '.*\.(safetensors|pt|pth|bin|gguf|slqi|slqw|slhs|slgb|ckpt)' \
        -printf '%p\t%s\t%T@\n' | LC_ALL=C sort
}
post_exit() {
    guarded nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits > "$1"
    local mib
    mib=$(tr -d '[:space:]' < "$1")
    echo "POST_EXIT_VRAM_MIB=$mib"
    [[ "$mib" =~ ^[0-9]+$ && "$mib" -lt 50 ]]
}
inventory_weights > "$work/before"
ckpt="$root/tier2_cuda_metal_ih4/model.safetensors"
sha256sum "$ckpt" > "$work/pre_sha"
grep -q '^a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f ' "$work/pre_sha"
start=$SECONDS
for mode in base opt warn; do
    flags=(-I -B)
    if [[ $mode == opt ]]; then flags=(-I -O -B); elif [[ $mode == warn ]]; then flags+=(-W error); fi
    CUDA_VISIBLE_DEVICES="" "$py" "${flags[@]}" test_nanbeige43_v2_release_cpu.py --verify-packed > "$work/cpu-$mode.json"
    cmp metrics/r4_cpu.json "$work/cpu-$mode.json"
    guarded "$py" "${flags[@]}" verify_nanbeige43_reference.py --stdout > "$work/ref-$mode.log"
    post_exit "$work/ref-$mode.mib"
done
rc=0
guarded "$py" -I -B -u test_gemv_r3.py "$work/parity.json" || rc=$?
# Continue benchmarking on a numerical failure, never on a guard or execution error.
[[ -s "$work/parity.json" ]]
echo "$rc" > "$work/parity_status"
post_exit "$work/parity.mib"
guarded "$py" -I -B -u chat_eval_r4.py "$work"
post_exit "$work/post_exit"
inventory_weights > "$work/after"
sha256sum "$ckpt" > "$work/post_sha"
cmp "$work/before" "$work/after"
cmp "$work/pre_sha" "$work/post_sha"
echo "WEIGHTS=0"
cat "$work/post_sha"
echo "$((SECONDS-start))" > "$work/wall_seconds"
echo SUCCESS > "$work/status"
exit "$rc"
