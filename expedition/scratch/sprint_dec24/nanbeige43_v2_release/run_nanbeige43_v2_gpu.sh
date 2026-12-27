#!/usr/bin/env bash
set -euo pipefail
umask 022
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
root="$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2"
py="$HOME/.venvs/aletheia-gpu/bin/python"
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
export TRITON_DEFAULT_FP_FUSION=1 CUBLAS_WORKSPACE_CONFIG=:4096:8
export OMP_NUM_THREADS=3 TOKENIZERS_PARALLELISM=false
unset TRITON_INTERPRET
[[ "$(realpath -m "$root")" == "$root" && -d "$root/deps" ]]
cd "$root"
exec 9>"$root/.run.lock"
flock -n 9
mkdir -p "$here/metrics"
test_cpu="$here/test_nanbeige43_v2_release_cpu.py"
run_cpu_checks() {
    "$py" -I -B "$test_cpu" "$@" > r4_I_B.json
    "$py" -I -O -B "$test_cpu" "$@" > r4_I_O_B.json
    "$py" -I -B -W error "$test_cpu" "$@" > r4_I_B_Werror.json
    cmp r4_I_B.json r4_I_O_B.json
    cmp r4_I_B.json r4_I_B_Werror.json
    sha256sum r4_I*.json
    cp r4_I_B.json "$here/metrics/r4_cpu.json"
}

guarded_run() {
    local tag="$1" rc=0 mib
    shift
    time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0 \
      python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" \
      --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- \
      "$HOME/.venvs/aletheia-gpu/bin/python" -I -B "$@" || rc=$?
    mib="$(timeout 15 nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits | tr -d '[:space:]')"
    echo "$tag POST_EXIT_VRAM_MIB=$mib"
    [[ "$mib" =~ ^[0-9]+$ && "$mib" -lt 50 ]] || return 1
    (( rc == 0 )) || return "$rc"
    echo "$mib" > "$root/$tag.post_exit"
}

replay_reference() {
    guarded_run bf16_replay "$here/verify_nanbeige43_reference.py"
    python3 -I -B - "$here/metrics" <<'PYTHON'
import json
from pathlib import Path
import sys
path = Path("bf16_replay.json")
record = json.loads(path.read_text())
record["post_exit_vram_mib"] = int(Path("bf16_replay.post_exit").read_text())
path.write_text(json.dumps(record, indent=2, sort_keys=True, allow_nan=False) + "\n")
(Path(sys.argv[1]) / path.name).write_bytes(path.read_bytes())
PYTHON
}

case "${1:-all}" in
    replay) replay_reference; exit 0 ;;
    all|build)
        run_cpu_checks
        for tier in tier1_ane_sm86 tier2_cuda_metal_ih4; do
            guarded_run "build_$tier" "$here/quantize_nanbeige43_v2.py" "$tier"
            find "$root/$tier" -type f -exec chmod 644 {} +
        done
        [[ "${1:-all}" != build ]] || exit 0 ;;
    eval) ;;
    cpu) run_cpu_checks; exit 0 ;;
    *) exit 2 ;;
esac
run_cpu_checks --verify-packed
scratch="$(mktemp -d "$root/eval.XXXXXXXX")"
trap 'rm -f -- "$scratch/bf16_logits.npy"' EXIT
for arm in bf16_streaming tier1_ane_sm86 tier2_cuda_metal_ih4; do
    guarded_run "eval_$arm" "$here/eval_nanbeige43_v2.py" "$arm" "$scratch"
done
"$py" -I -B "$here/eval_nanbeige43_v2.py" seal "$scratch"
replay_reference
for tier in tier1_ane_sm86 tier2_cuda_metal_ih4; do
    find "$root/$tier" -type f -exec chmod 644 {} +
    (cd "$root/$tier" && find . -type f ! -name SHA256SUMS -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS && sha256sum --quiet -c SHA256SUMS)
done
(cd "$here"
 files=(./*.py ./*.sh requirements-nanbeige.txt metrics/*.json)
 if [[ -f FINDINGS.md ]]; then files+=(FINDINGS.md); fi
 sha256sum "${files[@]}" > SHA256SUMS
 sha256sum --quiet -c SHA256SUMS)
