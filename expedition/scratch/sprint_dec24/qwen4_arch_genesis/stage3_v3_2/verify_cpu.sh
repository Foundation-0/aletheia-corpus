#!/usr/bin/env bash
# Replay sealed CPU tests. No training data, live report or GPU is needed.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" TRITON_DEFAULT_FP_FUSION=1 FLA_TILELANG=0
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1
unset PYTHONPATH TRITON_INTERPRET
cd "$(dirname "${BASH_SOURCE[0]}")"
python_bin="$HOME/.venvs/aletheia-gpu/bin/python3"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
sha256sum -c SHA256SUMS
bash -n run_stage3_v3_2_gpu.sh

run_check() {
    local name=$1
    shift
    local output="$work/$mode/$name"
    "$python_bin" "${flags[@]}" "$@" >"$output" || { cat "$output" >&2; return 1; }
    if [[ $mode == base ]]; then
        if [[ $name != fixture.json ]]; then cat "$output"; fi
    else
        cmp "$work/base/$name" "$output"
    fi
    (cd "$work/$mode" && sha256sum "$name")
}

for mode in base optimized strict; do
    case "$mode" in
        base) flags=(-I -B) ;;
        optimized) flags=(-I -O -B) ;;
        strict) flags=(-I -B -W error) ;;
    esac
    echo "R4 ${flags[*]}"
    mkdir "$work/$mode"
    export TRITON_CACHE_DIR="$work/$mode/triton"
    run_check test_kg_validator.py test_kg_validator.py
    run_check fixture.json test_kg_validator.py --fixture
    run_check kg_validator_v3_2.py kg_validator_v3_2.py "$work/$mode/fixture.json"
    run_check test_kernel_cpu.py test_kernel_cpu.py
    run_check compile_hd test_kernel_cpu.py --compile
    run_check test_v32_proofs.py test_v32_proofs.py
    run_check pre_audit_cpu_gate.py pre_audit_cpu_gate.py --stable-output
    run_check test_stage3_v3_2_cpu.py test_stage3_v3_2_cpu.py
done
sha256sum -c --quiet SHA256SUMS
echo "R4 PASS. All stdout streams and the two-seed synthetic fixture are byte-identical."
