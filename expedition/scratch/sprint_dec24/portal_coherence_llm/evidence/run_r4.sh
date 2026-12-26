#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export CUDA_VISIBLE_DEVICES='' HIP_VISIBLE_DEVICES='' ROCR_VISIBLE_DEVICES=''
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python_bin="${PORTAL_CPU_PYTHON:-$HOME/.venvs/aletheia-gpu/bin/python}"
overlay="$(mktemp -d)"
trap 'rm -rf -- "$overlay"' EXIT
patch_dir="$PWD/evidence/patches"
for entry in qk:01-qk-norm.patch causality:02-prefix-causality.patch batch:03-fold-batch-state.patch; do
    candidate="${entry%%:*}"
    patch_file="${entry#*:}"
    mkdir -p "$overlay/$candidate"
    cp -a repo/coherence_llm "$overlay/$candidate/"
    git -C "$overlay/$candidate" apply --check "$patch_dir/$patch_file"
    git -C "$overlay/$candidate" apply "$patch_dir/$patch_file"
done
mkdir "$overlay/combined"
cp -a repo/coherence_llm "$overlay/combined/"
git -C "$overlay/combined" apply --check "$patch_dir/"*.patch
git -C "$overlay/combined" apply "$patch_dir/"*.patch
for mode in I-B I-O-B I-B-Werror; do
    case "$mode" in
        I-B) opts=(-I -B) ;;
        I-O-B) opts=(-I -O -B) ;;
        I-B-Werror) opts=(-I -B -W error) ;;
    esac
    for test in qk causality batch; do
        baseline=0
        "$python_bin" "${opts[@]}" evidence/verify_candidates.py repo "$test" > "evidence/$mode-$test-before.log" 2>&1 || baseline=$?
        if [[ "$baseline" != 1 ]] || ! rg -q '^AssertionError: (public attach parity|changing the future|inconsistent batch)' "evidence/$mode-$test-before.log"; then
            cat "evidence/$mode-$test-before.log"
            exit 1
        fi
        "$python_bin" "${opts[@]}" evidence/verify_candidates.py "$overlay/$test" "$test" > "evidence/$mode-$test-after.log" 2>&1
        printf '%s %s expected-baseline-failure=%s patched=PASS\n' "$mode" "$test" "$baseline"
    done
done
export PYTEST_DISABLE_PLUGIN_AUTOLOAD=1
"$python_bin" -I -B -c 'import sys; sys.path.insert(0,sys.argv[1]); import pytest; raise SystemExit(pytest.main(["-q","-p","no:cacheprovider","repo/tests"]))' "$overlay/combined" > evidence/patched-core.log 2>&1
