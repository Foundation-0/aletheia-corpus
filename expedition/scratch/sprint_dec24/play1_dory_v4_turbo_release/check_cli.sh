#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
H="$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4"
P="$HOME/.venvs/aletheia-gpu/bin/python3"
for mode in turbo suffix-pld; do
    key=reasoning
    if [[ $mode == suffix-pld ]]; then key=code; fi
    prompt=$("$P" -I -B -c 'import runpy,sys;print(runpy.run_path(sys.argv[1])["PROMPTS"][sys.argv[2]])' "$H/verify_gpu.py" "$key")
    bash guard.sh "$P" -I -B "$H/generate_v4_turbo.py" --mode "$mode" --prompt "$prompt" --max-new-tokens 128 --verify-parity > "evidence/$mode-cli.log" 2>&1
    grep -E '^(turbo|suffix|Parity|post-exit)' "evidence/$mode-cli.log"
done
bash guard.sh "$P" -I -B "$PWD/github_engine_pkg/generate_v4_turbo.py" --model-dir "$H" --mode suffix-pld --prompt "What is a ring buffer?" --max-new-tokens 1 --verify-parity > evidence/github-cli.log 2>&1
cat evidence/github-cli.log
bash guard.sh bash -c 'set -e; t=$(mktemp -d); trap "rm -f $t/lib.so; rmdir $t" EXIT; for arch in 80 89 90; do CUDA_ARCH=$arch bash "$1" "$t/lib.so"; test -s "$t/lib.so"; echo "sm_$arch compile PASS"; done' _ "$H/v4_turbo/build.sh" > evidence/cross-build.log 2>&1
cat evidence/cross-build.log
