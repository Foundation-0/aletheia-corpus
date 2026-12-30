#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test ! -e PREREGISTRATION.json || { echo "Run only in a fresh sibling with source files and brief" >&2; exit 2; }
export HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES=""
mkdir -p raw build
python3 -I -B register47.py
./compile.sh
./guard.sh fit_smol
./guard.sh fit_qwen
python3 -I -B lock47.py
python3 -I -B open47.py
./guard.sh test_smol
./guard.sh test_qwen
python3 -I -B legacy47.py
./guard.sh shared_replay
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B lengths47.py
./guard.sh full_grid
./guard.sh hybrid_grid
./guard.sh parity_cuts
./guard.sh serve_grid
./guard.sh read_lm
./guard.sh live_check
python3 -I -B derive47.py
python3 -I -B figure47.py
python3 -I -B mutate_astra47_gpu.py --record
python3 -I -B -c "import sys;sys.path.insert(0,'.');import validation47;validation47.seal()"
python3 -I -B run_r4.py
sha256sum -c --quiet SHA256SUMS
