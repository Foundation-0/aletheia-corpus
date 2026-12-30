#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test ! -e PREREGISTRATION.json || { echo "Use a fresh sibling directory. See REPRODUCE.md." >&2; exit 2; }
mkdir -p build raw
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B - <<'PY' | tee raw/optional.txt
import transformers
try: print(transformers.__version__, type(transformers.AutoConfig.from_pretrained("LiquidAI/LFM3-1.7B",trust_remote_code=False,local_files_only=True)).__name__)
except Exception as exc: print(transformers.__version__, type(exc).__name__, str(exc).splitlines()[0])
PY
./compile.sh
python3 -I -B register48.py
for model in smol qwen base instruct; do
    ./guard.sh "fit_$model"
done
./evaluate.sh
./guard.sh supplement_winner
./guard.sh padding_winner
export CUDA_VISIBLE_DEVICES=""
python3 -I -B publish48.py --record
python3 -I -B run_r4.py
python3 -I -B verify_study48.py
