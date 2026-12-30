#!/usr/bin/env bash
# Start in an empty result tree populated only with the sources, scripts, and brief.
set -euo pipefail
cd "$(dirname "$0")"
py="$HOME/.venvs/aletheia-gpu/bin/python3"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
mkdir -p raw build .cache/tmp
"$py" -I -B register.py
chmod 444 PREREGISTRATION.{json,sha256}
./compile.sh >build/compiler.txt 2>&1
./guard.sh validate_all
"$py" -I -B lock.py
"$py" -I -B open_test.py
./guard.sh ladder_all
./production.sh
sha256sum -c SUPPLEMENT.sha256
./guard.sh replicate_all
./publish.sh
