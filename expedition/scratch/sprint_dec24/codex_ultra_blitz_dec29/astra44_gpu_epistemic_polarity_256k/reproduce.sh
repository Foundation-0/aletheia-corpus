#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p raw
test ! -e PREREGISTRATION.json
(cd ../astra42_gpu_span_confidence_256k && sha256sum -c --quiet SHA256SUMS)
(cd ../astra38_gpu_precast_pareto_64k && grep ' inputs/' SHA256SUMS | sha256sum -c --quiet -)
python3 -B register.py
python3 -B splits.py
./guard.sh validate_all
python3 -B lock.py
python3 -B open_test.py
./compile.sh 2>&1 | tee raw/compile.log
./guard.sh polarity_all
./guard.sh ladder_all
./remaining.sh
./extra.sh
CUDA_VISIBLE_DEVICES="" python3 -I -B rebuild.py
