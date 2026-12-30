#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
sha256sum -c LOCK.sha256
sha256sum -c TEST_OPEN.sha256
for worker in bench_instruct test_instruct base_transfer; do
    if [[ -f raw/$worker.post_mib ]]; then
        awk '{exit !($2==0 && $3<50)}' "raw/$worker.post_mib"
        continue
    fi
    if [[ $worker == base_transfer && -n ${ASTRA58_DEADLINE:-} && $(date +%s) -gt $((ASTRA58_DEADLINE-65)) ]]; then
        echo "Time reserved for CPU verification. Optional Base omitted."
        break
    fi
    ./guard.sh "$worker"
done
