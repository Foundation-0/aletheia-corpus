#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c PREREGISTRATION.sha256 LOCK.sha256 TEST_OPEN.sha256
run_guarded_phase() {
    local phase=$1
    if test -f "raw/$phase.run.json"; then
        test -f "raw/$phase.post_mib"
        grep -q '"cleanup_ok":true' "raw/$phase.run.json"
        awk '{exit !($2==0 && $3<50)}' "raw/$phase.post_mib"
        return
    fi
    ./guard.sh "$phase"
}
for model in instruct base; do
    for seed in 24017 24043 24089; do run_guarded_phase "test_${model}0x${seed}"; done
done
for phase in live_cuts live_0 live_1 live_2 serve_ladder serve_first serve_second serve_dense; do
    run_guarded_phase "$phase"
done
