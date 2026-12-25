#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=""
out="$1"
mkdir -p "$out"
for module in ContractingMemory.{TaskQuotient,GridMemory,FeedbackWindow,DelayParity,IdleCycles,GroupCodes,RoundingFloor,PairHorizon,OddGrid} VerifyAxioms ContractingMemory; do
    flags=(-v)
    if [[ "$module" == ContractingMemory ]]; then
        flags+=(--fresh)
    fi
    lake env leanchecker "${flags[@]}" "$module" > "$out/$module.log" 2>&1 || {
        cat "$out/$module.log"
        exit 1
    }
    [[ "$(wc -l < "$out/$module.log")" == 1 ]]
    rg -x "replaying $module( with --fresh)?" "$out/$module.log"
done
