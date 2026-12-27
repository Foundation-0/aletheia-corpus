#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash guard.sh tune.py spark > tune.log 2>&1
if ! test -f /tmp/lut4_inversion_bench/sparkchat.ref; then CHAT_RECHECK=1 bash guard.sh run.py spark bf ih >spark-chat.log 2>&1; fi
if grep -q 270abf8fbc3e3e781678 gemma-bf.json && ! grep -q wt_no_bos gemma-bf.json; then BOS_RECHECK=1 bash guard.sh run.py gemma bf ih >gemma-bos.log 2>&1; fi
for tag in spark gemma; do
    bash guard.sh factorial.py "$tag" DL3 HI HL DL HL3 DLX HLX HURL DURL > "$tag-factorial.log" 2>&1
done
for tag in spark gemma qwen; do
    bash guard.sh run.py "$tag" DL3 > "$tag-fused.log" 2>&1
done
for tag in spark gemma; do
    bash guard.sh factorial.py "$tag" DI > "$tag-sign.log" 2>&1
done
for tag in spark qwen; do
    bash guard.sh extra.py "$tag" ih DL3 > "$tag-extra.log" 2>&1
done
