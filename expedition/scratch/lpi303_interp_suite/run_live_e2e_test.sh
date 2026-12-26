#!/usr/bin/env bash
set -euo pipefail
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite
PORT=8779
TMP_CAP=$(mktemp -d /tmp/lpi303_e2e_cap.XXXXXX)
TMP_GRP=$(mktemp -d /tmp/lpi303_e2e_grp.XXXXXX)
SERVER_PID=""
cleanup() {
  if [[ -n "${SERVER_PID}" ]]; then
    kill "${SERVER_PID}" 2>/dev/null || true
    wait "${SERVER_PID}" 2>/dev/null || true
  fi
  rm -rf "${TMP_CAP}" "${TMP_GRP}"
}
trap cleanup EXIT

HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES="" [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B live_interp_server.py \
  --host 127.0.0.1 --port "${PORT}" --device cpu --preload smollm2-360m \
  --captures-dir "${TMP_CAP}" --groups-dir "${TMP_GRP}" \
  >/tmp/lpi303_e2e_server.log 2>&1 &
SERVER_PID=$!

[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B - "${PORT}" << 'PY'
import sys, time, urllib.request, json
port = int(sys.argv[1])
deadline = time.monotonic() + 30.0
while time.monotonic() < deadline:
    try:
        with urllib.request.urlopen(f"http://127.0.0.1:{port}/api/health", timeout=2) as r:
            d = json.loads(r.read().decode())
            if d.get("ok") and d.get("loaded_model"):
                print("LIVE_READY:", d.get("loaded_model"), "device=", d.get("device"))
                sys.exit(0)
    except Exception:
        pass
    time.sleep(0.25)
print("LIVE_TIMEOUT")
sys.exit(1)
PY

node smoke_suite_headless.mjs --live-url "http://127.0.0.1:${PORT}"
