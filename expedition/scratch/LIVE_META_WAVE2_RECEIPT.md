# Live Meta Wave-2 Phase-1 Execution Receipt (`STOPPED_ON_CANARY_API_BLOCK`)

- **Date (UTC):** `2026-12-05T14:04:22Z`
- **Worker / Assignment:** `run-metaw2-live` (`#6671`, post-R3 `CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 7)`, `verification/reports/AUDIT_META_WAVE2_R3_DEC05.md`)
- **Outcome:** **`BLOCKED_AT_CANARY` (`POST /v1/batches` -> `HTTP 404: batch API not enabled`)**
- **Live Inference Spend:** **`$0.000000` (`0` batches created, `0` completions harvested, `0` Lean theorems verified)**
- **Remaining Meta Credit:** `~$93.37` unaffected (expiring `2026-12-09 15:00 PST` / `2026-12-09T23:00:00Z`)
- **Secrets Logged:** `0` (`$HOME/Documents/aletheia/setup/chabi/meta.txt`, mode `0600`, `52 B`; note brief path `$HOME/Projects/expedition/chabi/meta.txt` does not exist on disk while `run_meta_wave2.py` `DEFAULT_KEY_PATH` resolves to `$HOME/Documents/aletheia/setup/chabi/meta.txt`)

## 1. Pre-Flight Integrity & Toolchain Verification (`$0.00`)
- **`run_meta_wave2.py`:** `715059e9b8523b1a197cdd0a8a090a37710260199b81c28e1d76430bece2e42f` (unchanged, `0` edits)
- **`test_meta_wave2.py`:** `59e7d0e4ac89da9ef008fa02b85d59e20dd090cdc5db7e75c0eb9ff7813a010f` (unchanged, `0` edits)
- **`staged/SHA256SUMS`:** `b922e506836a72266719a52d45911b7cef06be3dc2067d392dce3fd417503055` (`14/14` verified via `sha256sum -c` both pre-canary and post-canary)
- **`staged/dryrun_manifest.json`:** `fa01b22b5712a799844d4312a34602a09921a3c6a1e8d74ffd75375b4c992a81` (`--dry-run` `0` HTTP calls, `13` shards, `5,604` requests, `$26.969704` = `3371213/125000` <= `$28.00` cap, Track A `$13.578842 <= $14.00`, Track B `$13.390862 <= $14.00`)
- **Lean `4.36.0` Toolchain:** `_find_lean436_toolchain()` verified pinned `lean` (`4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), `lake` (`5.0.0-src+611c117`), and sibling sysroot `leanchecker` binary (`$HOME/.local/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker`).

## 2. Live Read-Only Probe (`--probe-readonly`, `$0.00`)
- **`GET /v1/status`:** `200 OK` (`is_alive: true`, `service_status: "operational"`)
- **`GET /v1/models`:** `200 OK` (`10` models, `required_models_present: true` covering `muse-ember-1.0`, `muse-spark-1.3`, `muse-wonder-1.0`; `x-request-id: 92511399-a232-4b7a-a2ea-1764d4c9b112`)
- **`GET /v1/batches`:** `200 OK` (`data: []`, `has_more: false`, `active_batches_count: 0`; `x-request-id: 30670594-35f8-4975-bfdd-b9c6e9292e03`)
- **`GET /v1/files`:** `200 OK` (`1` pre-existing `user_data` file `file-1185603343997574`, `6,289 B`; `x-request-id: 29a14618-3e7e-41eb-8231-65a1e7da2cb2`)

## 3. 1-Shard Canary Execution (`track_b_ember_stem_p1`, `$0.00` Inference Spend)
Note: `run_meta_wave2.py` CLI exposes `--track {all,track_a,track_b}` without a single-shard CLI flag, so canary isolation invoked `execute_live_batches(..., specs=(canary_spec,), poll_batches=False)` directly on the smallest shard (`track_b_ember_stem_p1`, `muse-ember-1.0`, `450` requests, `878,415 B`, `$0.501441` worst-case cap = `1002881/2000000`).

1. **`POST /v1/files` (`purpose=batch`):** **SUCCEEDED** -> `file-1070742666047973` (`878,415 B`, `filename: track_b_ember_stem_p1.jsonl`, `status: uploaded`).
2. **Pre-POST Crash-Safe Checkpoint (`staged/state.json`, `0600`):** Persisted `status: "pending_submit"`, `idempotency_key: "2563ea0a2beb4dc5e6e0fcd8bd0bf1d3291533961a75596e56ba57f24c81aceb"`, `input_file_id: "file-1070742666047973"`, `input_sha256: "d3c20a43639ed3c5f51fc80656d27d310d6f17a48fb4dd6513f8d66779592f57"`.
3. **`POST /v1/batches`:** **FAILED FAIL-CLOSED (`0` retries, `ERR_META_HTTP`):**
   ```text
   ERR_META_HTTP: HTTP 404 on POST /batches: {"error":{"code":null,"message":"batch API not enabled","param":null,"type":"invalid_request_error"}}
   ```
4. **Post-Error Verification (`$0.00`):**
   - Stopped immediately per brief (`0` blind retries, `0` remaining shards uploaded or submitted, `0` edits to `run_meta_wave2.py` or staged inputs/manifests).
   - `GET /v1/batches` confirmed `count: 0`, `has_more: false` (`x-request-id: 947b6264-4514-4c60-be4e-2994f850b696`).
   - `GET /v1/files` confirmed `file-1070742666047973` uploaded (`purpose: "batch"`, `status: "uploaded"`); `staged/state.json` left intact as crash-safe forensic evidence (`pending_submit`).
   - `staged/SHA256SUMS` re-verified `14/14 OK`.

## 4. Recommended Coordinator Remediation Paths
1. **Option A (Enable Batch API on Meta Org/Key):** Check Meta developer account settings (`dev.meta.ai`) to see whether `/v1/batches` can be enabled on this credential/organization; if enabled, clear `pending_submit` (or adopt/re-check `file-1070742666047973`) and re-run canary.
2. **Option B (Pivot Execution Transport to Direct `POST /v1/chat/completions` or `/v1/responses`):** `api.meta.ai/v1/responses` was previously verified live on this credential (`EXP-META-SAM31-FIREWALL`). Because `run_meta_wave2.py` already prices at conservative `1.0x` Standard rates (`$26.969704 <= $28.00`), a bounded-concurrency client-side runner over the exact same `staged/inputs/*.jsonl` `body` payloads with per-request `state.json` checkpointing + strict cumulative `Fraction` budget cap + existing Track A / Lean `4.36.0` `leanchecker --fresh` Verification Auditor avoids `/v1/batches` altogether.
