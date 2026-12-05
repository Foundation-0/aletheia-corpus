# Live Meta Wave-2 `--mode chat` Phase-1 Execution Receipt (`ABORTED_AT_CANARY_TRUNCATION`)

- **Date (UTC):** `2026-12-05T16:35Z`
- **Worker / Assignment:** `run-metaw2-chat-live` (`#6760`, `$HOME/Projects/expedition/scratch/BRIEF_run_metaw2_chat_live.md`)
- **Pre-Spend Gate Baseline:** R6 `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 8`, `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R6_DEC05.md` @ `bc702cee`)
- **Outcome:** **`ABORTED_AT_CANARY_GATE`** — Runner transport, crash-safe ledgering, exact-`Fraction` billing, `0600` permissions, and redaction all passed (`RC=0`, `5/5` HTTP `200`, `$0.005215`), **HOWEVER `4/5` (`80%`) canary responses truncated mid-generation (`finish_reason="length"` at `completion_tokens=2048`), yielding only `1/5` (`20%`) schema-valid JSON** (`ERR_EMPTY_CONTENT`: `1`, `ERR_JSON_PARSE`: `3`). Aborted per Canary-First Gate BEFORE launching the `$26.969704` (`5,604`-row) Phase-1 run.
- **Live Spend:** **`$0.005215`** (`52151/10000000` USD across `5` canary rows: `1,906` prompt tokens + `10,049` completion tokens on `muse-ember-1.0`; Track A `$0.000000`, Track B `$0.005215`, ambiguous `$0.000000`).
- **Remaining Meta Credit Estimate:** **`~$93.364785`** (`~$93.36` = `$93.37 - $0.005215`; `99.994%` of expiring credit preserved ahead of `2026-12-09 15:00 PST` / `2026-12-09T23:00:00Z`).
- **Lean `4.36.0` `leanchecker --fresh` Victory Auditor Counts:** Toolchain verified present pre-flight (`_find_lean436_toolchain()`), **`0` live Lean records executed / `0` verified theorems** (canary shard `track_b_ember_stem_p1` is `kind="stem_calibration"` with `had_lean_records=false`, and full Phase-1 was aborted at canary gate).
- **Hygiene & Secrets:** `0` edits to `run_meta_wave2.py` or `test_meta_wave2.py`; `0` secret reads/leaks (`$HOME/Documents/aletheia/setup/chabi/meta.txt`, mode `0600`, `52 B`); `SHA256SUMS` `14/14 OK`; `PYCACHE=0`; `0` stray processes.

---

## 1. Pre-Flight Integrity & `$0.00` Probe Verification

| Check | Target / Command | Verified Result & Digest |
| :--- | :--- | :--- |
| **Runner Script (`0` edits)** | `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` | `8,641` lines (`0644`), `sha256:ba3d22ae24979c249ad383e5ee4af1304a822d6b884b6cfee6a94c229228fe87` |
| **Test Suite (`0` edits)** | `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` | `5,937` lines (`0644`), `sha256:79a6c097ba4b2960d86fefa566a864da7e02933813fefa39b0696dbc07a8f577` |
| **Staged Inputs Checksums** | `(cd staged && sha256sum -c SHA256SUMS)` | **`14/14 OK`** (`SHA256SUMS` `sha256:b922e506836a72266719a52d45911b7cef06be3dc2067d392dce3fd417503055`; `dryrun_manifest.json` `sha256:fa01b22b5712a799844d4312a34602a09921a3c6a1e8d74ffd75375b4c992a81`) |
| **Credential File Permissions** | `$HOME/Documents/aletheia/setup/chabi/meta.txt` | `mode 0600`, `52 B` (never read into stdout/logs) |
| **Lean `4.36.0` Toolchain** | `_find_lean436_toolchain()` | Resolved `$HOME/.local/toolchains/leanprover--lean4---v4.36.0/bin/{lean,lake,leanchecker}` |
| **Read-Only API Probe (`$0.00`)** | `run_meta_wave2.py --probe-readonly` | **`4/4` GET `200 OK`:** `is_alive=true`, `service_status="operational"`, `live_model_count=10`, `required_models_present=true`, `active_batches_count=0`, `uploaded_files_count=2`, `spend_usd="0.000000"` (`models x-request-id: 8fd1c8f7-3a1b-49b3-80ca-0750ea32274b`, `batches: 9272addb-753c-4023-aa5a-944f70bc0c68`, `files: 23dcd219-e620-4cb2-a584-1bc0403e9e22`) |

---

## 2. 5-Row Live Canary Execution & Telemetry

**Command executed:**
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B \
  "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
  --mode chat --only-shard track_b_ember_stem_p1 --max-rows 5 \
  --concurrency 4 --max-budget-usd 0.05 --track-b-cap-usd 0.05 \
  --live --confirm-live-spend
```

- **Runner Transport Summary:** `RC=0`, `overall_pass=true`, `dispatch_ok=true`, `verified_all=false`, `verification_status="partial_canary"`, `budget_halted=false`, `rows_dispatched_this_run=5`, `rows_completed_this_run=5`, `http_retries_total=0`, `usage_fallback_count=0`, `failures=[]`.
- **Cost & Token Summary (`muse-ember-1.0`, `reasoning_effort="low"`, `max_completion_tokens=2048`):**
  - Worst-case cap reserved: `$0.005571` (`55713/10000000` USD) inside `$0.050000` canary cap.
  - Actual metered spend: **`$0.005215`** (`52151/10000000` USD; `1,906` prompt tokens + `10,049` completion tokens; `$0.044785` headroom vs `$0.05` canary cap).
- **Schema Verification Summary (`track_b_ember_stem_p1`, `5` rows):**
  - **`accepted_unique_count = 1`** (`20.0%` yield)
  - **`rejected_counts = {"ERR_EMPTY_CONTENT": 1, "ERR_JSON_PARSE": 3}`** (`80.0%` failure due to token exhaustion)

| Custom ID | Request ID (`x-request-id`) | `finish_reason` | Prompt Tok | Completion Tok | `reasoning_tokens` (of Completion) | `content` Chars | Cost (USD Exact `Fraction`) | Outcome |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | :--- | :--- |
| `track_b_ember_stem_p1:0000` | `9410706b-e953-4e37-b2fa-491844922cc0` | `length` | `383` | `2,048` | `2,046` (`99.9%`) | `0` (`None`) | `10623/10000000` (`$0.0010623`) | **REJECT (`ERR_EMPTY_CONTENT`)** |
| `track_b_ember_stem_p1:0001` | `58c456eb-6a3b-4dc5-9f31-f5b13d73c032` | `length` | `378` | `2,048` | `1,791` (`87.5%`) | `864` | `5309/5000000` (`$0.0010618`) | **REJECT (`ERR_JSON_PARSE`)** |
| `track_b_ember_stem_p1:0002` | `27fd316a-c18d-4577-9c6e-05a298449149` | `stop` | `382` | `1,857` | `1,008` (`54.3%`) | `2,122` | `9667/10000000` (`$0.0009667`) | **ACCEPTED** (`final_answer="4"`, `exact_linear_algebra`) |
| `track_b_ember_stem_p1:0003` | `a20752b3-a1d8-4671-936f-598ce6c35eb4` | `length` | `380` | `2,048` | `1,268` (`61.9%`) | `1,760` | `531/500000` (`$0.0010620`) | **REJECT (`ERR_JSON_PARSE`)** |
| `track_b_ember_stem_p1:0004` | `db1e3575-cb17-4587-b6f8-a6476977e7f6` | `length` | `383` | `2,048` | `1,463` (`71.4%`) | `1,694` | `10623/10000000` (`$0.0010623`) | **REJECT (`ERR_JSON_PARSE`)** |

---

## 3. Root-Cause Diagnosis & Rationale for Aborting Full `$26.97` Phase-1

1. **Hidden Reasoning-Token Exhaustion Inside `max_completion_tokens`:** Meta `muse-*` chat completions bill and cap `reasoning_tokens + content_tokens` under `max_completion_tokens`. Even at `reasoning_effort="low"`, `muse-ember-1.0` spent `1,008–2,046` `reasoning_tokens` (`mean 1,515.2`) before finishing JSON output, leaving insufficient headroom inside `2,048` tokens (`4/5` truncated at `finish_reason="length"`).
2. **Systemic Exposure Across All 13 Staged Phase-1 Shards (`5,604` rows, `$26.969704` worst-case):**
   - `track_a_ember_calib_p1..p4` (`2,400` rows, `$2.14`): `muse-ember-1.0`, `reasoning_effort="low"`, **`max_completion_tokens=1536`** (`512` fewer tokens than the `2048` cap that failed `80%` on canary).
   - `track_b_ember_lean_p1..p2` (`900` rows, `$1.02`) & `track_b_ember_stem_p1..p2` (`900` rows, `$1.00`): `muse-ember-1.0`, `reasoning_effort="low"`, `max_completion_tokens=2048`.
   - `track_a_spark_boundary_p1..p2` (`720` rows, `$7.39`) & `track_b_spark_lean_corpus` (`540` rows, `$6.62`): `muse-spark-1.3`, **`reasoning_effort="medium"`**, `max_completion_tokens=2048..2560`.
   - `track_a_wonder_flagship` (`72` rows, `$4.05`) & `track_b_wonder_lean_hard` (`72` rows, `$4.74`): `muse-wonder-1.0`, **`reasoning_effort="medium"`**, `max_completion_tokens=2560..3072`.
3. **Prior Repo Precedent Confirms Fix Direction:** Live Meta receipts in `$HOME/Projects/expedition/studies/meta_sam31_firewall/receipts/` (`arm_a_receipts_part3.json`, `arm_b_wonder_receipts.json`) show **`reasoning_effort="minimal"`** uses only `~105–254` `reasoning_tokens` (`5x–10x` lower reasoning overhead than `"low"`).
4. **Why Immediate Abort Preserved Capital:** Proceeding to the full `5,604`-row run with `run_meta_wave2.py @ ba3d22ae` unchanged would risk spending `$15–$27` of real Meta credits on truncated, schema-invalid completions (`finish_reason="length"` still bills full token usage). Per brief (`0` edits to `run_meta_wave2.py`, abort on canary deviation), execution stopped cleanly at `$0.005215`.

---

## 4. Artifact Inventory, Checksums & Post-Run Hygiene

All staged inputs and canary outputs remain intact as forensic state (`$0.005215` accounted in `state.json` & `.ledger.json`):

| Artifact (All `$HOME/Projects/expedition/scratch/meta_wave2_synth/...`) | Mode | SHA-256 Digest |
| :--- | :--- | :--- |
| `run_meta_wave2.py` (untouched) | `0644` | `ba3d22ae24979c249ad383e5ee4af1304a822d6b884b6cfee6a94c229228fe87` |
| `test_meta_wave2.py` (untouched) | `0644` | `79a6c097ba4b2960d86fefa566a864da7e02933813fefa39b0696dbc07a8f577` |
| `staged/SHA256SUMS` (`14/14 OK`) | `0644` | `b922e506836a72266719a52d45911b7cef06be3dc2067d392dce3fd417503055` |
| `staged/dryrun_manifest.json` (`14/14 OK`) | `0644` | `fa01b22b5712a799844d4312a34602a09921a3c6a1e8d74ffd75375b4c992a81` |
| `staged/state.json` | `0600` | `22a16529b3cbad33f8ad71286f77124970e21c9c1208379c7cccfc85792fef93` |
| `staged/results_chat/track_b_ember_stem_p1.jsonl` (`5` HTTP `200` lines) | `0600` | `64ab717100de4136df0b5e3e9c81c853481a2bbeb08cd792267538fe1e061ed9` |
| `staged/results_chat/track_b_ember_stem_p1.ledger.json` | `0600` | `ed8a6cda0ac366d6422cf1ffe443a7f1a97aea62ba23e8e1fcc561789051011f` |
| `staged/results_chat/track_b_ember_stem_p1_canary_5_verified.jsonl` (`1` accepted) | `0600` | `270ee62f1c6d4ff70a0f24b72ef24a15ffe7d9592e00ecfc18da37e7621ac0dc` |

- **Hygiene Verified:** `PYCACHE=0`, `0` stray processes, `aletheia audit-check staged/state.json --safety-scan --include-host-hygiene` -> `PASS` (`0` leaks), `aletheia audit-check staged/results_chat --safety-scan --include-host-hygiene` -> `PASS` (`0` leaks).

---

## 5. Recommended Coordinator Next Steps (Using Remaining `~$93.36` Before `2026-12-09 15:00 PST`)

1. **Phase-1 Remediation (`BatchSpec` Token/Effort Calibration + Fast R7 Delta Re-Audit):**
   - Switch `reasoning_effort` from `"low"`/`"medium"` to **`"minimal"`** on `BatchSpec` (or raise `max_completion_tokens` to `>= 4096–6144` while tuning `count`/budget cap) in `run_meta_wave2.py` so structured JSON outputs complete cleanly without `finish_reason="length"` truncation (`"minimal"` keeps worst-case `$26.97 <= $28.00` unchanged).
   - Re-stage inputs into a clean directory (preserving `$0.005215` canary accounting), run a **multi-shard mini-canary** (`2` rows each on `track_a_ember_calib_p1`, `track_b_ember_lean_p1`, `track_b_ember_stem_p1`, `track_b_spark_lean_corpus`, `track_b_wonder_lean_hard`; `~$0.10` total) to confirm `>= 90%` non-truncated valid JSONL + live `leanchecker --fresh` passes before launching full Phase-1.
2. **Phase-2 Allocation (`~$66` Remaining After Phase-1 `~$27` Spend, Before `2026-12-09 15:00 PST`):**
   - Dedicate the remaining `~$66` (using `reasoning_effort="minimal"` and generous `max_completion_tokens >= 4096`) to scaling `lean4_pure_init` `leanchecker --fresh`-certified proofs for SiliGoedel-V3 (`muse-spark-1.3` / `muse-wonder-1.0`) and targeted HALO OrthTriad / P455 hard boundary contrasts (`muse-spark-1.3`).
