# Meta Wave-2 Phase-2 R3 Option A1 Micro-Patch Receipt (`--exclude-models muse-wonder-1.0`, `$0.00` Spend)

- **Date (UTC):** `2026-12-06T01:10Z`
- **Worker / Assignment:** `meta-p2-r3-a1` (`#6926`, `$HOME/Projects/expedition/scratch/BRIEF_meta_p2_r3_a1.md`, revived `#6941`)
- **Spend & Secret Hygiene (`HOLD_PRIVATE_TOS`):** **`$0.000000` live Meta API spend**, **`0` HTTP calls**, **`0` reads of `$HOME/Documents/aletheia/setup/chabi/meta.txt`**, **`0` Hugging Face uploads**, **`PYCACHE=0`**, **`0` bare `assert`s**.
- **Scope:** Surgical R3 Option A1 micro-patch in `$HOME/Projects/expedition/scratch/meta_wave2_synth/` adding fail-closed `--exclude-models` across `--mode chat`, `--mode batch`, `--dry-run`, and `--verify-chat-offline`, dynamic active-model canary enforcement, `SHA256SUMS` active-shard verification, and zero-risk R2 `P2` hardening (`P2-1`..`P2-4`, `P2-6`), while leaving Phase-1 (`staged/`), Phase-2 (`staged_phase2/SHA256SUMS`, `staged_phase2/state.json`, `staged_phase2/results_chat/*`) **100% byte-untouched**.

---

## 1. Modified Artifacts & Cryptographic Digests

| Artifact (`$HOME/Projects/expedition/scratch/meta_wave2_synth/...`) | R2 Baseline SHA-256 | R3 Option A1 SHA-256 | Lines / Bytes / Mode | `audit-check --safety-scan --strict-ancestors` |
| :--- | :--- | :--- | :--- | :--- |
| `run_meta_wave2.py` | `db62bd43bbd8f8380a0db03d860a6d4d1001678ac62374aebb08e9cdb282468c` (`10,926` L / `466,824` B) | `89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0` | `11,230` L / `479,506` B / `0644` | **`PASS`** (`0` leaks, `0` bare asserts, `0` CRLF, `0` pycache) |
| `test_meta_wave2.py` | `2a3a97861545e9a788a402a5328611a094fb562171b1b4387784d01a0dcace8c` (`9,074` L / `420,393` B) | `c2742cc1e76569a321a72195411abf1c250228c099aa938a6f528b60749a720d` | `9,819` L / `456,103` B / `0644` | **`PASS`** (`0` leaks, `0` bare asserts, `0` CRLF, `0` pycache) |

---

## 2. Surgical R3 Option A1 Changes & Zero-Risk R2 `P2` Hardening

### 2.1 Option A1 Core (`--exclude-models` & Dynamic Active-Model Canary Gate)
1. **Fail-Closed Model Exclusion (`run_meta_wave2.py:6351-6414`, `:10483-10529`, `:10811-10816`, `:10961-10968`):**
   - Added `--exclude-models` (`action="append"`, supporting comma-separated and/or repeated values, e.g., `--exclude-models muse-wonder-1.0`).
   - `parse_exclude_models()` rejects empty/blank tokens, non-string values, and unknown model names outside `MODEL_PRICING_USD_PER_1M` with `SchemaValidationError("ERR_UNKNOWN_EXCLUDE_MODEL", ...)`.
   - `filter_specs_excluding_models()` removes all excluded-model specs and fails closed with `SchemaValidationError("ERR_NO_ACTIVE_SHARDS", ...)` if `0` active shards remain (including excluding all 3 models or combining `--only-shard track_b_p2_wonder_frontier --exclude-models muse-wonder-1.0`), plus defense-in-depth `ERR_EXCLUDED_MODEL_PRESENT` in both spec filtering and the pending chat dispatch queue.
   - Wired across `select_specs`, `run_dry_run`, `run_chat_dry_run`, `execute_live_batches`, `execute_live_chat`, and `main()` (covering `--dry-run`, `--mode chat`, `--mode batch`, `--phase2-canary`, and `--verify-chat-offline`). When `--exclude-models` is omitted, `dryrun_manifest.json` / `chat_dryrun_manifest.json` schema and 16-shard compatibility remain unchanged.
2. **Dynamic Active-Model Canary Prerequisite Gate (`run_meta_wave2.py:6501-6629`, `:7269-7272`, `:9110-9118`, `:11111-11125`):**
   - Extended `validate_phase2_three_family_canary_receipt(state, *, required_models=None)` so:
     - Default (`required_models=None`) still enforces all 3 `PHASE2_REQUIRED_CANARY_MODELS`.
     - Live dispatch in `main()` (pre-key-read), `execute_live_chat` (under flock), and `execute_live_batches` (under flock) dynamically requires `required_models = frozenset(s.model for s in specs)` (`active_models_to_dispatch`).
     - With `--exclude-models muse-wonder-1.0`, `active_models == {"muse-ember-1.0", "muse-spark-1.3"}` — BOTH already `passed=True` in `staged_phase2/state.json`, while omitting `--exclude-models` STILL fails closed (`ERR_PHASE2_CANARY_REQUIRED`, `0` HTTP, `0` key reads), and missing `passed=True` on either `muse-spark-1.3` or `muse-ember-1.0` STILL fails closed (`ERR_PHASE2_CANARY_REQUIRED`, `0` HTTP, `0` key reads).
3. **Staged `SHA256SUMS` Active-Shard Integrity Verification (`run_meta_wave2.py:6417-6498`, `:7324-7330`, `:8762-8766`, `:9137-9141`, `:10613-10622`):**
   - Added `verify_staged_sha256sums()` verifying every active shard against `output_dir/SHA256SUMS` whenever `SHA256SUMS` exists (`ERR_STAGED_SHA256SUMS_MISMATCH` / `ERR_STAGED_SHA256SUMS_MISSING` / `ERR_SHA256SUMS_FORMAT`) before writing or making any HTTP call. Verified `15/15` active shards against all `17` entries of `staged_phase2/SHA256SUMS` without clobbering `SHA256SUMS` or `dryrun_manifest.json`.

### 2.2 Opportunistic Zero-Risk R2 `P2` Closures (from `AUDIT_META_WAVE2_P2_R2_DEC05.md`)
- **`P2-1` (Partial `input_sha256` Receipt Cross-Check, `:6589-6593`):** Whenever `input_sha256` is present in `canary_passed_models[model]` (all real receipts including `staged_phase2/state.json`), verify exact equality with `chat.shards[shard_name]["input_sha256"]` (`0` schema breakage for existing test seeds).
- **`P2-2` (Batch Acceptance Floor Denominator, `:7637-7646`):** `execute_live_batches` now evaluates `evaluate_phase2_acceptance_floor(len(accepted), spec.count)` so truncated batch outputs (e.g., `1/8` returned lines) fail closed with `ERR_PHASE2_ACCEPTANCE_FLOOR`.
- **`P2-3` (`_aux*` Triviality Scoping + `x - x = 0` / `Nat.zero`, `:4237-4246`, `:4350-4351`, `:4620-4629`):** `_SIMPLE_LEAN_ZERO_RE` matches `0+`, `Nat.zero`, and `_root_.Nat.zero`; `_is_trivial_identity_prop` blocks `x - x = 0` / `Nat.zero`; `audit_lean4_pure_init_static` scopes trivial-identity rejection to non-`_aux*` theorems when substantive non-`_aux*` declarations exist (while still rejecting vacuous `True` on all declarations and rejecting `_aux*`-only trivial files).
- **`P2-4` (`HTTP 408` Request Timeout Ambiguous Tombstone, `:232`, `:1693`, `:1782`):** Added `AMBIGUOUS_CHAT_HTTP_EXTRA_CODES = frozenset({408})` so `HTTP 408` raises `ChatAmbiguousBillingError("ERR_META_HTTP_408_AMBIGUOUS")` with `0` duplicate retries and writes a durable `0600` tombstone at `worst_case_usd_q`.
- **`P2-6` (Dynamic Verifier Summary, `test_meta_wave2.py:9803-9815`):** `tests_passed` and `overall_pass` are derived dynamically from `results`.

---

## 3. Exact `Fraction` Active 15-Shard Budget & Dry-Run Parity (`$0.00` Spend)

### 3.1 Exact Rational Budget Breakdown (Active 15 Shards: `--exclude-models muse-wonder-1.0`)

| Component | Shards | Rows | Exact Rational USD (`Fraction`) | Decimal USD | Notes |
| :--- | ---: | ---: | :--- | ---: | :--- |
| Excluded: `muse-wonder-1.0` (`track_b_p2_wonder_frontier`) | `0` active (`1` skipped) | `0` (`80` skipped) | `0/1` (`640997/62500` avoided) | `$0.000000` (`$10.255952` avoided) | Provably blocked (`0` rows dispatched/reserved) |
| Active: `muse-spark-1.3` (`low @ 6144`) | `5` | `720` | `3200313/160000` | `$20.001956` | `5` canary rows already completed & verified |
| Active: `muse-ember-1.0` (`low @ 6144`) | `10` | `8,000` | `2003476/78125` | `$25.644493` | `5` canary rows already completed & verified |
| **Active 15-Shard Full Worst-Case (`fresh`)** | **`15`** | **`8,720`** | **`912928981/20000000`** | **`$45.646449`** | **`<= $46.00 <= $58.00 <= $62.168556` remaining** |
| Already Committed in `staged_phase2/state.json` | `3` canary slices | `15` (`10` in-scope + `5` wonder sunk) | `13682503/20000000` | `$0.684125` | `$0.583700` wonder sunk + `$0.091739` spark + `$0.008686` ember |
| **Pending New Rows on Resume (`staged_phase2/` clone)** | **`15`** | **`8,710`** (`8,720 - 10`) | **`909831767/20000000`** | **`$45.491588`** | Zero duplicate billing on `10` passing canary rows |
| **Cumulative Worst-Case (Sunk + Pending)** | **`15` active** | **`8,720` active** | **`923514270/20000000`** | **`$46.175714`** | **`$11.824287` headroom under `$58.00` cap** (`$16.676967` under `$62.852681` pre-Phase-2 balance) |

### 3.2 Dry-Run Bit-Exact Parity & Real-State Clone Verification (`0` Key Reads, `0` Edits to `staged_phase2/`)

| Verification Check | Flags / Runs | Outcome & Exact Stdout Digest |
| :--- | :--- | :--- |
| `--dry-run --phase2 --exclude-models muse-wonder-1.0` (fresh temp dirs) | `3x -I -B`, `-I -O -B`, `-I -B -W error` | **5/5 Bit-Exact PASS (`RC=0`, `0 B` stderr):** `sha256:333f3a8ae7fddf45cee90e56c5ec268ee2242bad69adc4d3a8baf734d9c86f48`; `15` batches, `8,720` rows, `$45.646449` (`912928981/20000000`), manifest `dryrun_manifest_subset_af4044496b73.json`, `SHA256SUMS.subset_af4044496b73` |
| `--dry-run --phase2 --mode chat --exclude-models muse-wonder-1.0` (fresh temp dirs) | `3x -I -B`, `-I -O -B`, `-I -B -W error` | **5/5 Bit-Exact PASS (`RC=0`, `0 B` stderr):** `sha256:77e36355ca216f1afc7c5b7af2b708aebbb06ebd0b821c068ee98331292b1cfc`; `15` shards, `8,720` rows, `$45.646449` (`912928981/20000000`), manifest `chat_dryrun_manifest_subset_af4044496b73.json` |
| `--dry-run --phase2 --mode chat --exclude-models muse-wonder-1.0` (cloned `staged_phase2/`) | `3x -I -B` | **3/3 Bit-Exact PASS (`RC=0`, `0 B` stderr):** `sha256:4b22e0d6ab7f4f9542e0085b957ec16635b7948e5e975ef91959c615f7b63924`; `staged_from_disk_shards=15`, `generated_missing_shards=0`, `sha256sums_audit={active_shards_verified:15, total_sha256sums_entries:17}`, `total_completed_rows_in_scope=10`, `total_pending_rows=8710`, `already_committed_usd="0.684125"`, `pending_worst_case_usd="45.491588"`, `cumulative_worst_case_usd="46.175714"` |
| Direct Real `staged_phase2/state.json` Canary Validation | `-I -B` (read-only) | **PASS:** default 3-family check STILL blocked (`ERR_PHASE2_CANARY_REQUIRED`); active 2-family `{muse-ember-1.0, muse-spark-1.3}` check **`passed=True`** |
| Full 16-Shard Compatibility (`--dry-run --phase2`, no `--exclude-models`) | `-I -B` (fresh temp dir) | **PASS:** `16` batches, `8,800` rows, `$55.902401` (`1118048021/20000000`), `has_excluded_models_key=False` |

---

## 4. Full `5/5` Live-`leanchecker` Test Suite Matrix & Immutability Proof

### 4.1 `test_meta_wave2.py` (`41/41` Tests: `t01`–`t39` + New R3 `t40` & `t41`, Live Lean `4.36.0` + `leanchecker --fresh`)
- Added `test_40_r3_a1_exclude_models_and_dynamic_canary_gate` (`test_meta_wave2.py:8998-9501`): proves `6` fail-closed negative exclude controls (`foo`, `""`, `"muse-wonder-1.0,"`, `"  "`, exclude-all-3, exclude-only-shard), exact `Fraction` 15-shard `$45.646449` (`912928981/20000000`) in batch & chat dry-runs, `15/17` `SHA256SUMS` verification + 1-byte tamper rejection (`ERR_STAGED_SHA256SUMS_MISMATCH`), live loopback chat dispatch with `wonder` failed & `{ember, spark}` passed (`0` wonder dispatched, `4` canary rows resumed, `0` HTTP fail-closed when omitting `--exclude-models` or when `spark`/`ember` missing or `input_sha256` tampered), `--verify-chat-offline --exclude-models muse-wonder-1.0`, and live mock batch mode (`0` wonder bytes uploaded/submitted).
- Added `test_41_r3_p2_hardening_408_aux_and_batch_floor` (`test_meta_wave2.py:9504-9746`): proves `P2-3` `_aux*` helper scoping + `x - x = 0`/`Nat.zero` rejection + `_aux*`-only trivial & vacuous rejection, `P2-4` `HTTP 408` `ChatAmbiguousBillingError` (`0` retries, durable `0600` tombstone, `0` redispatch on resume in both mock and real loopback HTTP), and `P2-2` batch `1/8` truncated output rejection via `spec.count`.

| Run | Python Flags | Elapsed | Exit / Stderr | Tests (`t10`/`t18`/`t31`/`t35`/`t36` Live `leanchecker --fresh`) | Stdout SHA-256 |
| :--- | :--- | ---: | :--- | :--- | :--- |
| `run1_IB` | `-I -B` | `509.4s` | `RC=0` / `0 B` | **`41/41 PASS`** (`leanchecker --fresh`: all `True`) | `b6f75d34a3fc5a1a...` *(bit-exact prefix)* |
| `run2_IB` | `-I -B` | `470.1s` | `RC=0` / `0 B` | **`41/41 PASS`** (`leanchecker --fresh`: all `True`) | `b6f75d34a3fc5a1a...` *(bit-exact prefix)* |
| `run3_IB` | `-I -B` | `471.7s` | `RC=0` / `0 B` | **`41/41 PASS`** (`leanchecker --fresh`: all `True`) | `b6f75d34a3fc5a1a...` *(bit-exact prefix)* |
| `run4_IOB` | `-I -O -B` | `497.1s` | `RC=0` / `0 B` | **`41/41 PASS`** (`leanchecker --fresh`: all `True`) | `b6f75d34a3fc5a1a7929ceffd3478a476101ca008db94e9462ddfbd7e4f99534` |
| `run5_IBW` | `-I -B -W error` | `506.9s` | `RC=0` / `0 B` | **`41/41 PASS`** (`leanchecker --fresh`: all `True`) | `b6f75d34a3fc5a1a7929ceffd3478a476101ca008db94e9462ddfbd7e4f99534` |

### 4.2 Phase-1 & Phase-2 Immutability & Permission Verification (`100%` Untouched)

| Immutable Artifact (`$HOME/Projects/expedition/scratch/meta_wave2_synth/...`) | Mode | Integrity / Checksum Status | Full 64-Char SHA-256 Digest |
| :--- | :---: | :--- | :--- |
| `staged/SHA256SUMS` | `0644` | **`14/14 OK`** (untouched) | `b82924769f35f61ee77f99be2b1c51c058eb354d4dda4fd678e8cca3283cf8a8` |
| `staged/state.json` | `0600` | Untouched | `df27436d13242d57d4191374e62848f8f25f16579a4045fbd1bfb1d7da0c89e2` |
| `staged_phase2/SHA256SUMS` | `0644` | **`17/17 OK`** (untouched) | `d67b7678f18c74849d90f54ec6ca5f88b71354bd872ce8682bde1053f928fdf5` |
| `staged_phase2/state.json` | `0600` | Untouched (`ember`+`spark` `passed=True`) | `5d053dbc06e4896eb811ff0c3d7545053ab3491b3fa2438dbc13ecabd68d0019` |
| `staged_phase2/results_chat/*` (`8` files) | `0600` | All `8/8` byte-identical to R2 receipt | `c18a5bf4...`, `afddceba...`, `68b9af17...`, `c7001809...`, `43860d56...`, `266fc5b8...`, `835bcaa1...`, `1953b9d3...` |

---

## 5. Exact Post-Audit Live Dispatch & `$0.00` Offline `leanchecker --fresh` Commands

> **HOLD PENDING BLINDED R3 AUDIT CLEARANCE (`SOP-11`):** Do **not** run Step 2 below until the blinded R3 council clears `run_meta_wave2.py` (`89125640...`) and `test_meta_wave2.py` (`c2742cc1...`).

1. **Zero-Spend Pre-Launch Dry-Run Check against Live `staged_phase2/` (`$0.00`, `0` HTTP, `0` Key Reads):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
     --phase2 --mode chat --dry-run \
     --exclude-models muse-wonder-1.0 \
     --output-dir "$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2" \
     --phase1-dir "$HOME/Projects/expedition/scratch/meta_wave2_synth/staged" \
     --max-budget-usd 58.00
   ```
2. **Post-Audit Live 15-Shard Option A1 Dispatch (`8,710` Pending `spark`+`ember` Rows, `$45.491588` Pending wc / `$46.175714` Cumulative wc `<= $58.00`, Resuming `10` Passing Canary Rows @ `$0.00`, `0` `wonder` Rows):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
     --phase2 --mode chat --live --confirm-live-spend \
     --exclude-models muse-wonder-1.0 \
     --concurrency 8 \
     --output-dir "$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2" \
     --phase1-dir "$HOME/Projects/expedition/scratch/meta_wave2_synth/staged" \
     --max-budget-usd 58.00
   ```
3. **Post-Dispatch `$0.00` Offline `Lean 4.36.0` + `leanchecker --fresh` Victory Harvest (`0` HTTP, `0` Key Reads, CPU-Pinned):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 taskset -c 0-3 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
     --phase2 --mode chat --verify-chat-offline --run-live-lean \
     --exclude-models muse-wonder-1.0 \
     --output-dir "$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2" \
     --phase1-dir "$HOME/Projects/expedition/scratch/meta_wave2_synth/staged" \
     --max-budget-usd 58.00
   ```
