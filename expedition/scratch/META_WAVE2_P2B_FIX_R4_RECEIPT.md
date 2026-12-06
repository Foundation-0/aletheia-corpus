# Meta Wave-2 Phase-2b Pre-Spend R4 Surgical Fix Receipt (`P1-1R4` + `P1-2R4` + `P2-1R4..P2-6R4` Closed, `$0.00` Live Spend)

- **Date (UTC):** `2026-12-06T13:12Z`
- **Worker / Directive:** `meta-p2b-fixer-r4` (`#7143`)
- **Audit Addressed:** `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R4_DEC06.md` (`sha256:969038749d2c317e2e65c4e9e540174d3094f5c895ba5fc1c2ef1440aa012bce`, `HOLD 0|2|7`); critiques `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_R4_CRITIQUES.md` (`sha256:e7a716a80a25923d7030db8e544d0e6c7f2e6e06ea68a70d661188fec13dba80`).
- **Strict Safety & Immutability Guardrails (`HOLD_PRIVATE_TOS`, `$0.00` Live Spend, `0` Key Reads):**
  - **Live Meta API Spend:** **`$0.000000`** (`0` live external API calls, `0` reads/prints of `chabi/*` or `credentials.toml`, `0` HF uploads, `0` git raw commits).
  - **Option A1, Phase-1 & Canonical Staged Phase-2b Artifacts Untouched (`100%` Byte-Identical):**
    - `run_meta_wave2.py`: `sha256:89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0` (`0` edits)
    - `test_meta_wave2.py`: `sha256:c2742cc1e76569a321a72195411abf1c250228c099aa938a6f528b60749a720d` (`0` edits)
    - `staged/SHA256SUMS`: `14/14 OK` (`state.json` `sha256:df27436d13242d57d4191374e62848f8f25f16579a4045fbd1bfb1d7da0c89e2`)
    - `staged_phase2/SHA256SUMS`: `17/17 OK` (`state.json` `sha256:0f50b4d3e5b8abe58a67a556d5dcafc5423acf2d8d99cca0bd22a591fe115353`)
    - `staged_phase2b/SHA256SUMS`: `25/25 OK` (`sha256:22b08521438827d24bbd47e8255e2692d5266a3feef2156b68f29994192151a9`), `phase2b_manifest.json` (`sha256:9518081228933bd7cc942fb1457ae903cefdaf12112f7a0cafa4494796af66b0`), and `24/24` `staged_phase2b/inputs/*.jsonl` 100% byte-identical.
  - **Private Permissions & Hygiene:** `NON600=0`, `NON700=0`, `SYMLINKS=0` (`4` dirs `0700`, `30` files `0600` in `staged_phase2b/`), `PYCACHE=0`, `0` bare `assert`s, `0` host-path literals.

---

## 1. R4 Closure Matrix (`P0: 0 | P1: 2/2 CLOSED | P2: 6/7 CLOSED, 1 INTENTIONALLY DEFERRED`)

| ID | Finding Summary | Root Fix | Verification Proof | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`P1-1R4`** (`hermes MAJOR-1`, `REPRO_M1_1A/1B`) | Failed `--phase2b-canary` (`1A`) or failed post-canary `--max-rows < 720` (`1B`) wrote `verification_failed`, permanently bricking `output_dir` across every recovery/retry CLI invocation. | Added `_classify_verification_failed_shards` (strict full-vs-partial classification cross-checked against on-disk `.ledger.json` using `max(state_comp, disk_comp)` so lowering `state.json` counts can never downgrade full-shard `REPRO2`), `_compute_slice_limits`, and scoped status `PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS = "partial_verification_failed"`. On failed partial `--phase2b-canary` or partial `--max-rows`, post-exec scopes status to `"partial_verification_failed"` and invalidates `canary_passed_models[muse-ember-1.0]`, `phase2b_canary_gate`, and stale `*_canary_receipt.jsonl` (so live launch always fails closed pre-key-read with `ERR_PHASE2B_CANARY_REQUIRED` until a fresh canary passes). Updated pre-key-read (`main`), pre-dispatch (`run_phase2b_chat_live_or_offline`), and post-load barriers to keep full-shard `verification_failed` unconditionally blocked (`REPRO2`), block anti-shrink laundering (`slice < completed_count`, e.g. `40 -> 5`), permit offline re-verification of all completed rows (`--verify-chat-offline --only-shard <sp> --max-rows <completed>`), permit same-size canary retry (`5 -> 5`) or fresh canary on another shard (`--only-shard <sp1>`), and permit post-fresh-canary wave completion (`--wave-mode auto` / `--only-shard`). | `t11` (`test_repro_m1`) + `t09` (`REPRO2` untouched): proves `REPRO_M1_1A` & `REPRO_M1_1B` scoped status, pre-key `0o000` CLI fail-closed (`ERR_PHASE2B_CANARY_REQUIRED`), pre-key & offline anti-shrink blocks (`40->5`, `5->2`), offline re-verify (`--max-rows 5` & `40`), transient `ERR_LEAN436_MISSING` offline recovery + fail-closed gate until 0-HTTP live canary + auto completion, cross-shard `--max-rows` invalidation of prior canary receipt, fresh canary on `sp1` unlocking `auto` / `--only-shard sp1`, and full-shard ledger tamper rejection. | **CLOSED** |
| **`P1-2R4`** (`hermes MAJOR-2`, `DIFF_STAGED_MANIFEST`) | Staged `staged_phase2b/chat_dryrun_manifest.json` predated R2/R3 (`files_checked: 29`, old `cumulative_wave_worst_case_usd` wave keys). | Regenerated `staged_phase2b/` via `$0.00` metadata-only `--dry-run --mode chat --max-usd 33.50 --exclude-models muse-wonder-1.0,muse-spark-1.3`. | `chat_dryrun_manifest.json` (`sha256:7e2840bd...`): `files_checked=30`, `non_600=0`, `non_700=0`, `max_expected_plus_wave_worst_case_usd="33.072301"`, all 5 waves emit `pre_wave_expected_plus_wave_worst_case_usd` + `running_max_expected_plus_wave_worst_case_usd` (0 old key); `25/25 SHA256SUMS` (`22b08521...`) & `phase2b_manifest.json` (`95180812...`) 100% byte-identical; `3x -I` temp dry-runs match staged manifest byte-for-byte. | **CLOSED** |
| **`P2-1R4`** (`MINOR-1`) | `_check_full_verified_file_disk` skipped SHA check if `verified_jsonl_sha256` empty; dry-run dirty reconcile dropped summary while keeping `verified_*`. | Required `_HEX64_RE.fullmatch(vs_sha)` in `_check_full_verified_file_disk`; downgraded `eff_st` to `"in_progress"` on dirty ledger reconcile when `prev_st in VERIFIED_SHARD_STATUSES`. | `t11` (`P2_1R4_VERIFIED_MISSING_SHA_REJECTED`) + `t08` Part C (`output_dir=full_dir` across W1..W5). | **CLOSED** |
| **`P2-2R4`** (`MINOR-2`) | Canary re-run on already-verified shard with A1 collision overwrote full `verification_summary`. | Guarded shard status & `verification_summary` updates in `_enforce_phase2a1_verified_output_dedup` canary branch with `not is_already_verified`. | `t11` (`P2_2R4_VERIFIED_CANARY_COLLISION_PRESERVES_SUMMARY`). | **CLOSED** |
| **`P2-3R4`** (`MINOR-3`) | `shard_name` prefix check allowed path traversal (`..`/`/`). | Enforced exact membership `sname in PHASE2B_SHARD_KEY_SET` in `validate_phase2b_canary_receipt`, post-exec receipt persistence, and `_classify_verification_failed_shards`. | `t11` (`P2_3R4_PATH_TRAVERSAL_SHARD_REJECTED`). | **CLOSED** |
| **`P2-4R4`** (`MINOR-4`) | `_enforce_phase2a1_verified_output_dedup` was fail-open when `phase2a1_dir/verified_outputs` absent; `catalog_complete` ignored check flag. | Added `require_a1_dir=require_prior_disk` fail-closed `ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING` and required `phase2_a1_outputs_checked is True` (and zero full/partial failed shards) for `catalog_complete`. | `t11` (`P2_4R4_MISSING_A1_VERIFIED_OUTPUTS_FAILS_CLOSED`); host `staged_phase2/verified_outputs/` present (`15` files). | **CLOSED** |
| **`P2-5R4`** (`MINOR-5`) | Post-canary `--max-rows` partial slices skipped A1 verified-output dedup. | Extended `_enforce_phase2a1_verified_output_dedup` to filter `results_chat/{sname}_canary_*_verified.jsonl` when `max_rows is not None` (updating slice summary SHA/count without mutating the 5-row canary receipt unless `kept_c == 0`). | `t11` (`P2_5R4_MAX_ROWS_PARTIAL_SLICE_A1_DEDUP`). | **CLOSED** |
| **`P2-6R4`** (`MINOR-6`) | `test_08` Part C omitted `output_dir=full_dir`; `main()` checked `len(v) > 0` instead of explicit boolean. | Passed `output_dir=full_dir` with `0600` verified outputs & SHAs across W1..W5 in `test_08` Part C; added explicit `"passed": True` to all 11 test return dicts and enforced `v.get("passed") is True` in `main()`. | Live `11/11` & `3x -I` `11/11` suites pass. | **CLOSED** |
| **`P2-7R4`** (`MINOR-7`) | `--run-live-lean` defaults to `False`. | Left default `False` intentionally to preserve CLI/test compatibility; operator live launch runbook passes `--run-live-lean`. | Non-blocking; documented in operator launch command. | **DEFERRED (Non-Blocking)** |

---

## 2. Delivered Artifacts & Full 64-Char SHA-256 Digests (`$HOME/Projects/expedition/scratch/meta_wave2_synth/...`)

| Artifact | Lines / Bytes | Mode | Full 64-Char SHA-256 Digest | `audit-check` |
| :--- | :---: | :---: | :--- | :---: |
| `run_meta_wave2_p2b.py` | `3,633` L / `171,757` B | `0644` | `c424af3fdecf51301ade5b9189f72c87bec2cbd95a8ba01cf72782aa50a2fe1c` | **`PASS`** |
| `test_meta_wave2_p2b.py` | `3,738` L / `181,163` B | `0644` | `2d5849cab5a2466281feaf2de1981d258bb7942a9d0d8c74b7669b07a013465d` | **`PASS`** |
| `staged_phase2b/chat_dryrun_manifest.json` (`P1-2R4` refreshed) | `753` L / `31,919` B | `0600` | `7e2840bdeb9b024ceb0b981eef6ba574587bae636e4ca4e3d4a0dd78064447f5` | **`PASS`** |
| `staged_phase2b/SHA256SUMS` (`25/25 OK`, untouched) | `25` L / `2,874` B | `0600` | `22b08521438827d24bbd47e8255e2692d5266a3feef2156b68f29994192151a9` | **`PASS`** |
| `staged_phase2b/phase2b_manifest.json` (untouched) | `558` L / `22,086` B | `0600` | `9518081228933bd7cc942fb1457ae903cefdaf12112f7a0cafa4494796af66b0` | **`PASS`** |
| `run_meta_wave2.py` (Option A1 baseline — untouched) | `11,230` L / `479,506` B | `0644` | `89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0` | Immutable |
| `test_meta_wave2.py` (Option A1 baseline — untouched) | `9,819` L / `456,103` B | `0644` | `c2742cc1e76569a321a72195411abf1c250228c099aa938a6f528b60749a720d` | Immutable |

---

## 3. Independent Verification Matrix (`$0.00` Live Spend, `0` Key Reads, `NON600=0`, `PYCACHE=0`)

| Gate | Command / Modes | Observed Result & Digest |
| :--- | :--- | :--- |
| **Live `leanchecker --fresh` Suite (Serialized 1 Proc, K-06)** | `CUDA_VISIBLE_DEVICES="" taskset -c 0-3 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B test_meta_wave2_p2b.py` (`t01`–`t11`, `588.10s`) | **`11/11 PASS` (`RC=0`, `0 B` stderr, `2,578 B` stdout):** `sha256:ba232d502ce77071cbe7e54061627c491d546c9d4a0c301d8289a519438f8f90`, `live_spend_usd="0.000000"`, `leanchecker_fresh_executed=true`, `p1_1r4_failed_canary_and_max_rows_recovery_and_gating_verified=true`, `p2_1r4_to_p2_5r4_hardening_verified=true`, all `t01`–`t11` `"passed": true` |
| **`3x -I` `--skip-leanchecker` Parity (Serialized 1 Proc, K-06)** | `CUDA_VISIBLE_DEVICES="" taskset -c 0-3 $HOME/.venvs/aletheia-gpu/bin/python3 {-I -B, -I -O -B, -I -B -W error} test_meta_wave2_p2b.py --skip-leanchecker` (`715.49s` total) | **`11/11 x 3` Bit-Exact PASS (`RC=0`, `0 B` stderr, `2,579 B` stdout):** identical `sha256:2b3a2efa4ad50e9c26b6272ab8aeedba8667ac3dca5f9e1ce1a42f7508b34848`, `live_spend_usd="0.000000"` |
| **`3x -I` Temp Dry-Run & Staged Manifest Parity** | `$HOME/.venvs/aletheia-gpu/bin/python3 {-I -B, -I -O -B, -I -B -W error} run_meta_wave2_p2b.py --dry-run --mode chat --max-usd 33.50 --exclude-models muse-wonder-1.0,muse-spark-1.3` | **`3/3` Bit-Exact PASS (`RC=0`, `0 B` stderr):** `sha256:d9996ccc5f637e68d29acd2203446b5c64b373a44dd4be5579f03a9125c01aca`; `chat_dryrun_manifest.json`, `phase2b_manifest.json`, and `SHA256SUMS` 100% byte-identical to `staged_phase2b/` |
| **Checksums, Overlap & Hygiene** | `sha256sum -c SHA256SUMS` + direct `17,280`-vs-`14,404` scan + `os.walk(staged_phase2b, followlinks=False)` | **PASS:** `staged/` `14/14 OK`, `staged_phase2/` `17/17 OK`, `staged_phase2b/` `25/25 OK`; `0` `custom_id` & `0` message overlap vs `14,404` prior rows (`5,604` P1 + `8,800` A1; `0` intra-P2b dupes; `100%` `muse-ember-1.0`/`low`/`6144`); `staged_phase2b/` `4` dirs `0700` / `30` files `0600` (`NON700=0`, `NON600=0`, `SYMLINKS=0`); `PYCACHE=0` |
| **`aletheia audit-check`** | `$HOME/.local/bin/aletheia audit-check <target> --safety-scan --include-host-hygiene` | **ALL PASS:** `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, `staged_phase2b/` (`30` files), and this receipt (`0` leaks, `0` bare `assert`s, `0` CRLF, `0` symlinks, `PYCACHE=0`) |

---

## 4. Clearance Status

Live Meta API spend remains **`HELD` (`$0.00` spent)** pending final pre-spend R5/clearance check on the R4 closure (`P1-1R4`, `P1-2R4`, `P2-1R4..P2-6R4`; `0` GPU re-check needed).
