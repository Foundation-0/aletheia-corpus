# Meta Wave-2 Phase-2b Pre-Spend R3 Surgical Fix Receipt (`P1-4R` + `P2-1R3..P2-3R3` Closed, `$0.00` Live Spend)

- **Date (UTC):** `2026-12-06T11:25Z`
- **Worker / Directive:** `meta-p2b-fixer-r3` (`#7102`, `$HOME/Projects/expedition/scratch/BRIEF_META_P2B_FIXER_R3.md`)
- **Audit Addressed:** `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R3_DEC06.md` (`sha256:645682f7f79427b7060589e79f256e1da3f3d1f209db5f09b0083d9649455893`); critiques `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_R3_CRITIQUES.md` (`sha256:590d64d47d8e5875631011c189771aabe21ea3c8b0a9e01015ea1f16ed1190c9`)
- **Strict Safety & Immutability Guardrails (`HOLD_PRIVATE_TOS`, `$0.00` Live Spend):**
  - **Live Meta API Spend:** **`$0.000000`** (`0` live external API calls, `0` reads/prints of `chabi/*` or `credentials.toml`, `0` HF uploads, `0` git raw commits).
  - **Option A1, Phase-1 & Staged Phase-2b Artifacts Untouched (`100%` Byte-Identical):**
    - `run_meta_wave2.py`: `sha256:89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0` (`0` edits)
    - `test_meta_wave2.py`: `sha256:c2742cc1e76569a321a72195411abf1c250228c099aa938a6f528b60749a720d` (`0` edits)
    - `staged/SHA256SUMS`: `14/14 OK` | `staged_phase2/SHA256SUMS`: `17/17 OK`
    - `staged_phase2b/SHA256SUMS`: `25/25 OK` (`sha256:22b08521438827d24bbd47e8255e2692d5266a3feef2156b68f29994192151a9`), `phase2b_manifest.json` (`sha256:9518081228933bd7cc942fb1457ae903cefdaf12112f7a0cafa4494796af66b0`), and `24/24` `staged_phase2b/inputs/*.jsonl` untouched (`26/26` byte-exact parity against fresh temp dry-run).
  - **Private Permissions & Hygiene:** `NON600=0` (`4` dirs `0700`, `29` files `0600`, `0` symlinks in `staged_phase2b/`; `4` dirs `0700`, `30` files `0600` in fresh temp dry-run), `PYCACHE=0`, `0` bare `assert`s, `0` unix home-path literals.

---

## 1. R3 Closure Matrix (`P0: 0 | P1: 1/1 CLOSED | P2: 3/3 CLOSED`)

| ID | Finding Summary | Root Fix in `run_meta_wave2_p2b.py` | Regression & Negative-Control Proof (`test_meta_wave2_p2b.py`) | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`P1-4R`** (`hermes M1`, `REPRO_M1`) | `--live --max-rows 40` after `--phase2b-canary` caused immutable `W2` to unlink `_canary_5_verified.jsonl` and overwrite `verified_jsonl_sha256` with the 40-row SHA, locking out `--live --wave-mode auto` (`ERR_PHASE2B_CANARY_REQUIRED`). | On passing `--phase2b-canary`, persist an immutable `0600` canary receipt copy `results_chat/{sname}_canary_receipt.jsonl` (outside `W2`'s `{sname}_canary_*_verified.jsonl` cleanup glob) and record `canary_receipt_path` alongside `canary_verified_sha256` in `phase2b_canary_gate` and `canary_passed_models` (unlinking stale receipts on failed canary / zeroed A1 dedup). In `validate_phase2b_canary_receipt`, always verify `rcpt_path` on disk against `exp_can_sha` and `acc_cnt`, support post-canary `partial_canary` slices (`shard_can_rel != can_rel`) by requiring `has_p2b_cg and has_rcpt_ref and exp_can_sha is not None` and verifying `output_dir / shard_can_rel` against `vs_sha` and `slice_acc`, and allow `has_rcpt_ref` in post-canary resumable halt recovery (`halted_ambiguous`, etc.). | `t11` (`test_repro_m1`): reproduces full `--phase2b-canary -> --live --max-rows 40 -> --live --wave-mode auto` clean flow (proving `_canary_5_verified.jsonl` was unlinked by `W2`, `_canary_40_verified.jsonl` verified, and `0600` `_canary_receipt.jsonl` survived) + post-`--max-rows 40` `halted_ambiguous` -> `--retry-ambiguous` resume; proves unpassed canary, failed canary, failed `--max-rows 40` quality gate, and 4 post-40 tamper controls (receipt tamper/delete, `_canary_40` tamper, removed `phase2b_canary_gate`) all fail closed (`ERR_PHASE2B_CANARY_REQUIRED`, `0` extra HTTP). | **CLOSED** |
| **`P2-1R3`** (`hermes m1`, `REPRO_m1`) | Deleting both `phase2b_manifest.json` and its `SHA256SUMS` line skipped manifest parity check (`:1572-1574`). | Required `"phase2b_manifest.json" in sums_map` in `verify_phase2b_sha256sums` (`ERR_STAGED_SHA256SUMS_MISSING`) and `man_path.exists()` in `_verify_phase2b_live_manifest_and_generator_shas` (`ERR_PHASE2B_MANIFEST_MISSING`). | Updated `_stage_small_specs` + `test_02` to emit `phase2b_manifest.json` + `SHA256SUMS` entry; `test_repro_m1` deletes both and proves fail-closed `ERR_STAGED_SHA256SUMS_MISSING` / `ERR_PHASE2B_MANIFEST_MISSING` across direct checks & offline verify. | **CLOSED** |
| **`P2-2R3`** (`hermes m2`) | `cumulative_wave_worst_case_usd` in `project_phase2b_wave_schedule` (`:1696`) was non-monotone across projected waves (`32.52 -> 31.35`). | Renamed per-wave field to `pre_wave_expected_plus_wave_worst_case_usd`, added monotone `running_max_expected_plus_wave_worst_case_usd` per wave, and emitted `max_expected_plus_wave_worst_case_usd` on the schedule summary (`active_wave` binding admission unchanged). | `test_02` + `test_repro_m1` verify misleading label absent, explicit wave-peak & monotone running-max keys present, non-decreasing peak (`<= $33.50`), and exact match with `max_expected_plus_wave_worst_case_usd`. | **CLOSED** |
| **`P2-3R3`** (`hermes m3` refined) | `validate_phase2b_canary_receipt` checked `acc_cnt >= 1` without `acc_cnt <= vjson` (`:1199-1200`). | Tightened receipt validation to `1 <= acc_cnt <= vjson` (and `1 <= slice_acc <= slice_vjson` on post-canary partial slices), aligned with `W2.evaluate_canary_quality_gate`. | `test_repro_m1` proves `valid_json=4, accepted=1` passes while `accepted=5 > valid_json=4` and `accepted=0` fail closed (`ERR_PHASE2B_CANARY_REQUIRED`). | **CLOSED** |

---

## 2. Delivered Artifacts & Full 64-Char SHA-256 Digests (`$HOME/Projects/expedition/scratch/meta_wave2_synth/...`)

| Artifact | Lines / Bytes | Mode | Full 64-Char SHA-256 Digest | `audit-check` |
| :--- | :---: | :---: | :--- | :---: |
| `run_meta_wave2_p2b.py` | `3,359` L / `158,023` B | `0644` | `dc28edeef0ff06ce8621215bd7f40f2ae8f5052c3931a2c643fe5141b1f5acba` | **`PASS`** |
| `test_meta_wave2_p2b.py` | `3,013` L / `145,631` B | `0644` | `c20bb524c579dfc76c8b2a0d01b295bde9ac2d7b4b7764cca7b86ffe40f78397` | **`PASS`** |
| `staged_phase2b/SHA256SUMS` (`25/25 OK`, untouched) | `25` L / `2,874` B | `0600` | `22b08521438827d24bbd47e8255e2692d5266a3feef2156b68f29994192151a9` | **`PASS`** |
| `staged_phase2b/phase2b_manifest.json` (untouched) | `558` L / `22,086` B | `0600` | `9518081228933bd7cc942fb1457ae903cefdaf12112f7a0cafa4494796af66b0` | **`PASS`** |
| `run_meta_wave2.py` (Option A1 baseline — untouched) | `11,230` L / `479,506` B | `0644` | `89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0` | Immutable |
| `test_meta_wave2.py` (Option A1 baseline — untouched) | `9,819` L / `456,103` B | `0644` | `c2742cc1e76569a321a72195411abf1c250228c099aa938a6f528b60749a720d` | Immutable |

---

## 3. Independent Verification Matrix (`$0.00` Live Spend, `0` Key Reads, `NON600=0`, `PYCACHE=0`)

| Gate | Command / Modes | Observed Result & Digest |
| :--- | :--- | :--- |
| **Live `leanchecker --fresh` Suite** | `CUDA_VISIBLE_DEVICES="" taskset -c 0-3 python3 -I -B test_meta_wave2_p2b.py` (`t01`–`t11`, `9m46s`) | **`11/11 PASS` (`RC=0`, `0 B` stderr):** `sha256:cc607fd244f1c30611a3ad42544f184baf67e2a40f54c48248a9a4e58d8f94e9`, `live_spend_usd="0.000000"`, `leanchecker_fresh_executed=true`, `repro_m1_canary_max_rows_40_wave_auto_passed=true`, `repro_m1_post_max_rows_halt_resume_passed=true`, `repro_m1_failed_and_unpassed_canary_blocked=true`, `repro_m1_post40_tamper_controls_passed=4`, `p2_1r3..3r3=true`, all `t01`–`t10` invariants intact |
| **`3x -I` `--skip-leanchecker` Parity** | `CUDA_VISIBLE_DEVICES="" taskset -c 4-7 python3 {-I -B, -I -O -B, -I -B -W error} test_meta_wave2_p2b.py --skip-leanchecker` (`17m29s`) | **`11/11 x 3` Bit-Exact PASS (`RC=0`, `0 B` stderr):** identical `sha256:46b1bb8bcc1474a69d1c859a316f6eb92c5a585e2b2d8d78a3bedc3dff07b7d5`, `live_spend_usd="0.000000"` |
| **`3x -I` Temp Dry-Run & Staged Parity** | `python3 {-I -B, -I -O -B, -I -B -W error} run_meta_wave2_p2b.py --dry-run --skip-key-stat --mode chat --max-usd 33.50 --exclude-models muse-wonder-1.0,muse-spark-1.3` | **`3/3` Bit-Exact PASS (`RC=0`, `0 B` stderr):** `sha256:f4e2901633d3f9856e5346c55ced9778ce2a91764e8dd0d11b9c76d50ca4f1f3`; `26/26` canonical staged files (`24/24` `inputs/*.jsonl` + `phase2b_manifest.json` + `SHA256SUMS`) match `staged_phase2b/` byte-for-byte (`mismatches=0`); temp tree `4` dirs `0700` / `30` files `0600` (`NON600=0`) |
| **Checksums, Overlap & Hygiene** | `sha256sum -c SHA256SUMS` + independent `17,280`-vs-`14,404` scan + `os.walk(staged_phase2b, followlinks=False)` | **PASS:** `staged/` `14/14 OK`, `staged_phase2/` `17/17 OK`, `staged_phase2b/` `25/25 OK`; `0` `custom_id` & `0` message overlap vs `14,404` prior rows (`0` intra-P2b dupes); `staged_phase2b/` `NON600=0` (`4` dirs `0700`, `29` files `0600`, `0` symlinks); `PYCACHE=0` |
| **`aletheia audit-check`** | `$HOME/.local/bin/aletheia audit-check ... --safety-scan --include-host-hygiene` | **ALL PASS:** `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, `staged_phase2b/` (`29` files), this receipt, and `AUDIT_LOG.md` tail (`0` leaks, `0` bare `assert`s, `0` CRLF, `0` symlinks, `PYCACHE=0`) |

---

## 4. Clearance Status

Live Meta API spend remains **`HELD` (`$0.00` spent)** pending final pre-spend clearance on the R3 surgical `P1-4R` + `P2-1R3..P2-3R3` closure (`0` GPU re-check needed).
