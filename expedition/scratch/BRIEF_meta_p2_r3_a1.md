# Brief: `meta-p2-r3-a1` — Surgical R3 Micro-Patch (Option A1: Drop Failing `muse-wonder-1.0`, Dispatch 15 Canary-Passed `spark` + `ember` Shards, `$0.00` Spend)

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/Projects/expedition/scratch/META_WAVE2_P2_LIVE_EXEC_RECEIPT.md` (`sha256:25d3cdf8...`) first. Work strictly in `$HOME/Projects/expedition/scratch/meta_wave2_synth/`.

## Context (Why the R2 Canary Gate Just Saved ~$9.67!)
Live canary (`$0.684125 <= $1.00`, `$62.168556` remaining expiring `2026-12-09 15:00 PST`) proved:
- **`muse-ember-1.0` (`low @ 6144`):** **PASS** (`5/5` JSON, `0/5` trunc, `40%` `leanchecker --fresh`, `8` thms, **`921 thms/USD`**) — already recorded `passed=True` in `staged_phase2/state.json`.
- **`muse-spark-1.3` (`low @ 6144`):** **PASS** (`5/5` JSON, `0/5` trunc, `40%` `leanchecker --fresh`, `6` thms, **`65.4 thms/USD`**) — already recorded `passed=True` in `staged_phase2/state.json`.
- **`muse-wonder-1.0` (`low @ 6144`):** **FAIL** (`2/5` JSON, `3/5` trunc, `0/5` `leanchecker --fresh`, `$0.583700`) — halted fail-closed!

## Absolute Constraints
- **`$0.00` live spend.** ZERO HTTP calls to Meta API! NEVER read, cat, print, or echo `$HOME/Documents/aletheia/setup/chabi/meta.txt`!
- **Phase-1 & Canary State Immutability:**
  - NEVER touch Phase-1 `staged/SHA256SUMS` (`b8292476...`) or `staged/state.json` (`df27436d...`)!
  - NEVER delete or corrupt `staged_phase2/state.json` (`0600`, `5d053dbc...`) or `staged_phase2/results_chat/*` (the 10 passing `ember`+`spark` canary rows are ALREADY paid & verified and must resume at `$0.00`!).
  - NEVER weaken the fail-closed canary gate! Every dispatched model MUST have `passed=True` in `canary_passed_models` AND any excluded model (`muse-wonder-1.0` / `track_b_p2_wonder_frontier`) MUST be provably blocked from dispatch (`0` rows dispatched, `$0.00` reserved/billed).
- **STRICT `HOLD_PRIVATE_TOS`:** `0` HF uploads, `0600` preserved on all private state/results, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`.

## Required Surgical Patch (R3 Option A1)
1. **Clean `--exclude-models` (or `--exclude-shards`) Option in `run_meta_wave2.py`:**
   - Support excluding `muse-wonder-1.0` (e.g., `--exclude-models muse-wonder-1.0`) across BOTH `--mode chat` and `--mode batch` (and `--dry-run` / `--verify-offline`) so that:
     - `track_b_p2_wonder_frontier` (`80` rows, `$10.255952` wc) is cleanly skipped without touching the `15` already-staged `spark` (`720` rows, `$20.001956` wc) + `ember` (`8,000` rows, `$25.644493` wc) JSONL files (`total = 8,720 rows`, **`$45.646449` worst-case**, resuming the `10` passing canary rows -> `8,710` new rows!).
     - Required canary models dynamically equal `active_models_to_dispatch` (so when `muse-wonder-1.0` is excluded, `active_models == {"muse-ember-1.0", "muse-spark-1.3"}`, BOTH of which are ALREADY `passed=True` in `staged_phase2/state.json`!).
     - Fail-closed guards:
       - Reject empty active shard set (`ERR_NO_ACTIVE_SHARDS`) or unknown excluded model names (`ERR_UNKNOWN_EXCLUDE_MODEL`).
       - Still fail-closed (`ERR_CANARY_REQUIRED`) if ANY active non-excluded model lacks `passed=True` in `state.json`!
       - Still verify `staged_phase2/SHA256SUMS` for all active shards (`15/15` active + `17/17` staged integrity intact!).
       - Verify worst-case cost accounting uses exact `Fraction` over ONLY the active non-excluded shards (`$45.646449 <= $46.00 <= $58.00 <= $62.168556` remaining!).
2. **Opportunistic Zero-Risk R2 P2 Hardening (where clean & small):**
   - Check the 6 non-blocking R2 P2s from `AUDIT_META_WAVE2_P2_R2_DEC05.md` (`HTTP 408` tombstone alongside `5xx`, `_aux*` triviality check if clean) ONLY if surgical and zero-risk to existing `39/39` tests and existing `staged_phase2/state.json` schema!
3. **Non-Vacuous R3 Regression Tests & Verification:**
   - Add dedicated tests in `test_meta_wave2.py` proving:
     - `--exclude-models muse-wonder-1.0` dispatches `0` wonder rows, passes canary check when `{ember, spark}` passed (even though `wonder` failed!), and still FAILS closed if `spark` or `ember` lacks `passed=True`!
     - Unknown `--exclude-models foo` and excluding all models fail closed!
     - Exact `Fraction` budget over active 15 shards == `$45.646449` (or exact staged sum) and `--dry-run --phase2 --exclude-models muse-wonder-1.0` reproduces bit-exact across `3x -I -B`!
   - Run full `test_meta_wave2.py` across `3x -I -B`, `-I -O -B`, `-I -B -W error` (`0 B` stderr, `PYCACHE=0`) + live-`leanchecker` tests + `audit-check --safety-scan`.
   - Confirm `staged/SHA256SUMS` (`14/14`), `staged/state.json` (`df27436d`), `staged_phase2/SHA256SUMS` (`17/17`), and `staged_phase2/state.json` (`5d053dbc`, `0600`) are 100% UNTOUCHED!

## Deliverables
1. Write `$HOME/Projects/expedition/scratch/META_WAVE2_P2_R3_A1_RECEIPT.md` with exact SHAs of `run_meta_wave2.py` and `test_meta_wave2.py`, exact test counts, exact active-15-shard budget (`Fraction`), exact dry-run output, and exact post-audit live dispatch + offline `leanchecker --fresh` commands.
2. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` with SHAs, test counts, active shard/cost summary, receipt path + SHA-256, and call `swarm_wait`.
