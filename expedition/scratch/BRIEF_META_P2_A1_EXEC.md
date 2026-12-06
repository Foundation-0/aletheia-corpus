# Brief: Meta Wave-2 Phase-2 Option A1 Live 15-Shard Harvest (`spark` + `ember`, `8,710` Pending Rows) + `$0` Offline `leanchecker --fresh` Verification (`meta-p2-a1-exec`)

## Mission (Blinded R3 CLEARED `0 P0 | 0 P1` in `AUDIT_META_WAVE2_P2_R3_DEC05.md`)
Execute the live Meta Wave-2 Phase-2 Option A1 harvest in `$HOME/Projects/expedition/scratch/meta_wave2_synth/` using the audited `run_meta_wave2.py` (`sha256:89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0`) with **`--exclude-models muse-wonder-1.0`** across the `15` canary-passed `muse-spark-1.3` (`720` rows) and `muse-ember-1.0` (`8,000` rows) shards (`8,710` pending rows resuming `10` canary rows at `$0`), followed by the `$0` offline Pure-`Init` Lean `4.36.0` + **`leanchecker --fresh`** verification pass!

## Hard Safety, Legal & Spend Guardrails (ZERO EXCEPTIONS)
1. **Hash Lock Pre-Flight:** Before making ANY API call, verify `run_meta_wave2.py` `sha256 == 89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0`, `staged/` untouched (`b8292476`, `df27436d`), and `staged_phase2/state.json` starts at `5d053dbc` (`0600`). Do NOT edit `run_meta_wave2.py`!
2. **Budget Cap & Zero `wonder` Billing:**
   - Pre-flight balance: **`$62.168556`** remaining (expires `2026-12-09 15:00 PST`).
   - Hard cap: **`$58.00` total Phase-2 spend** (`$0.684125` already sunk + `<= $45.491588` worst-case pending = `<= $46.175714 <= $58.00`).
   - **`muse-wonder-1.0` MUST receive `0` new API calls (`$0.00`).**
3. **NEVER Read or Print Keys:** NEVER read, `cat`, `echo`, or log `$HOME/Projects/chabi/meta.txt` or API keys. Pass only via `run_meta_wave2.py`'s audited key-file mechanism / env.
4. **STRICT `HOLD_PRIVATE_TOS`:** `dev.meta.ai` ToS §10.1(ix)/(v) prohibits public HF dumps of raw Meta API outputs. Keep ALL raw Meta responses strictly local inside `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged_phase2/` with **`chmod 600` (`0600`)** permissions. **ZERO Hugging Face uploads. ZERO git commits of raw outputs.**
5. **Strict `H4` (0-Claude) & Bounded Host RAM:** Do NOT invoke Claude. Run offline `leanchecker --fresh` verification with bounded concurrency (e.g., `<= 4` parallel jobs) so local RAM stays well below `4 GiB` while sibling Lean workers run.

## Execution Steps
1. **Inspect Exact Audited Invocation:**
   - Read bounded `<=120L` slices of `$HOME/Projects/expedition/scratch/META_WAVE2_P2_R3_A1_RECEIPT.md` and `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R3_DEC05.md` to confirm the exact audited CLI flags (`--stage-dir staged_phase2`, `--exclude-models muse-wonder-1.0`, exact mode `batch` or `chat` as audited in R3, exact budget-cap flag).
   - Run one fast `$0` `--dry-run` against `staged_phase2` (read-only) first to confirm `15` active shards, `8,710` pending rows, `0` `wonder` rows, and `$46.175714 <= $58.00`!
2. **Execute Live Option A1 Harvest:**
   - Launch the audited `run_meta_wave2.py` command cleanly (use long `NotificationTimeoutSeconds`, never poll in a tight loop!).
   - If the Meta Batch API (or Chat API) hits transient 429/5xx/timeout on a shard, rely on `run_meta_wave2.py`'s built-in resume/retry — NEVER duplicate already-completed rows (`state.json` tracks row-level completion!).
   - Confirm `0` `muse-wonder-1.0` requests were made and record exact actual USD spent per model (`muse-spark-1.3`, `muse-ember-1.0`), exact total spent, and exact remaining Meta balance (`$62.168556 - actual_new_spend`).
3. **Run `$0` Offline Lean `4.36.0` + `leanchecker --fresh` Verification Pass:**
   - Run `run_meta_wave2.py`'s audited offline verification mode (`--exclude-models muse-wonder-1.0`) over the harvested `staged_phase2` results (`<= 4` parallel workers) to verify every candidate theorem with `lean` `4.36.0` + `#print axioms` firewall + **`leanchecker --fresh`**!
   - Compute exact honest Law-4 yield table per family (`muse-spark-1.3`, `muse-ember-1.0`):
     - Rows completed / JSON valid / truncated / failed
     - Exact `leanchecker --fresh` verified files & **unique verified Pure-`Init` Lean `4.36.0` theorems**
     - Exact actual USD spent & **`verified_thms / USD`**!
4. **Hygiene, Permissions & Receipt:**
   - Enforce `chmod 600` on all raw results/state files in `staged_phase2/`.
   - Confirm Phase-1 `staged/` (`b8292476`, `df27436d`) untouched, `PYCACHE=0`, `0` secrets/host-path leaks, `0` HF uploads.
   - Write receipt: `$HOME/Projects/expedition/scratch/META_WAVE2_P2_A1_LIVE_RECEIPT.md` (`audit-check --safety-scan` PASS).
   - Tail-append concise verified summary to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## Exit (SOP-17, SOP-20)
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, exact actual spend + remaining Meta balance, per-family `spark`/`ember` completed rows + `leanchecker --fresh` verified theorem counts + `thms/USD`, `HOLD_PRIVATE_TOS 0600` & `0` HF confirm, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
