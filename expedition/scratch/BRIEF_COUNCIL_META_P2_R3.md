# Brief: Blinded 2-Arch H4 Pre-Spend R3 Audit — Meta Wave-2 Phase-2 Option A1 (`council-meta-p2-r3`)

## Mission
Run a fast, fail-closed, **2-architecture independent blinded external-CLI pre-spend audit** (`SOP-11`, strict **H4 0-Claude**, `$0.00` Meta API spend, **NEVER read/print `chabi/meta.txt`**) of the Option A1 `--exclude-models muse-wonder-1.0` patch in `$HOME/Projects/expedition/scratch/meta_wave2_synth/` prior to dispatching the 15-shard live `spark` + `ember` harvest (`8,710` pending rows, `$45.49` worst-case cap).

## Targets & Expected Pre-Audit Hashes
- `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` (`sha256:89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0`)
- `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` (`sha256:c2742cc1e76569a321a72195411abf1c250228c099aa938a6f528b60749a720d`)
- Receipt context (read bounded `<=120L` slices): `$HOME/Projects/expedition/scratch/META_WAVE2_P2_R3_A1_RECEIPT.md` (`ea481a01...`)
- Untouched dirs (verify hashes UNCHANGED, NEVER mutate live `staged/` or `staged_phase2/`!):
  - `staged/` (`14/14` `b8292476`, `state.json` `0600` `df27436d`)
  - `staged_phase2/` (`17/17` `d67b7678`, `state.json` `0600` `5d053dbc`)

## Audit Protocol (SOP-11, SOP-20, Strict H4 0-Claude)
1. **Clean Snapshot (`$HOME/.cache/aletheia-snaps/meta_p2_r3_audit/`):**
   - Stage read-only snapshot (`chmod -R a-w` before invoking CLIs, `chmod -R u+w && rm -rf` + `rmdir` before posting final verdict!) containing ONLY `run_meta_wave2.py`, `test_meta_wave2.py`, and the exact R2->R3 unified diff / manifest summary (0 keys, 0 `chabi/`, 0 `.pyc`).
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external reviewer prompts!
2. **2-Architecture Independent External-CLI Panel via `scripts/ext_worker_run.py` (H4 0-Claude):**
   - Reviewer 1: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Reviewer 2: **`opencode-go`** (`glm-5.3`, 20x ZDR flat) OR **`hermes`** (`deepseek-v4.1-flash-1017`, fallback if needed)
   - Ask each reviewer to adversarially check ONLY real P0/P1/P2 defects in:
     - `--exclude-models muse-wonder-1.0` filtering across `chat`, `batch`, `dry-run`, `offline`, `ERR_UNKNOWN_EXCLUDE_MODEL`, `ERR_NO_ACTIVE_SHARDS`
     - Dynamic active-model canary gating (confirming `ember` and `spark` canary `passed=True` in `staged_phase2/state.json` are respected AND no un-canaried model can slip through, AND `wonder` cannot be accidentally billed!)
     - `verify_staged_sha256sums`, R2 P2-1/2/3/4/6 closures (`input_sha256`, batch `spec.count` floor, `_aux*` + `x-x=0/Nat.zero`, HTTP 408 tombstone, dynamic summary)
     - Resume safety (`8,710` pending rows from `staged_phase2/state.json`, `$0.684125` sunk accounted cleanly against budget cap, `0600` permissions, `HOLD_PRIVATE_TOS`, `0` HF upload)
     - Test rigor (no tautologies, no bare `assert`s, domain-valid R5 adversarial controls).
3. **Independent Local Verification (`$0` API Spend):**
   - Verify `3x python3 -I -B`, `-I -O -B`, `-I -B -W error` on `test_meta_wave2.py` (plus live `--dry-run --exclude-models muse-wonder-1.0` against a temp clone of `staged_phase2` — confirm `15` active shards, `8,710` pending, `0` `wonder` rows, `<= $46.18` total worst-case!).
   - Verify `audit-check --safety-scan --strict-ancestors` PASS, `staged/` & `staged_phase2/` untouched, `PYCACHE=0`, `SNAP_GONE=1`.
4. **Verdict & Artifacts:**
   - Adjudicate every reviewer finding honestly (Law 3/4). Emit **`CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: N)`** ONLY if `P0 == 0` and `P1 == 0`; otherwise emit **`HOLD`** with minimal fix list.
   - Write report: `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R3_DEC05.md`
   - Write raw critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2_R3_CRITIQUES.md`
   - Tail-append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## Hygiene & Exit (SOP-17, SOP-20)
- Keep context `<250K` (`rg -n`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`). Delete snapshot cleanly (`SNAP_GONE=1`).
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdict `CLEAR_FOR_LIVE_SPEND` or `HOLD`, P0/P1/P2 counts, reviewer statuses, report path + `sha256`, `SNAP_GONE=1`) + `swarm_wait(since=<head>, mentions_only=True)`.
