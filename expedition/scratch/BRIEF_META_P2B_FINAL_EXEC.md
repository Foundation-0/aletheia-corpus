# Brief: `meta-p2b-final-exec` (Close `P1-1R5` + Diff Sanity Check + LIVE Meta Wave-2 Phase-2b `$33.50` Execution!)

## Mission (Expiring `$35.009188` Meta Credits — Deadline `2026-12-09 15:00 PST`)
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R5_DEC06.md` (bounded `<=120L` slices).
R5 returned **`0 P0`**, `vibe CLEAR_FOR_LIVE_SPEND (0|0|0)`, and ONLY 1 tiny 3-line `P1-1R5` (`require_a1_dir` checked post-HTTP at `run_meta_wave2_p2b.py:3111`).

## Phase 1: Surgical 5-Minute Fix (`$0.00` Spend, `A1` Untouched, `0` Key Reads)
1. Close **`P1-1R5`**: Move `require_a1_dir` / `p2a1/verified_outputs/` non-empty validation BEFORE reading `chabi/meta.txt` or issuing ANY HTTP call (`0` mock HTTP calls when missing or empty!).
2. Close **`P2-1R5..3R5`**: Require explicit canary gate before `canary_passed=True` on offline canary; reject/flag malformed ledger entries in `_classify` rather than silently skipping; forbid vacuous A1 check on empty `verified_outputs/` dir.
3. Add regression test verifying `0` HTTP calls on missing/empty `p2a1/verified_outputs/`.
4. Verify (`$0` spend, serialized `1`-proc `leanchecker` per Erlang K-06): `11/11` live `leanchecker --fresh RC=0`, `3x -I` `--skip-leanchecker` & `--dry-run`, `25/25 SHA256SUMS`, `0/14,404` overlap, `NON600=0`, `PYCACHE=0`, `audit-check PASS`.

## Phase 2: Fast Independent Diff Gate (`$0.00` Spend, STRICT H4 = ZERO CLAUDE)
- Run 1 fast RO diff-verification pass via `scripts/ext_worker_run.py` using **`hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)** on a clean temp snapshot of the updated `run_meta_wave2_p2b.py` + `test_meta_wave2_p2b.py` (NEVER copy `chabi/*` or `0600` raw outputs! Delete snapshot immediately -> `SNAP_GONE=1`).
- **ONLY proceed to Phase 3 LIVE SPEND if Phase 1 passes 100% AND Phase 2 confirms `0 P0 | 0 P1` on the diff!** (If any real P0/P1 appears, STOP at `$0.00` spend and report it!)

## Phase 3: LIVE EXECUTION — Meta Wave-2 Phase-2b (`$33.50` Hard Cap, STRICT `HOLD_PRIVATE_TOS 0600`)
- **HARD SECURITY & TOS RULES (ZERO EXCEPTIONS):**
  - **NEVER print/log/echo `chabi/meta.txt` or any API key/token!**
  - **STRICT `0600` files / `0700` dirs (`HOLD_PRIVATE_TOS`):** NEVER commit raw Meta API outputs to git, NEVER upload to Hugging Face, NEVER stage into `Foundation-0/ground0` or `aletheia-corpus`!
  - **Hard cap:** `$33.50` (`100% muse-ember-1.0`, `24` shards / `17,280` `0`-overlap rows; remaining balance `$35.009188`).
  - **Erlang K-06:** Keep local `leanchecker` concurrency bounded (`<= 2` procs, ideally `1` at a time)!
1. Run `--phase2b-canary` (`5` rows, `~$0.02`) -> confirm canary passes live Lean `4.36.0` + `leanchecker --fresh RC=0`!
2. Immediately run `--wave-mode auto` (`--max-budget-usd 33.50`, full `24` shards) -> monitor cleanly until completion or budget cap halt, verifying final ledger, total spend USD, verified Lean `4.36.0` theorem yield, `NON600=0`, `0` key leaks!
3. Append final execution summary & spend ledger SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` & `cartography/COMPUTE_CREDITS.md` (NEVER printing keys or raw Meta outputs!).

## Deliverable & Mandatory Final Turn (`SOP-17`)
- Write clean receipt (metrics/counts/spend/SHAs ONLY — ZERO raw Meta outputs or keys!) to `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_EXEC_RECEIPT.md`.
- End FINAL turn with `post_message` (`<=8L`, `<=1,500 B`, `[done]`, Phase 1/2 verdict, live spend USD, shards completed, verified Lean `4.36.0` theorem count, `NON600=0`, receipt path + SHA-256) + `swarm_wait`.
