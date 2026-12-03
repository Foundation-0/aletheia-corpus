# Brief: wc-showcase-v21 (`Foundation-0/wc-showcase` v2.1 Sync + `wc-spec#1` R2 PASS Post)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first.

## Scope & Ownership
1. **Verify `isPrivate == true`** on `Foundation-0/wc-spec` and `Foundation-0/wc-showcase`.
2. **Post crisp 5–8 line link-only R2 PASS receipt on `Foundation-0/wc-spec#1`** (standalone `gh issue comment` per SOP-20, no wall of text):
   - Link commit `a40404c49370`, `experiments/round_04_t2_recovery/{PREREGISTRATION.md,REPORT.md,results.json,verify.py}`, and verdict: Blinded External R2 **`PASS` (`0 P0 | 0 P1 | 4 P2`)**, ALL `5/5` R1 P1 & `16/16` R1 P2 closed, `105/105 (100%)` `aletheia mutate`, `12/12` `3x -I` bit-identical, `0` findings.
   - Headline metrics: `pass@4 = 51/120 (42.5%, +7 vs R03)`, union `p@4|K=2 = 60/120 (50.0%!, +5 vs R03)`, `T2` `4x` recovery (`9/30`), `T4` `p@1` doubled (`12/30`, `K=2=15/30`), honest `G5`/`G9` disclosure (`T3` undertrained → Round 05 target `70+/120`).
3. **Update `Foundation-0/wc-showcase` to v2.1 (Data + Verification Only):**
   - Inspect `$HOME/Projects/wc-showcase/scripts/sync_metrics.py` and `index.html` (`<=120L` slices via `rg -n`).
   - Extend `scripts/sync_metrics.py` (cleanly, zero regression to existing schema!) to ingest:
     - `Foundation-0/wc-spec` Round 04 (`experiments/round_04_t2_recovery/results.json`, SHA-pinned + Blinded R2 `PASS 0|0|4` from `$HOME/Projects/expedition/verification/reports/AUDIT_WC_SPEC_R04_R2.md`).
     - The 3 overnight Blinded R2/R3 `PASS` Pure-`Init` Lean 4.36.0 studies (`$HOME/Projects/expedition/studies/{p387_bw16_had16,p387_h4_had16_lift,p388_jacobi_dft_lean}` — `58 + 102 + 90 = 250` new Pure-`Init` theorems, zero choice/sorry, `leanchecker RC=0`), updating the theorem ledger/metrics cleanly.
   - Verify `3x -I -B` bit-identical `scripts/sync_metrics.py` output (`data/metrics.json`), check `index.html` renders the new Round 04 + theorem counts cleanly in headless Chromium CDP (`0` console/page errors, `0` external CDN requests), and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-showcase" --safety-scan` (`0` findings, `0` secrets, `0` `unix_home_path` leaks).
   - Commit & push `Foundation-0/wc-showcase` (standalone `git -C "$HOME/Projects/wc-showcase" push origin main`), write concise receipt `$HOME/Projects/expedition/scratch/WC_SHOWCASE_V21_RECEIPT.md`.
4. **Hard Guardrails:** Zero model/vendor/CLI names in public/team prose if not already in repo convention; zero secret/host-path leaks; `0` edits to `wc-spec` code.

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA, issue comment URL, CDP + `3x -I` + `audit-check` receipt, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
