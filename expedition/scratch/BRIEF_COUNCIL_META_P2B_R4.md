# Brief: `council-meta-p2b-r4` (Final Blinded 2-Arch H4 R4 Pre-Spend Clearance — Meta Wave-2 Phase-2b)

## Mission
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` and execute the **final R4 blinded 2-architecture strict-H4 pre-spend audit** of the Meta Wave-2 Phase-2b runner (`$HOME/Projects/expedition/studies/meta-wave2-p2b/` or wherever `run_meta_wave2_p2b.py` + `test_meta_wave2_p2b.py` + `staged_phase2b/` live — check exact paths in `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_FIX_R3_RECEIPT.md`, bounded `<=80L` slice!).

## Strict Rules (`$0.00` Spend, Zero Secret Reads, Strict H4)
- **STRICT H4 (ZERO CLAUDE):** Never invoke Claude (`claude -p` or any Claude route).
- Route to **2 independent non-Claude architectures** via `scripts/ext_worker_run.py`:
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`, 0 bash)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO, `--max-wall-time 600`; fallback `devin` `swe-2-1-*` RO `--config` only if `hermes` fails).
- **ZERO LIVE API CALLS (`$0.00` spend), ZERO reads/prints of `chabi/meta.txt` or any API keys, ZERO edits to runner/tests/A1/`staged_phase2b/`!**
- Stage a single read-only snapshot under `$HOME/.cache/aletheia-snaps/meta_p2b_r4_audit/` (include `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, and manifest/summary metadata — NEVER copy `chabi/*` or `0600` raw API outputs!). Zero model/vendor/tier/CLI names inside the external-CLI prompt! Clean up snapshot completely (`SNAP_GONE=1`) before finishing.

## R4 Verification Focus
1. **Verify R3 Closure (`P1-4R` + `P2-1R3..3R3`):**
   - Inspect immutable `0600` `results_chat/{sname}_canary_receipt.jsonl` + `canary_receipt_path`/`canary_verified_sha256` binding in `phase2b_canary_gate` and `canary_passed_models`.
   - Confirm `validate_phase2b_canary_receipt` handles the exact `--phase2b-canary -> --live --max-rows 40 -> --wave-mode auto` transition cleanly (both clean completion AND `halted_ambiguous`/`incomplete`/`budget` resume), while rejecting tampered/deleted/unpassed/failed-shard receipts (`REPRO_M1` + 4 tamper controls!).
   - Confirm `P2-1R3` (`phase2b_manifest.json` required in `SHA256SUMS` & live verify), `P2-2R3` (`pre_wave_expected_plus_wave_worst_case_usd` monotone invariant), and `P2-3R3` (`1 <= acc_cnt <= vjson`) introduce ZERO regressions, race conditions, or resume/budget bugs!
2. **Host Parity Checks (Read-Only, `$0.00`):**
   - Verify `run_meta_wave2_p2b.py` (`dc28edeef0ff`), `test_meta_wave2_p2b.py` (`c20bb524c579`), A1 untouched (`89125640`, `c2742cc1`, `22b08521`), live `leanchecker --fresh` test suite (`11/11 PASS`), `3x -I` bit-exact `--skip-leanchecker` & temp dry-run (`26/26` vs `staged_phase2b/`), `0` overlap vs `14,404` prior rows (`17,280` P2b rows), `NON600=0`, `PYCACHE=0`, `aletheia audit-check PASS`.
   - Reproduce in `/tmp` any P0/P1 claimed by external auditors before reporting it!

## Deliverables & Mandatory Final Turn (`SOP-17`)
- Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R4_DEC06.md` and raw critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_R4_CRITIQUES.md`.
- Append audit entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Run `aletheia audit-check` on report & critiques (`--include-host-hygiene`).
- Verdict MUST be `CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD (P0: X | P1: Y | P2: Z)`.
- End your FINAL turn with `post_message` (`<=8L`, `<=1,500 B`, `[done]`, verdict, panel breakdown, exact P0/P1s if any, report+critiques paths + SHA-256, `SNAP_GONE=1`) + `swarm_wait` in the same turn.
