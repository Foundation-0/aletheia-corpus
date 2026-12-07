# Brief: halo-wave2-r15-fix

Role: Surgical R15 fix engineer closing `1 P0 + 4 P1 + 10 P2` from `AUDIT_HALO_W2_R14_DEC05.md` on `Foundation-0/wc-opti` `feat/orthtriad-qsi-gate-p441 @ e15a43e1` (`$0.00` spend, local commit ONLY — DO NOT push or run Modal yet!).

## Context
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_W2_R14_DEC05.md` (`sha256:88a73298...`) for every exact file, line number, and reproduction detail.

## Exact Fixes Required
1. **P0-1 (CRITICAL):** Fix `eval_orthtriad_wc.py:1122` (and HF uploader eval-gate validation!) so missing `to=user` (`""`) NEVER silently gets rewritten to `"[EMPTY_COMPLETION]"` -> `0%` violation / `overall_pass=True`. Add an explicit fail-closed `to_user_coverage` kill gate (both in eval report generation AND in HF uploader acceptance) so missing `to=user` completions fail honestly and cannot sneak through! Add direct unit tests reproducing the exact R14 P0 attack vector!
2. **P1-1..4 (ALL 4):**
   - `P1-1`: Fix the exact CLI flag (`--eval-report-path` mismatch in `W2-4` recipe / CLI parser) and dry-run verify EVERY exact Wave-2 command (`W2-1..W2-6`) returns `RC=0`!
   - `P1-2`: Fix `flagship1-wave2` `dr_grpo` card generation so it NEVER emits `"DAPO loss"` when `dr_grpo` is used (even without `--training-metrics-json`).
   - `P1-3`: Fix `--wc-rescore-train` so it deduplicates prompts cleanly BEFORE `2x-T2/T3` augmentation AND enforces wall-time checks inside `2180s`!
   - `P1-4`: Make `--preset` hard budget / wall-time caps non-overridable upward (fail closed if CLI override tries to exceed preset safety ceiling!).
3. **P2-1..10:** Close all non-blocking P2 polishes cleanly per `AUDIT_HALO_W2_R14_DEC05.md`.
4. **Full Verification (`$0.00` spend):**
   - Run full HALO test suite `3x` under `python3 -I -B`, `-I -O -B`, `-I -B -W error` (including new regression tests for `P0-1` & `P1-1..4`).
   - Run `check_submission_readiness.py` (`0` errors) + all Wave-2 dry-runs `RC=0`.
   - Run `audit-check --safety-scan --strict-ancestors` on all modified files + receipt (`0` leaks/secrets/host paths/bare asserts/internal IDs, `dirty=0`, `PYCACHE=0`).
5. Commit cleanly on `feat/orthtriad-qsi-gate-p441` (DO NOT push!) and write receipt to `$HOME/Projects/expedition/scratch/HALO_WAVE2_R15_CLOSURE_RECEIPT.md`.

## Constraints
- `$0.00` spend; ZERO Modal/WC/HF push calls; NEVER touch `wc-showcase#1` or copy `halo-private` files.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with new commit SHA, `1/1 P0 + 4/4 P1 + P2` status, test counts, receipt path + SHA-256) + `swarm_wait`.
