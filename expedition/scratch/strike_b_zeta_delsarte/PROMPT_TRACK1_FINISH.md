# Track 1 Finishing Pass — Complete Dual-Kernel Check, Live `riemann` CLI Submission & `Foundation-0/math0` PR

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/`
**Already completed on disk (DO NOT redo from scratch!):**
- `SOP27_WHY_PEEL_RIEMANNZETA_RECORD.md` (`11K` — already written!)
- `live/` (`agent-guide.md`, `check-export.sh`, `compact-runtime.json`, `clean-source.log`, `clean-test.log`, `arithmetic.log`, `ajp88.lean`)
- Updated `Solution.lean` (`996K`), `FourDetectors.lean` (`9.7K`), `Arithmetic.lean` (`2.9K`), `candidate.json` (`894B`), `assemble.py`.
**Mandatory writing gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before finalizing any external prose/PR body (dual-layer `LPI-306` style, zero internal IDs, zero `/home/<user>` paths, NEVER commit `~/.riemannzeta/session.json`!).

## Exact Remaining Steps (Budget ~12 minutes total!)
1. **Inspect current state in `live/` and `Solution.lean`:** Check `live/clean-test.log` and `live/check-export.sh` to see where your previous run stopped (it said: *"The standalone arithmetic certificate passed leanchecker --fresh with exit code 0. The corrected full proof is rebuilding under the lock."*).
2. **Finish Full Dual-Kernel Verification (`flock /tmp/aletheia_lean_build.lock`):**
   - Complete building `Solution.lean`, run `leanchecker --fresh`, `nanoda`, and target-statement / `check-export.sh` checks cleanly (`exit 0`, zero `sorry`, standard axioms only).
3. **Dry-Run & Live Submission via `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann`:**
   - Check `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann record --track simple-or-double` to confirm our verified fraction strictly beats the current live record.
   - Run `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann submit Solution.lean --metadata candidate.json --track simple-or-double --dry-run` (use exact flag syntax from `live/agent-guide.md`!).
   - Once dry-run passes 100%, submit live with `--accept-license --receipt [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/submission_receipt.json`.
   - Run `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann status [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/submission_receipt.json --wait --log` (bound `--wait` to <= 3 min if server queues; capture exact job ID, status, and public URL!).
4. **Ship Clean PR to `Foundation-0/math0` (`feat/zeta-simple-or-double-record`):**
   - Create isolated worktree `/tmp/wt_math0_zeta_record` from `[REDACTED_SECRET:unix_home_path]/Projects/math0` off `origin/main` (check folder layout; DO NOT collide with other branches).
   - Add clean self-contained directory (dual-layer `README.md` + `AGENT_CONTEXT.md` in `apros` prose, `Arithmetic.lean`, `FourDetectors.lean`, `assemble.py` or `Solution.lean` per repo size hygiene, exact-$\mathbb{Q}$ Python verifiers `verify_farkas_simple_or_double.py`, `verify_marked_extension.py`, `verify_zeta_bareiss_inertia.py`, clean public copy of `SOP27_WHY_PEEL_RIEMANNZETA_RECORD.md` with zero internal IDs/host paths, and anonymized submission receipt/status).
   - Verify zero `/home/<user>` paths, zero tokens/secrets, zero internal IDs; push & open PR on `Foundation-0/math0`; remove `/tmp/wt_math0_zeta_record`.
5. **Write `SUMMARY_TRACK1_SUBMIT.md` (STRICTLY <= 28 lines!):**
   - Live record before vs after, exact fraction & gain, `riemann` CLI submission job ID / status / URL, dual-kernel (`leanchecker` + `nanoda`) receipt, key Why-Peel insight (incl. why $x^3$ weight is 0), and `Foundation-0/math0` PR URL.
