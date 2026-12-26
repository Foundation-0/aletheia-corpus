ALETHEIA-SCOPE: pure-math

# Polish Task: Apply 5 Minor Blinded-Referee Improvements to `Foundation-0/math0#179` (`teorth_c90a/`) & Stage Clean `C90a` Fork Branch

## Context
An independent pure-mathematics referee audited `Foundation-0/math0#179` (`branch: feat/teorth-c90a-record`, commit `d006272a5a223827eb1aa48d8cd61fdc72451aab`, `teorth_c90a/`) and returned:
- `VERDICT_C90A: PASS_WITH_MINOR_FIX` (`CRITICAL_GAPS_COUNT: 0`, `MINOR_FIXES_COUNT: 5`).
- Read the full referee report at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_blinded_audit_teorth_c90a_verdict.md`.

## Tasks
1. Clone `Foundation-0/math0` (`branch: feat/teorth-c90a-record`) into a temporary directory (remember to delete the temporary directory via `shutil.rmtree` when done!).
2. Apply ALL 5 minor referee improvements cleanly in `teorth_c90a/`:
   - Fix #1: Explicitly verify/justify the `L_tail_hi` vs cubic majorant check in `PROOF.md`, `check.py`, and `oracle.py` (exact rational/integer check, zero floats).
   - Fix #2: Tighten the assertions in `check.py`, `oracle.py`, `perturb_oracle.py`, and `smooth_oracle.py` so they enforce the exact numerical bounds stated in `PROOF.md` (not looser thresholds).
   - Fix #3: Expand the compressed directional-convexity / branch-comparison argument in `PROOF.md` (`L135-143`) so every step is self-contained.
   - Fix #4: State explicitly in `PROOF.md` (`L79, L90`) why Sonny's `G` term contributes identically zero for $n > N_{\lim}$, making non-overlap self-contained.
   - Fix #5: Add the explicit prime-block-size check (`664579 - 168`) in `tilt.py` matching `tilt_oracle.py`.
3. Recompute `SHA256SUMS`, re-run `check.py`, `oracle.py`, `controls.py` across ALL 3 R4 isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming `0` floats in core arithmetic, `0` bare `assert`s, `PYCACHE=0`, and identical stdout across all 3 modes.
4. Commit with `Author: Ahraz Arifuddin <shahid@askaconsult.com>` (ZERO AI vendor names, ZERO `Co-Authored-By`, ZERO internal IDs/host paths) and push cleanly (non-force fast-forward push!) to `Foundation-0/math0:feat/teorth-c90a-record`.
5. Update `ahrazzle/optimizationproblems:90a-bound-improvement` (non-force fast-forward commit!) ONLY to update the pinned `Foundation-0/math0` commit SHA in `constants/90a.md` and `progress.md` to the new HEAD SHA of `feat/teorth-c90a-record`, and verify `python3 -B scripts/check_pages.py` matches `main`.
6. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_90a_pr/{diff.patch,body.md,VERIFICATION.md}` to reference the new pinned `math0` SHA. Ensure `body.md` is crisp third-person scientific prose (ZERO first-person `"I"`, past tense for all completed checks, concise `"AI assisted..."` disclosure, ZERO redundant `"The asterisk stays..."` line, and do NOT open the upstream `teorth/optimizationproblems` PR yet — stage for PI 3rd-party PR sign-off!).
7. Clean up all temporary clones (`shutil.rmtree`) and write a `<=18`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c90a_polish_receipt.txt`:
   - `STATUS=COMPLETE_PENDING_HUMAN_REVIEW`
   - `MATH0_PR179_SHA=<new sha>`
   - `ALL_5_MINOR_FIXES=5/5`
   - `R4_PARITY=3/3`
   - `NEGATIVE_CONTROLS=<K/K>`
   - `CORE_FLOATS=0`
   - `BARE_ASSERTS=0`
   - `TEORTH_FORK_BRANCH=ahrazzle/optimizationproblems:90a-bound-improvement`
   - `TEORTH_FORK_SHA=<new sha>`
   - `THIRD_PERSON_BODY=PASS`
   - `PYCACHE=0`
   - `CLEANUP_OK=YES`
