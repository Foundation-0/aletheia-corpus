# Polish `Foundation-0/math0#176` (`teorth_c95a`) & Staged `teorth` Branch per Blinded Referee Audit

An independent blinded pure-mathematics referee audit of `Foundation-0/math0#176` (`teorth_c95a/`, universal upper bound $C_{95} \le 24895/19996$) returned **`VERDICT_C95A_UPPER: PASS_WITH_MINOR_FIX` (`CRITICAL_GAPS_COUNT: 0`, `MINOR_FIXES_COUNT: 5`)**.

Full referee report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_blinded_audit_teorth_c95a_verdict.md`. Read it completely first!

## Your Task (Apply All 5 Minor Fixes Cleanly + Update `teorth` Staged Branch & Third-Person Scientific `body.md`)
1. Clone `Foundation-0/math0` branch `feat/teorth-c95a-record` (`PR #176`) into a clean `/tmp` workdir and apply ALL FIVE minor fixes identified in `v2_blinded_audit_teorth_c95a_verdict.md`:
   - **Fix 1 (`04-descent.md:42` vs `03-orientation.md:160`):** Align $\varepsilon \le 0.01$ and the $k$/$\tau$ phrasing so there is zero discrepancy with `03-orientation.md:160`.
   - **Fix 2 (`verify.py:146-150` vs `02-lifts.md:25`):** Upgrade the anchor coverage check from sampled hundredths to an **exact continuous interval/endpoint check** proving coverage for ALL real values (zero grid-sampling shortcut, `0` floats, exact `Fraction`/`int`!).
   - **Fix 3 (`README.md:44`):** Report exact verified check counts honestly without inflating them with grid-sampled points.
   - **Fix 4 (`verify.py:225,234`):** Make the `("long", "5")` negative-control mutation fail structurally via the actual mathematical/margin verification rather than a hard-coded parameter tuple check!
   - **Fix 5 (`README.md:5`):** Explicitly state the exact hypothesis convention matching `teorth/optimizationproblems` `constants/95a.md` and Xu (`u_i + v_i <= 1` / exact real split conventions).
2. Recompute `SHA256SUMS`, run `verify.py` under `3/3` R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, `0` core floats, `0` bare `assert`s), re-verify all `45` SMT queries in `margins.smt2` (via `z3` or exact Fourier–Motzkin oracle), and verify ALL negative controls are structurally rejected!
3. Commit and push to `Foundation-0/math0` branch `feat/teorth-c95a-record` (`PR #176`, author `Ahraz Arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By`, ZERO internal IDs/host paths/model names), verify `MERGEABLE` and `0` overlapping files with other open `math0` PRs.
4. Update the staged fork branch **`ahrazzle/optimizationproblems:95a-bound-improvement`** to point to the NEW commit SHA on `Foundation-0/math0` (`teorth_c95a`), regenerate `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_95a_pr/diff.patch`, and rewrite `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_95a_pr/body.md` in **crisp third-person scientific prose (ZERO first-person `"I"`, past tense for all completed automated checks, concise AI disclosure per `CONTRIBUTING.md`, ZERO internal IDs/host paths/model names)**!
   - **Do NOT open a PR on `teorth/optimizationproblems` directly!** Only push the updated fork branch and update `diff.patch`/`body.md`/`VERIFICATION.md` for human review!

## Required Receipts (Write Identically to BOTH Paths, `<=16` Lines)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c95a_polish_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c95a_polish_ext_receipt.txt`
Keys: `STATUS`, `MATH0_PR176_SHA`, `ALL_5_MINOR_FIXES`, `EXACT_ALL_REALS_ANCHOR_CHECK`, `STRUCTURAL_LONG5_MUTANT`, `SMT_45_UNSAT`, `R4_PARITY`, `CORE_FLOATS`, `BARE_ASSERTS`, `TEORTH_FORK_BRANCH`, `TEORTH_FORK_SHA`, `THIRD_PERSON_BODY`, `PYCACHE`, `HYGIENE`, `CLEANUP_OK`.
Clean up all `/tmp` clones via `shutil.rmtree` before exit.
