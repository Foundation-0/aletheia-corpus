# Finish PR2 Push on `Foundation-0/math0`: Unconditional Selberg Non-Integrality

`/tmp/wt_math0_selberg_nonintegrality` is ALREADY created on branch `feat/unconditional-selberg-nonintegrality` with `studies/selberg-nonintegrality/lean/SelbergNonIntegrality.lean` and `studies/selberg-nonintegrality/scripts/verify_selberg_nonintegrality.py` copied!

## Fast Execution Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/SUMMARY_SELBERG_UNCONDITIONAL.md`.
2. Run 3× R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `/tmp/wt_math0_selberg_nonintegrality/studies/selberg-nonintegrality/scripts/verify_selberg_nonintegrality.py` (all exit `0`, zero bare asserts).
3. Write `/tmp/wt_math0_selberg_nonintegrality/studies/selberg-nonintegrality/README.md` in Raz's voice (`apros`, British spelling, crisp, zero hype):
   - **100% unconditional** Lean 4.36.0 formalization (42 theorems, standard Mathlib only, zero `abc` or external conjecture dependency).
   - Exact theorem statements: `P_t(X) = 1 - tX + tX^24 - X^25 = (1-X)Q_t(X)`, `Q_t(0)=1`, `Q_t(1)=25-23t`, `Q_t(-1)=1+t`, sharp all-circle bound `-1 ≤ t ≤ 25/23`, `|t|≤1 ⇒ |z|=1`, exact integer collapse `t ∈ {-1,0,1}` to roots of unity (orders dividing 24, 25, 48), and `infinitely_many_nonintegral_prime_coeffs` on strict tails.
   - Structural contrast with Henriksson (`hexagonmath.org/2612.03876v1`) and Li & Zhang (`arXiv:2612.25674v1`).
   - Honest verification scope: Lean `4.36.0` exit `0`, module `leanchecker -v` exit `0`, `#print axioms` confined to `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/custom `axiom`/`native_decide`, Python `3× R4` PASS; local/finite-product arithmetic only (does not reprove analytic continuation or global zero construction).
4. Run leak scan: `rg -n -i '(/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-Q|KG-|AUDIT-|codex|astra|vibe|mistral|gemini|claude|aletheia-research)' /tmp/wt_math0_selberg_nonintegrality/studies/selberg-nonintegrality/` — ensure `0` matches! Verify NO `.olean`/`.lake`/`__pycache__` staged.
5. Commit, push `feat/unconditional-selberg-nonintegrality` to `origin`, open PR on `Foundation-0/math0` (`gh pr create -R Foundation-0/math0 ...` with `apros` body), remove `/tmp/wt_math0_selberg_nonintegrality` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0 worktree remove --force /tmp/wt_math0_selberg_nonintegrality`), and write `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/PR_RECEIPT_SELBERG_UNCONDITIONAL.md`.
