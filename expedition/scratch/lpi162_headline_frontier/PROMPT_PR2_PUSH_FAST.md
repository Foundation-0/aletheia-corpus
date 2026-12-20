# Fast PR2 Push on `Foundation-0/math0`: Unconditional Selberg Non-Integrality (`feat/unconditional-selberg-nonintegrality`)

Worktree `/tmp/wt_math0_selberg_nonintegrality` is ALREADY created on `feat/unconditional-selberg-nonintegrality` with:
- `studies/selberg-nonintegrality/lean/SelbergNonIntegrality.lean` (ALREADY compiled with Lean 4.36.0 exit 0, `leanchecker -v` exit 0, 42 theorems `[propext, Classical.choice, Quot.sound]`, 0 sorry/admit/custom axiom/native_decide!)
- `studies/selberg-nonintegrality/scripts/verify_selberg_nonintegrality.py`

## Do NOT waste time re-reading large files or rebuilding Lean unless `.lean` has a leak hit!
1. Check `rg -n -i '(/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-Q|KG-|AUDIT-|codex|astra|vibe|mistral|gemini|claude|aletheia-research)' /tmp/wt_math0_selberg_nonintegrality/studies/selberg-nonintegrality/`. If `SelbergNonIntegrality.lean` has a comment leak, clean ONLY that comment line and verify `lean` exit 0. If `0` matches, leave `.lean` untouched!
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (fast) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/SUMMARY_SELBERG_UNCONDITIONAL.md` (12 lines).
3. Run 3× R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `studies/selberg-nonintegrality/scripts/verify_selberg_nonintegrality.py` — takes <1 second!
4. Write `studies/selberg-nonintegrality/README.md` (concise, `apros` voice, British spelling, zero hype):
   - **100% unconditional** Lean 4.36.0 formalization (42 theorems, standard Mathlib imports only, zero `abc` or external conjecture dependency).
   - State the exact theorems for Henriksson's degree-25 local polynomial `P_t(X) = 1 - tX + tX^24 - X^25 = (1-X)Q_t(X)` (`hexagonmath.org/2612.03876v1`): `Q_t(0)=1`, `Q_t(1)=25-23t`, `Q_t(-1)=1+t`, unit-circle control for `|t| ≤ 1`, sharp all-circle bound `-1 ≤ t ≤ 25/23`, exact integer collapse `t ∈ {-1, 0, 1}` to cyclotomic roots of unity (orders dividing 24, 25, 48), non-integral deformation window `1 < t ≤ 12/11`, and `infinitely_many_nonintegral_prime_coeffs` on strict tails.
   - Note the rigidity contrast with Li & Zhang's `GL(2)` unramified-twist converse theorem (`arXiv:2612.25674v1`).
   - Honest scope: local/finite-product arithmetic only (does not reprove analytic continuation or global zero construction); Lean `4.36.0` exit `0`, module `leanchecker -v` exit `0`, `#print axioms` confined to `[propext, Classical.choice, Quot.sound]`, Python `3× R4` PASS.
5. Re-run the `rg` leak scan over `studies/selberg-nonintegrality/` (`0` matches). Verify `git status` shows ONLY those 3 files (NO `.olean`/`.lake`/`__pycache__`).
6. Commit, push `feat/unconditional-selberg-nonintegrality` to `origin`, open PR on `Foundation-0/math0` (`gh pr create -R Foundation-0/math0 ...`), remove `/tmp/wt_math0_selberg_nonintegrality`, and write `<=15L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/PR_RECEIPT_SELBERG_UNCONDITIONAL.md`.
