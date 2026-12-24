# Package & Open PR2 on `Foundation-0/math0`: 100% Unconditional Selberg Non-Integrality Rigidity Wall

## Mandatory First Step (SOP-24 `apros`)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` if present) BEFORE writing `README.md` or the PR body. All public prose must follow `apros`: Raz's concise, grounded research voice, British spelling where natural, zero hype or stock AI intros, honest scope accounting.

## Inputs (Already Compiled & Verified!)
- Lean 4.36.0 standalone module (ZERO `abc-lean` imports — 100% UNCONDITIONAL!):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/SelbergNonIntegrality.lean`
- Exact standalone Python verifier (zero bare `assert`s):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/verify_selberg_nonintegrality.py`
- Context / exact findings (for accurate theorem descriptions, DO NOT leak internal codes):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/SOP27_WHY_PEEL_LPI162.md`

## Execution Steps
1. Inspect `SelbergNonIntegrality.lean` (exported theorem names, key statements, exact `25/23` endpoint, cyclotomic classification at `t ∈ {-1, 0, 1}`, and verify ZERO `Theorems.*` imports, ZERO `sorry`/`admit`/`axiom`/`native_decide`, ZERO `[REDACTED_SECRET:unix_home_path]` paths or internal IDs). Also write a `<=30`-line summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/SUMMARY_SELBERG_UNCONDITIONAL.md`.
2. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`, run `git fetch origin main` and create a clean temporary worktree:
   `git worktree add -B feat/unconditional-selberg-nonintegrality /tmp/wt_math0_selberg_nonintegrality origin/main`
3. Inside `/tmp/wt_math0_selberg_nonintegrality/studies/selberg-nonintegrality/`:
   - Place `SelbergNonIntegrality.lean` under `lean/SelbergNonIntegrality.lean`.
   - Place `verify_selberg_nonintegrality.py` under `scripts/verify_selberg_nonintegrality.py`. Run 3× R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on it in the worktree and confirm all exit `0` with zero bare `assert`s.
   - Write a sharp, honest `README.md` following `apros`:
     - Emphasise up front that this result is **100% unconditional** — zero dependency on `abc`, RH, or any external conjecture, importing standard Mathlib only.
     - State the exact theorems proved in `SelbergNonIntegrality.lean` (referencing Henriksson's Selberg-class counterexample polynomial `P_t(X) = 1 - t X + t X^24 - X^25` from `hexagonmath.org/2612.03876v1`, the sharp rational upper bound `25/23`, the lower bound `-1`, the collapse of the entire continuous unit-circle interval to three isolated cyclotomic integer points `t ∈ {-1, 0, 1}`, and the non-integrality wall on Henriksson's off-line deformation locus).
     - Note the structural mirror to Li & Zhang's `GL(2)` unramified-twist converse theorem (`arXiv:2612.25674v1`): a single untwisted functional equation leaves a continuous non-integral off-line deformation corridor open, whereas enforcing integer-coefficient Euler-factor arithmetic (`P_t ∈ ℤ[X]`) or full unramified-twist families collapses that corridor.
     - State verification receipts honestly: Lean `4.36.0` elaboration exit `0`, module `leanchecker -v SelbergNonIntegrality` exit `0`, `#print axioms` confined strictly to standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`/`admit`/custom `axiom`/`native_decide`, plus exact Python `3× R4` PASS.
4. **Mandatory Leak Scan (Zero Tolerance):**
   Run `rg -n -i '(/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-Q|KG-|AUDIT-|codex|astra|vibe|mistral|gemini|claude|aletheia-research)' /tmp/wt_math0_selberg_nonintegrality/studies/selberg-nonintegrality/` and ensure `0` matches! Ensure NO `.olean`, `.lake/`, or `__pycache__` files are staged (`git status`).
5. Commit cleanly, push `feat/unconditional-selberg-nonintegrality` to `origin`, and open a PR on `Foundation-0/math0` (`gh pr create -R Foundation-0/math0 ...`) with an `apros`-compliant body (zero internal IDs, zero model names, honest scope).
6. Remove the worktree (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0 worktree remove --force /tmp/wt_math0_selberg_nonintegrality`).
7. Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/PR_RECEIPT_SELBERG_UNCONDITIONAL.md` with PR URL, branch, commit SHA, staged files + SHA-256s, 3× R4 result, and leak-scan `0` hits.
