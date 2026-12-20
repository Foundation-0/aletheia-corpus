# Fix All 3 Blinded-Audit Blockers on `feat/fast-jl-boosting-lean` (`solved-conjectures`)

An independent audit of commit `987213934864f0a25e983142242ce960017d5038` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo` passed all 6 CI scripts and axioms, and flagged **3 surgical fixes** to make the PR 100% airtight:

1. **Remove all 6 `set_option` directives:**
   - Remove the `set_option` lines in `lean/Conjectures/FastJohnsonLindenstrauss/ExponentBoost.lean:5-6`, `SubmatrixWall.lean:6-7`, and `WalshOrthogonal.lean:5-6`. Verify `lake build Conjectures.FastJohnsonLindenstrauss` still compiles with **0 errors and 0 warnings**!
2. **Strengthen the 5-step impossibility wall in `ExponentBoost.lean` to match the full claim:**
   - Add the explicit tight integer-grid bound:
     `theorem five_step_grid_le_993 (A : Nat → Nat) (h0 : A 0 = 32) (hstep : ∀ n < 5, A (n + 1) < 2 * A n) : A 5 ≤ 993` (and keep `A 5 < 1024`).
   - Add the **universal arbitrary-rational ($\mathbb{Q}$) 5-step impossibility wall** (no fixed denominator!): for ANY sequences `p : Nat → Int`, `q : Nat → Nat` with `hq : ∀ n ≤ 5, 0 < q n`, `h0 : 128 * p 0 ≤ (q 0 : Int)` (i.e. $a_0 = p_0/q_0 \le 1/128$), and `hstep : ∀ n < 5, p (n + 1) * (q n : Int) < 2 * p n * (q (n + 1) : Int)` (i.e. $a_{n+1} < 2 a_n$), prove:
     `4 * p 5 < (q 5 : Int)` (i.e. $a_5 < 1/4$ for EVERY $\mathbb{Q}$-valued strict sub-doubling sequence starting at $a_0 \le 1/128$!).
     *(Proof is ~10 lines: induct or unroll $k=1..5$ showing $p_k \cdot q_0 < 2^k \cdot p_0 \cdot q_k$, using positivity of $q_n$!)*
   - Re-export both new theorems from `lean/Conjectures/FastJohnsonLindenstrauss.lean` if appropriate.
3. **Sync Documentation Precision:**
   - Update `results/fast-johnson-lindenstrauss/FORMALIZATION.md` (and `results/fast-johnson-lindenstrauss/README.md` / `HISTORY.md` if needed) so every claim matches the exact proved Lean theorems:
     - Explicitly note BOTH the universal $\mathbb{Q}$-valued strict sub-doubling 5-step wall ($a_0 \le 1/128$, $a_{n+1} < 2 a_n \implies a_5 < 1/4$) AND the exact $1/4096$-grid bound $A_5 \le 993 < 1024$.
     - Explicitly state that `SubmatrixWall.lean` verifies the exact finite integer Cauchy–Schwarz and submatrix algebraic certificates (and does not formalize normalized real operator norms).

## Verification & Clean Commit
- Amend commit on `feat/fast-jl-boosting-lean` (keep author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, zero `Co-Authored-By`).
- Run `PATH="$HOME/.elan/bin:$PATH" lake build Conjectures.FastJohnsonLindenstrauss` inside `lean/` (targeted, 0 errors, 0 warnings).
- Run `#print axioms` on the new theorems + check `rg -n 'sorry|admit|axiom |native_decide|set_option|unsafe|extern' lean/Conjectures/FastJohnsonLindenstrauss*` (`RG_EXIT=1`!).
- Re-run all repo CI scripts (`check_readme_verification.py`, `check_lean_docs.py` using `/tmp/sc-venv/bin/python3` if present, `check_github_math.py --changed-since origin/main` with `/tmp/pandoc-3.6.4/bin` in `PATH`, `test_build_site.py`, `build_site.py`, `check_site.py`, `results/fast-johnson-lindenstrauss/check.py`).
- Verify `git status --short --untracked-files=all` is clean (zero untracked files inside `repo/`). Do NOT push yet!
- Write a `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_FASTJL_FIXES.md` with new SHA, theorem count, `RG_EXIT=1`, `lake build` result, and all CI script exit codes.
