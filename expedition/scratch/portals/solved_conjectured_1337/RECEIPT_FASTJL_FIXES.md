# Receipt: FastJL Audit Fixes

- **New SHA:** `5b4563d39f1938839d44b79bfbc80c0679dbee07` (amended from `98721393`)
- **Branch:** `feat/fast-jl-boosting-lean`
- **Author/Committer:** Ahraz Arifuddin <ahraz.arifuddin@gmail.com> (zero Co-Authored-By)
- **Theorem count:** 117 (38 ExponentBoost + 16 SubmatrixWall + 63 WalshOrthogonal)
- **New theorems:** `five_step_grid_le_993`, `five_step_rat_wall`
- **RG_EXIT:** 1 (no `sorry|admit|axiom |native_decide|set_option|unsafe|extern` matches)
- **#print axioms:** both new theorems depend only on `propext`, `Classical.choice`, `Quot.sound`
- **lake build Conjectures.FastJohnsonLindenstrauss:** success, 0 errors, 0 warnings

## CI script exit codes

| Script | Exit |
|--------|------|
| `check_readme_verification.py` | 0 |
| `check_lean_docs.py` | 0 |
| `check_github_math.py --changed-since origin/main` | 0 |
| `test_build_site.py` | 0 |
| `build_site.py` | 0 |
| `check_site.py _site` | 0 |
| `results/fast-johnson-lindenstrauss/check.py` | 0 |

## Changes made

1. Removed all 6 `set_option` lines (2 per file) from `ExponentBoost.lean`, `SubmatrixWall.lean`, `WalshOrthogonal.lean`.
2. Added `five_step_grid_le_993` (tight integer-grid bound `A 5 ≤ 993`) and `five_step_rat_wall` (universal ℚ-valued 5-step wall: `a_0 ≤ 1/128`, `a_{n+1} < 2 a_n` → `a_5 < 1/4`).
3. Synced `FORMALIZATION.md`, `README.md`, `HISTORY.md` with the new theorems and the SubmatrixWall scope clarification.
4. Fixed `extern` match in WalshOrthogonal docstring ("external" → "outside").

`git status --short --untracked-files=all`: clean (zero untracked files).
Not pushed.
