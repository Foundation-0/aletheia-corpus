# Brief: Math PR Wave — `Foundation-0/exact-obstructions` PR #2 (`char K != 2,5` + `Holder/C5 Gap`) & `Foundation-0/quotient-lp-bounds#29` Follow-Up

Working directory: `$HOME/Projects/expedition`
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY GitHub PR/README/comment prose (`0` em dashes, `0` internal IDs like `LPI-*`/`SOP-*`/`NC2b`/`Track S*`, `0` host paths, `0` model/CLI/vendor names).

## Part 1: `Foundation-0/exact-obstructions` — Merge `#1` (if ready) or Open Stacked PR `#2`
Check `gh pr view 1 --repo Foundation-0/exact-obstructions --json state,mergeable,statusCheckRollup,headRefName`. If `#1` is mergeable with green CI on our own org repo, either merge `#1` first (only if no open review blockers!) or branch cleanly from `#1`'s head and open PR `#2` with clear base/stack note.
Upgrade the Zero-Mathlib Lean 4.37.1 library (`ExactObstructions`) using the verified results from:
- `scratch/sprint_dec24/why_peel_parta_partb/SOP27_WHY_PEEL_PARTA_PARTB.md` & `verify_generalization_boundaries.py`
- `scratch/sprint_dec24/why_peel_qlp_recurrence/SOP27_WHY_PEEL_QUOTIENT_LP_RECURRENCE.md` & `verify_qlp_recurrence_boundary.py`

Required Lean 4 additions (0 Mathlib, 0 `sorry`, 0 custom axioms, `lake build` + `leanchecker --fresh` RC=0):
1. **`ExactObstructions/Chirality/Obstruction.lean`:**
   - Sharpen the field hypothesis from `[IsCharP K 0]` to `(2 : K) != 0` and `(5 : K) != 0` (using only the Frobenius subgroup `F_20 = C_5 rtimes C_4`!).
   - Prove the exact positive survival over `GF(3)` (`det(F) = 2 = -1 != 1 mod 3`) AND explicit breaking witnesses in `GF(2)` and `GF(5)` (all 120 elements collapse / sign homomorphism breaks).
   - Prove the unified algebraic identity `det(I_4 + J_4) = 5` connecting the `mod 5` collapse of `V_4 -> V_3` to the minimal `sqrt(5)` extension needed for `A_5 -> SO(4, Q)`.
2. **`ExactObstructions/Sos2Sat/Bounds.lean` (or sibling module `HolderGap.lean`):**
   - Formalize the universal Hölder `(L_1, L_2, L_inf)` + Reynolds-averaged convexity repair bound lifting spin-only bounds to continuous conic/elliptope duals.
   - Formalize the exact rank-3 `C_5` Gram matrix integrality gap (`k_SDP = 1/2 < 1`, giving `>= m/2` gap on `m` disjoint copies blind to all PSD/SOS duals).
3. Update Python oracle + planted faults + run 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts, byte-identical stdout), push branch, open PR `#2` with `apros` prose, and confirm GitHub Actions CI passes!

## Part 2: `Foundation-0/quotient-lp-bounds#29` Tightening Follow-Up
Inspect `gh pr view 29 --repo Foundation-0/quotient-lp-bounds --json headRefName,state,url` and add the verified 2-line universal Hölder `(L_1, L_inf)` + Reynolds Jensen tightening (`C_5(5/6)` `L_1: 11/96 -> 55/468 = 5 * L_inf`, `L_2^2: 121/43848 -> 605/219024`, pure-`Q` `L_inf` brackets `97.1%` (`C_4`), `96.6%` (`C_5`), `98.1%` (`K_{3,3}\M`)) plus exact Python oracle check (3-mode R4) as a clean follow-up commit to PR `#29` (or a new PR if `#29` is already merged). Confirm CI green.

## Receipt
Write a compact `<= 25L` receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/SUMMARY_MATH_PR_WAVE_2.md`.
