# Build & Ship New Standalone Pure-Math Repo: `Foundation-0/exact-obstructions` (Zero-Mathlib Lean 4.37.1 + Exact-Q Oracles, LPI-321)

You are building and shipping a **brand-new, unified, pure-mathematics repository** **`Foundation-0/exact-obstructions`** (Zero-Mathlib Lean `4.37.1`, `warningAsError = true`, std-3 axioms only, Apache-2.0 license) combining our three proven exact algebraic obstruction pillars into one clean, self-contained library:
1. **`ExactObstructions.ExactMatrix`** (shared exact rational matrix algebra)
2. **`ExactObstructions.SchurEig`** (Continuous Answer-Directed Schur-EIG `SEIG-1..5`, Woodbury-Schur determinant product rule, two-sensor exact forms — already proven in `Foundation-0/math0` branch `feat/schur-eig-and-s5-chirality-lean4` @ `1cbf63bc`)
3. **`ExactObstructions.Chirality`** (Universal `S_5 -> SL_4(K)` over any characteristic-0 field `K` kills `A_5`, no orthogonality assumed + exact rational `I + J` rotations — already proven in `Foundation-0/math0` @ `1cbf63bc`)
4. **`ExactObstructions.Sos2Sat` (BRAND-NEW ZERO-MATHLIB LEAN 4.37.1 FORMALIZATION!):**
   Formalize the brand-new exact-`Q` SOS-2SAT Frustration & Sharpness Theorem verified in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/SOP27_WHY_PEEL_STRIKE3B.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/verify_sos_2sat_bridge.py`

## Exact Theorems to Prove in `ExactObstructions.Sos2Sat` (Zero Mathlib, Lean 4.37.1)
Read `SOP27_WHY_PEEL_STRIKE3B.md` and `verify_sos_2sat_bridge.py` thoroughly first, then formalize cleanly over exact `Rat` / `Int` (no `Real`, no `sorry`, no `native_decide`, std-3 axioms only):
1. **Algebraic SOS-2SAT UNSAT & Violation Lower Bound (General `n`):**
   - For any signed graph `(V, E^+, E^-)` encoding 2-SAT frustration (`I + H`) and any PSD dual witness `Z = B^T B` (sum of rank-1 squares):
     - If `<Z, I + H> < 0`, then NO assignment `x in {-1, +1}^n` satisfies all clauses (exact algebraic UNSAT certificate).
     - **Frobenius Quadratic Lower Bound:** `8 * k* * ||Z_off||_F^2 >= (-<Z, I + H>)^2` (where `k*` is the minimum number of violated signed edges over all `x in {-1, +1}^n` and `Z_off` is the off-diagonal part of `Z`).
     - **`L_inf` Linear Refinement:** `4 * k* * max_{e} |Z_e| >= -<Z, I + H>` (general proof for arbitrary `n`!).
2. **Strict `< 8` Finite-Graph Obstruction Theorem:**
   - Prove that on EVERY finite graph with `<Z, I + H> < 0` and `Z >= 0`, the ratio `(-<Z, I + H>)^2 / (k* * ||Z_off||_F^2)` is **STRICTLY LESS THAN `8`** (because Cauchy-Schwarz equality forces `Z * 1 = 0` and `Z_{E+} = 0`, implying `sum_{e in E-} Z_e <= 0`, contradiction!).
3. **Asymptotic Sharpness (`sup = 8`) via Book-of-`T`-Triangles `B_T` (`T >= 2`):**
   - Formalize the infinite family `B_T` (for EVERY integer `T >= 2`!) with explicit PSD Gram witness `Z(T)` proving:
     - `k*(B_T) = 1` (single violated edge achieves `1` and odd triangles prevent `0`),
     - Exact rational identity: `(-<Z(T), I + H(B_T)>)^2 / (k*(B_T) * ||Z_off(T)||_F^2) = 8 * T / (T + 8)` for ALL `T >= 2`,
     - Corollary: for every rational `C < 8`, there exists `T >= 2` with `8 * T / (T + 8) > C`, proving **`sup = 8`** is asymptotically sharp (refuting every constant `C < 8`)!
4. **Exact Equality Certificates for the `L_inf` Bound + Transferred `quotient-lp-bounds#29` Duals:**
   - Prove exact `L_inf` equality (`4 * k* * M = -<Z, I + H>`) on `K_6` (`k* = 6`), `K_8` (`k* = 12`), `D5_K33M` (`k* = 3`), and every `B_T` (`T >= 2`, `k* = 1`), plus verified UNSAT transfers on `C_4`, `C_5`, and `K_{3,3} \ M` (`r = 3/5`)!

## Repo Engineering, Verification & Hygiene Rules
- **100% Pure Math / Lean 4.37.1 & Stdlib Exact-`Q` Python (ZERO ML/RL/weights).**
- **SOP-14 Repo Creation Guard:** Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/repo_rate_limit_guard.py"` first, check `gh repo view Foundation-0/exact-obstructions`, create public repo `Foundation-0/exact-obstructions` (`gh repo create Foundation-0/exact-obstructions --public --description "Exact rational and zero-Mathlib Lean 4.37.1 algebraic obstructions: Schur-EIG, S5 chirality over SL4(K), and sharp SOS-2SAT frustration bounds."`) if absent, bootstrap `main` cleanly with `LICENSE` (Apache-2.0), and open a clean feature PR `feat/exact-obstructions-v1` targeting `main` (SOP-11b). Check `code-scanning/default-setup` before adding workflows.
- Work strictly inside `/tmp/exact_obstructions_build` (copying/adapting the verified `ExactMatrix`, `SchurEig`, `S5Chirality` files cleanly from `git clone -b feat/schur-eig-and-s5-chirality-lean4 https://github.com/Foundation-0/math0.git /tmp/src_math0_323`, and cleanly deleting `/tmp/src_math0_323`, `/tmp/exact_obstructions_build`, and `/tmp/replay_exact_obstructions` after verifying fresh clone replay!).
- **Verification Gates (ALL MANDATORY on fresh GitHub clone of PR branch):**
  - `lake build --wfail` (`warningAsError = true`, RC=0, Lean `4.37.1`, ZERO Mathlib).
  - `Audit.lean` confirming std-3 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`; `0 sorry`, `0 native_decide`).
  - `$HOME/.local/bin/leanchecker --fresh` RC=0 on **ALL FOUR** libraries (`ExactMatrix`, `SchurEig`, `Chirality`, `Sos2Sat`).
  - Exact-`Q` zero-float Python oracles under `oracles/` (`verify_schur_eig.py`, `verify_chirality.py`, `verify_sos_2sat_bridge.py`) passing identically across all 3 R4 modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), `0` bare asserts, `0` `__pycache__`.
  - **Planted Faults:** `>=48` total planted faults ALL rejected (including `>=10` new Lean + Python faults on `Sos2Sat`: non-PSD `Z`, satisfiable `H`, false constant `C < 8`, wrong `B_T` formula, etc.).
  - **GitHub Actions CI (`ci.yml`)** running Lean build + 3-mode R4 Python oracles.
  - **`apros` Gate:** Audit `README.md` and the published PR body using `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`apros` checker `0` failures, `0` em dashes, `0` internal IDs like `Strike *`/`LPI-*`/`SOP-*`/`SEIG` undefined jargon, `0` `/home/<user>` paths, `0` model/CLI/vendor names, clear attribution to classical prior work + cross-link to `Foundation-0/math0#323` and `Foundation-0/quotient-lp-bounds#29`).

## Deliverable Receipt
Write a concise `<=35`-line receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_EXACT_OBSTRUCTIONS_REPO_PR.md`
with: repo URL, PR URL, commit SHA, exact theorem count breakdown across all 4 libraries, `leanchecker --fresh` results, oracle & planted-fault counts, fresh-clone replay timing, CI status, and `apros` audit result.
