# Findings: Spherical Woodbury-Schur x Quotient-LP Audit Revisions (`#8529`)

- **Prebuilt `v4.36.0` Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) checkout paths on disk:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_d4_schureig_lean` (`lean-toolchain`: `leanprover/lean4:v4.36.0`, prebuilt `.lake/packages/mathlib/.lake/build/lib/lean`, exact HEAD `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_householder_wy_escapement_lean` (same `v4.36.0` + prebuilt `fc4f59e5` Mathlib cache)
- **Referee Fixes Applied:**
  1. `SPHERICAL_SCHUR_LP_THEOREM.md:71`: corrected `(1+\lambda\mu_1)/\tau` to `\max_i(1+\lambda\mu_i)/\tau` so the exact-deficit lower bound holds on negative `\lambda` in the domain.
  2. `SPHERICAL_SCHUR_LP_THEOREM.md:248-249`: disclosed `\lambda \ge 0` formalization scope explicitly for `block_chain`, `block_fischer`, and `resolvent_trace`.
  3. `verify_theorem_oracle.py:893-916`: added exact `Fraction` regression check (`U = {+-e_1, +-e_2, e_3}` in `R^3`, `lambda = -1/3`, `det = 2/27`, `tau = 4/9`), proving the old unguarded formula fails (`log(32/27) < 5/27 < 3/16`) while `\max_i` holds (`1/8 < 5/32 < log(32/27)`).
  4. **3x R4 Oracle Verification:** `7,524` exact checks, `0` failures across `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256 `40cff33317fdbf7c2beab4e53a4ca2729cfa5bb5b921767da1fe33c434bcf38e`.
  5. **PR Body Staging:** `PR_MATH0_SPHERICAL_SCHUR_LP_BODY.md` passed `verify_apros_gate.py --dupes --strict` `0/0`.
