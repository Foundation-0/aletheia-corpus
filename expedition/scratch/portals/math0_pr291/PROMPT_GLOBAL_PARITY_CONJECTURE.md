# Frontier Strike #4: Global Parity Conjecture, Rank-0/1/2 Dichotomies & `L'(E, 0)`-Sign-to-Mordell–Weil-Parity over `ℚ`

## Strict Read-Only Cache Discipline (CRITICAL!)
- **NEVER write, edit, build inside, or mutate ANY file** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo/` or its `.lake/` directory! Treat `bsd_further_1337/repo/` as **100% READ-ONLY**.
- Work ONLY in:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/GlobalParityConjectureDraft.lean`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/.bsd-parity/` (scratch `.olean` + logs).
- First inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo/lean-toolchain` and check read-only whether `OAI/NumberTheory/BSD/WeakBSD.olean` already exists under `bsd_further_1337/repo/.lake/build/lib/lean/`.
  - Compute the read-only `LEAN_PATH` from `bsd_further_1337/repo/.lake/build/lib/lean` + all `.lake/packages/*/.lake/build/lib/lean` + our scratch `.bsd-parity/` dir, and invoke the exact matching Lean binary directly (`lean -DautoImplicit=false -DwarningAsError=true -o ...`).
  - **Note on toolchain/olean compatibility:** `bsd_further_1337/repo` may be on the same or slightly different commit than `math0#291`. Import `OAI.NumberTheory.BSD.WeakBSD` (and the exact `OAI.NumberTheory.RankCircuits.*` / `Cadence` / `Energy.Analytic` modules directly from `bsd_further_1337/repo`'s read-only `.lake`!) rather than mixing incompatible `.olean` hashes from `pr291_repo`. Check `OAI/NumberTheory/BSD/WeakBSD.lean` first to read the exact statement & signature of `OAI.NumberTheory.BSD.Rat.weakBSD` (and check whether `[Module.Finite ℤ E.Point]` is taken as an instance or proved!).

## Mathematical Targets (`namespace Math0.GlobalParity`)
For every elliptic curve `E : WeierstrassCurve ℚ` with `[E.IsElliptic]` (plus whatever exact `[Module.Finite ℤ E.Point]` or minimal instance `OAI.NumberTheory.BSD.Rat.weakBSD` takes — ZERO extra hypotheses beyond `weakBSD`!):

Composing `OAI.NumberTheory.BSD.Rat.weakBSD` with the global functional equation (`Cadence.fe` / `Lambda (level E) (L E) (2 - s) = sign E * Lambda (level E) (L E) s`), analytic root-number parity (`(-1 : ℂ) ^ analyticOrderNatAt (L E) 1 = sign E`), and exact real-axis derivative law (`deriv (L E) 0 = sign E * (level E / (4 * π²)) * E.LSeries 2`), prove ALL 7 theorems with ZERO `sorry`/`admit`/`axiom`/`native_decide`:

1. **`global_parity_conjecture`:**
   `(-1 : ℂ) ^ (Module.finrank ℤ E.Point) = sign E`
   *(and the explicit `Even`/`Odd` corollaries: `even_rank_iff_sign_eq_one : Even (Module.finrank ℤ E.Point) ↔ sign E = 1` and `odd_rank_iff_sign_eq_neg_one : Odd (Module.finrank ℤ E.Point) ↔ sign E = -1`!)*
2. **`rank_pos_of_sign_eq_neg_one` & `infinite_points_of_sign_eq_neg_one`:**
   `sign E = -1 → 1 ≤ Module.finrank ℤ E.Point` AND `sign E = -1 → Infinite E.Point`
   *(Every elliptic curve over `ℚ` with root number `-1` has infinitely many rational points!)*
3. **`central_nonvanishing_iff_rank_zero` & `central_nonvanishing_iff_finite_points`:**
   `L E 1 ≠ 0 ↔ Module.finrank ℤ E.Point = 0` AND `L E 1 ≠ 0 ↔ Finite E.Point`
   *(Exact converse & rank-0 criterion closing the classical `L(E, 1) ≠ 0 ⇔ rank E(ℚ) = 0 ⇔ #E(ℚ) < ∞` equivalence for every `E / ℚ`! Note: check exact type of `E.Point` / `E.Affine ℚ` used by `weakBSD` and state cleanly on the exact group type of `weakBSD`!)*
4. **`two_le_rank_of_central_zero_and_sign_one`:**
   `L E 1 = 0 → sign E = 1 → 2 ≤ Module.finrank ℤ E.Point`
   *(Even parity + central vanishing forces Mordell–Weil rank ≥ 2!)*
5. **`rank_one_of_simple_central_zero`:**
   `L E 1 = 0 → deriv (L E) 1 ≠ 0 → Module.finrank ℤ E.Point = 1 ∧ sign E = -1`
   *(Simple zero at `s = 1` forces rank exactly `1` AND global root number `-1`!)*
6. **`deriv_L_zero_determines_rank_parity`:**
   `Even (Module.finrank ℤ E.Point) ↔ 0 < (deriv (L E) 0).re`
   AND `Odd (Module.finrank ℤ E.Point) ↔ (deriv (L E) 0).re < 0`
   AND `(deriv (L E) 0).re < 0 → Infinite E.Point`
   *(The sign of `L'(E, 0)` at the trivial zero `s = 0` determines Mordell–Weil rank parity, and `L'(E, 0) < 0` forces infinitely many rational points!)*
7. **`rank_eq_analyticOrderNatAt_L_one`:**
   Clean bridge theorem relating `meromorphicOrderAt (L E) 1` to `analyticOrderNatAt (L E) 1` and `Module.finrank ℤ E.Point` (showing `analyticOrderAt (L E) 1 = (Module.finrank ℤ E.Point : ℕ∞)`).

## Verification Requirements
1. Compile `GlobalParityConjectureDraft.lean` with `-DautoImplicit=false -DwarningAsError=true` (0 warnings, 0 sorries, 0 custom axioms).
2. Run `$HOME/.local/bin/leanchecker -v GlobalParityConjectureDraft` with the exact read-only `LEAN_PATH` (RC=0).
3. Run `#print axioms` on ALL headline theorems confirming ONLY `[propext, Classical.choice, Quot.sound]`.
4. Confirm `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo status --short` is completely unchanged / untouched!

Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_GLOBAL_PARITY_CONJECTURE.md` with exact Lean-checked signatures, exact `bsd_further` commit SHA used, `leanchecker -v` status, `#print axioms` result, and whether `bsd_further_1337/repo` was untouched.
