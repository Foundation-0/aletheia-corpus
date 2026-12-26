# FINDINGS — `neon-records-spectral` (LPI-173 Blitz)

- **Status:** `VERIFIED_PASS` — 2 headline families / 3 `Foundation-0/math0#200` headliner entries, 115 kernel-verified Lean `v4.36.0` theorems (49 + 66), 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, `/tmp/lpi173_neon_records_spectral_olean` deleted.
- **Headliner 1A [N2 — Breaks Unrestricted `Q2 < 100` Wall, Beats `105.416` by `> 18.49`]:**
  - On every finite heterogeneous product space `∏ (A i, p i)` (`ESDegreeLE A p f 2`, `|f x| ≤ B`, `∀ i, nativeInfluence A p f i ≤ M`, zero-mass atoms allowed):
    `(nativeVariance A p f)^2 ≤ (2 * √3 * (1 + √2) + 24 / 25)^2 * B^2 * M < 87 * B^2 * M < 100 * B^2 * M` (`C ≈ 86.920042`).
  - Proof: Popoviciu Hilbert-norm owner cover (`∑ c_i ≤ 4 B`, halving prior `8 B`) + inductive shifted-Hilbert 4th moment + exact 2-square rational SOS (`β = 6/25`).
  - Theorems: `heterogeneous_q2_sub87_unconditional`, `heterogeneous_q2_le_87_unconditional`, `common_alphabet_q2_sub87_unconditional`, `constant_sub87_strict`.
- **Headliner 1B [N2 — Heterogeneous Binary `Q2 < 63`] & Controls:**
  - When `∀ i, Fintype.card (A i) ≤ 2`, 4-point rational square-domain `[0, 1]²` switching gives `∑ s_i(x) ≤ 4 B` and `(nativeVariance A p f)^2 ≤ (4 * √3 + 24 / 25)^2 * B^2 * M < 63 * B^2 * M` (`C ≈ 62.2236`; `binary_heterogeneous_q2_sub63_unconditional`, `constant_sub63_strict`).
  - Controls: exact degree-1 sharp `C = 1` (`heterogeneous_q1_sharp_one`, `degree1_sharpness_witness`), degree-2 2-bit OR lower bound `C ≥ 9/8` (`degree2_lower_bound_nine_eighths`), simplex sharpness control `4(1+√2)` (`simplex_section_budget_sharpness`).
- **Headliner 2 [N2 — General-Dimension Krein Curvature–Rigidity & Bandelt–Dress Metric Hierarchy]:**
  - Lifts `SignedDefectCalculus` to arbitrary `Fin n → R` over any `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]` with arbitrary signature `σ : Fin n → R`: signature-free `midDefect σ x y z = 0`, arbitrary-$m$ Schoenberg–Gram PSD vs indefinite dichotomy, `KreinKer σ` / `KreinQuot σ` descent, `Finset` confinement & Jordan flux balance, and non-compact embedded Pell boosts in every indefinite plane (`n ≥ 2`).
  - 6-witness hierarchy (`metric_to_krein_curvature_rigidity_master`): tripod `K_{1,3}` (`starKernel_det = -4`, tree & cut-cone, non-Hilbert, non-flat ∀σ), Euclidean square (Hilbert, non-tree), `C_4` (cut-cone, perturbation-stable non-tree `ε < 1/2`, non-Hilbert), octahedron `K_{2,2,2}` (exact 4-split cut-cone, non-tree, non-Hilbert), and strictly Bandelt–Dress split-prime `K_{2,3}` (5-pt, violation `+2`) & `K_{3,3}` (6-pt, violation `+6`, all 31 splits isolation index `0`), both violating cut-cone negative type and Schoenberg PSD.
- **Lean `v4.36.0` Kernel & Axiom Receipt:**
  - `lean -DwarningAsError=true` EXIT 0 & `leanchecker -v` EXIT 0 on BOTH `Q2Sub100Record` and `GeneralDimensionKreinHierarchy`.
  - All 42 `#print axioms` checks (17 + 25): strictly `⊆ [propext, Classical.choice, Quot.sound]`.
- **Exact-$\mathbb{Q}$ Python 3× R4 Receipt:**
  - `python3 -I -B` / `-I -O -B` / `-I -B -W error` bit-identical PASS; self-AST audit `0` floats, `0` bare asserts; planted error `β = 23/100` rejected; Euclidean square control `0`.
- **Deliverables & SHA-256:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-records-spectral/Q2Sub100Record.lean` (3523L, 49 thms) `8917d03c5950d960aee4e78a06e69844f84ebddf7bdbcfe405d05e2a278982da`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-records-spectral/GeneralDimensionKreinHierarchy.lean` (1398L, 66 thms) `1bf201e7a6139168fcfb297b4d7ae9b198b718011e67ba7a744bba5de447bed7`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-records-spectral/exact_q_oracle.py` (388L) `50d6cecbb20d12165238263398dbf977b4fde1974182bd900681698ee34aff97`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-records-spectral/HEADLINER_ENTRIES.json` (28L, 3 entries, 0 leaks) `529f5b9c875d6bb154c86152339af2547c2d7837df73cef457a876420c9e3fdd`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-records-spectral/REPORT.md` (84L) `38bbe23689509e7eab17bbee009599e317916a63332299936b836b51bf381cd6`
