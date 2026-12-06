# Task: Strike 3 — Pure-Init Lean 4.36.0 Formalization of SilverPolytope Z[sqrt(2)] x Constant-Weight Code A(24,8,6) Shell Bridge & Cyclic Link Closure (`IncentreCWCBridge.lean`)

## Working Directory & File Ownership
Work ONLY inside: `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike3_incentre_cwc/`
Do NOT modify any files outside this directory.

Create these exact files inside `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike3_incentre_cwc/`:
1. `lean-toolchain` containing exactly `leanprover/lean4:v4.36.0` (LF-only)
2. `lake-manifest.json` containing exactly:
   ```json
   {"version": "1.1.0",
    "packagesDir": ".lake/packages",
    "packages": [],
    "lakeDir": ".lake"}
   ```
3. `lakefile.toml` containing:
   ```toml
   name = "f0_incentre_cwc_bridge"
   defaultTargets = ["IncentreCWCBridge", "VerifyAxioms"]

   [[lean_lib]]
   name = "IncentreCWCBridge"

   [[lean_lib]]
   name = "VerifyAxioms"
   ```
4. `IncentreCWCBridge.lean` — Pure-`Init` Lean `4.36.0`, **ZERO `import`s**, **ZERO Mathlib**.
5. `VerifyAxioms.lean` — `import IncentreCWCBridge` and `#print axioms <name>` for EVERY public theorem in `IncentreCWCBridge.lean`!
6. `verify_incentre_cwc_bridge.py` — Pure Python 3 stdlib (`int` and `fractions.Fraction` ONLY, ZERO floats, ZERO bare `assert`s, deterministic `--check` mode printing canonical sorted JSON to stdout with `0 B` stderr across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, plus >= 6 domain-valid R5 adversarial planted-fault controls raising named error codes).
7. `test_incentre_cwc_bridge.py` — Pure stdlib `unittest` suite (ZERO bare `assert`s, runs cleanly under isolated discovery across all 3 modes with `0 B` stderr).

## STRICT Pure-Init Lean 4.36.0 & Audit-Check Rules (MANDATORY — FAIL-CLOSED)
- **LITERAL `[]` AXIOMS ON EVERY PUBLIC THEOREM!** Every single `#print axioms` line in `VerifyAxioms.lean` MUST print `does not depend on any axioms` (NOT even `propext`, `Quot.sound`, `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`!).
  - Do NOT use `Quot`/`Quotient`, `funext`, `simp`, `dsimp`, or `omega` if `omega` introduces `propext` (verify live via `lake env lean VerifyAxioms.lean`!).
- **BANNED TOKENS (fail audit-check):** ZERO `simp`, ZERO `dsimp`, ZERO `set_option`, ZERO `variable`, ZERO `include`, ZERO `attribute`, ZERO `instance`, ZERO `export`, ZERO `opaque`, ZERO `elab`, ZERO `syntax`, ZERO `unsafe`, ZERO `native_decide`, ZERO `sorry`, ZERO `admit`, ZERO `let`/`have`/`suffices`/`open` inside theorem signatures!
- ZERO `/home/` literal paths anywhere in any file. LF-only line endings.
- Leave ZERO `.lake/` directories and ZERO `__pycache__/` directories when done!

## Mathematical Scope to Formalize in `IncentreCWCBridge.lean` (aim for 55–90 clean, non-trivial theorems, ALL literal `[]` axioms!)

### Part 1: Exact `ZSqrt2` (`Z[sqrt(2)]`) Ordered Ring & `SilverPolytope` Shell Geometry
1. Define `structure ZSqrt2 where a : Int; b : Int` representing `a + b * sqrt(2)`.
   - Exact operations: `zero`, `one`, `sqrt2`, `ofInt`, `ofNat`, `neg`, `add`, `sub`, `mul` (`(a1*a2 + 2*b1*b2, a1*b2 + b1*a2)`), `sq`, `conj` (`(a, -b)`), `galoisNorm` (`a*a - 2*b*b`).
   - Exact constructive ordering predicate `ZSqrt2.Nonneg (x : ZSqrt2) : Prop` defined without reals:
     `(0 ≤ x.a ∧ 0 ≤ x.b) ∨ (0 ≤ x.a ∧ x.b < 0 ∧ 2 * x.b * x.b ≤ x.a * x.a) ∨ (x.a < 0 ∧ 0 ≤ x.b ∧ x.a * x.a ≤ 2 * x.b * x.b)`
     and `ZSqrt2.Le (x y : ZSqrt2) : Prop := ZSqrt2.Nonneg (y - x)`.
   - Prove ring axioms (`add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`, `mul_add`, `galoisNorm_mul`), constructive 2-adic irrationality (`int_sq_eq_two_sq_zero : a*a = 2*(b*b) -> a = 0 ∧ b = 0`, hence `ZSqrt2.sq x = 0 -> x = 0`), nonnegativity of squares (`zsqrt2_sq_nonneg : ZSqrt2.Nonneg (ZSqrt2.sq x)`), and order preservation under multiplication by nonnegative elements (`zsqrt2_mul_nonneg`, `zsqrt2_scale_le_of_le` for `ofNat m ≤ ofNat n → ZSqrt2.Le (sq α * ofNat m) (sq α * ofNat n)`!).
2. **Exact `SilverPolytope` Constants & Identities:**
   - `silverR := ⟨-1, 1⟩` (`sqrt(2) - 1`), `silverC := ⟨2, -1⟩` (`2 - sqrt(2)`), `silverPhi := ⟨1, 1⟩` (`1 + sqrt(2)`).
   - Prove exact identities:
     - `silverR_mul_silverPhi : mul silverR silverPhi = one`
     - `silverC_add_silverR : add silverC silverR = one`
     - `silverC_eq_sqrt2_mul_silverR : silverC = mul sqrt2 silverR` (`2R = c*sqrt(2)` -> `c = sqrt(2)*R`!)
     - `silverR_sq : sq silverR = ⟨3, -2⟩` and `silverR_sq_nonneg`
     - `silverC_sq : sq silverC = ⟨6, -4⟩` and `silverC_sq_nonneg`
     - `silverC_sq_eq_two_silverR_sq : sq silverC = mul (ofNat 2) (sq silverR)`
     - `silverR_pos : silverR ≠ zero ∧ Nonneg silverR` and `silverC_pos : silverC ≠ zero ∧ Nonneg silverC`!

### Part 2: Exact Norm-Shell Bridge: `SilverPolytope` $\mathbb{Z}[\sqrt{2}]^n$ × Constant-Weight Spherical Codes `A(24, 8, 6)`
1. Define binary vectors `List Bool`, signed vectors `List Int`, exact Hamming weight `weight`, overlap `dotBin`, Hamming distance `hammingDist`, integer squared Euclidean norm `euclidNormSq`, integer squared Euclidean distance `euclidSq`, and `ZSqrt2` vector embedding `scaleVecZ2 (α : ZSqrt2) (v : List Int) : List ZSqrt2` with exact squared Euclidean distance `euclidSqZ2 : List ZSqrt2 → List ZSqrt2 → ZSqrt2` and norm `euclidNormSqZ2`.
2. Prove universally (for ALL `α : ZSqrt2`, ALL equal-length vectors `u v : List Int` / `x y : List Bool`):
   - `euclidNormSqZ2_scaleVec : euclidNormSqZ2 (scaleVecZ2 α v) = mul (sq α) (ofNat (euclidNormSq v))`
   - `euclidSqZ2_scaleVec : euclidSqZ2 (scaleVecZ2 α u) (scaleVecZ2 α v) = mul (sq α) (ofNat (euclidSq u v))`
   - `hamming_overlap_identity : hammingDist x y + 2 * dotBin x y = weight x + weight y`
   - `binary_euclidSq_eq_hamming : euclidSq (binToInt x) (binToInt y) = hammingDist x y`
   - **Exact Minimum-Separation Transfer Theorem (`silver_shell_separation_transfer`):**
     For any binary weight-`w` code with `dotBin x y ≤ t` (so `hammingDist x y ≥ 2 * (w - t)`), its `Z[sqrt(2)]`-scaled embedding `scaleVecZ2 α (binToInt x)` lies on the exact norm-squared shell `sq α * ofNat w` AND has pairwise squared distance `≥ sq α * ofNat (2 * (w - t))`!
   - **Specialization to `A(24, 8, 6)` (`w = 6, t = 2, min d_E^2 = 8`):**
     - Honest spectrum theorem: for weight-`6` binary supports with `dotBin x y ≤ 2`, `euclidSq` is in `{8, 10, 12}` (minimum is `8`, NOT uniform `= 8`!).
     - For signed lifts `liftSigned` (`{0, ±1}^24`): distinct supports with `dotBin ≤ 2` have `euclidSq ≥ 8` (minimum `8`); same support with even sign-parity difference (`signDiffCount ∈ {2, 4, 6}`) has `euclidSq = 4 * signDiffCount ∈ {8, 16, 24}` (so `min d_E^2 = 8`, NOT uniform `= 8`!).
     - At `α = silverR = sqrt(2) - 1`: norm-shell squared radius is `6 * (3 - 2*sqrt(2)) = 18 - 12*sqrt(2)`, minimum squared separation is `8 * (3 - 2*sqrt(2)) = 24 - 16*sqrt(2)`, and exact non-overlap packing clearance holds for packing radius squared `ρ^2 = 2 * sq silverR = sq silverC = 6 - 4*sqrt(2)` because `4 * ρ^2 = 8 * sq silverR ≤ euclidSqZ2`! (Directly linking the `incentre-lattices` truncated-cube edge `c = 2 - sqrt(2)` as the exact non-overlap sphere-packing radius `ρ = c` of the `silverR`-scaled `A(24, 8, 6)` spherical code!)

### Part 3: Exact Degree-Partition Barrier & Cyclic `deg = 23` Closure (`|C_0| ≤ 59 → |C| ≤ 82 ≤ 88`) for `A(24, 8, 6)`
1. **Universal Johnson / Degree-Partition Framework (Pure-`Init`):**
   - `johnson_deg22_le_88`: if `6 * m ≤ 24 * 22 = 528` then `m ≤ 88`.
   - `johnson_deg23_le_92`: if `6 * m ≤ 24 * 23 = 552` then `m ≤ 92`.
   - `deg23_split_le_88`: if `|C_1| = 23` and `|C_0| ≤ 65` then `|C_1| + |C_0| ≤ 88`.
   - `deg23_leave_regularity`: arithmetic identities for a `23`-block `(23, 8, 5)` link packing (`23 * 5 = 115`, `23 * 10 = 230`, `253 - 230 = 23` leave edges, `22 - 4 * 5 = 2` leave degree per vertex, `6 * 5 = 30` incidences with any `x ∈ C_0`, `n_2 + e_L = 15`, `e_L ≤ 6 → 9 ≤ n_2 ≤ 15`).
2. **CONSTRUCTIVE SHARP SINGLE-COORDINATE BARRIER OBSTRUCTION (`A(23, 8, 5) = 23` & `d_0 = 18` Local Realization):**
   - Define the explicit cyclic `(23, 8, 5)` packing `cyclicBase : List Nat := [0, 1, 3, 8, 14]` and `cyclicC1 : List (List Nat)` (`23` cyclic translates mod `23`).
   - Prove by kernel verification (literal `[]` axioms!):
     - `cyclicC1_length : cyclicC1.length = 23`
     - `cyclicC1_all_weight5`: every block has `5` distinct elements in `< 23`.
     - `cyclicC1_pairwise_overlap_le1`: all `23 * 22 / 2 = 253` distinct block pairs intersect in `≤ 1` point!
     - `cyclicC1_uniform_degree5`: every point `u < 23` has exact degree `5` in `cyclicC1`.
     - `cyclicC1_missing_diffs`: the leave graph has exact uncovered differences `{4, 19}` mod `23` (`23` edges = `C_23`).
     - **Sharp Single-Coordinate Obstruction (`local_link_d0_18_realizable`):** deleting point `0` splits `cyclicC1` into `5` pairwise-disjoint `4`-sets (`S_1..S_5`) and **`18` weight-`5` blocks** on the `22` remaining points with pairwise intersection `≤ 1` and `≤ 1` intersection with every `S_i`! This proves constructively that single-coordinate degree counting alone CANNOT force `deg_{C_0}(u) ≤ 17`, stalling sharply at `23 + 69 = 92` (`23 * 18 / 6 = 69`, whereas `23 * 17 / 6 = 65`!).
3. **EXACT KERNEL-CERTIFIED CLOSURE FOR THE UNIQUE CYCLIC `deg = 23` LINK PACKING (`|C_0| ≤ 59`, hence `|C| ≤ 82 ≤ 88`!):**
   - Prove the universal weighted triple-packing double-counting bound (`weighted_triple_packing_bound`) in Pure-`Init` Lean (literal `[]` axioms!):
     Given ANY finite list `C0` of distinct weight-`6` subsets of `Fin 23` (represented as `Nat` bitmasks `< 2^23` or sorted lists) with pairwise intersection `≤ 2`, ANY finite list `triples` of `3`-subsets with nonnegative `Nat` weights `w : Triple → Nat`, and denominator `D > 0`:
     - If every `x ∈ C0` satisfies `∑_{T ∈ triples, T ⊆ x} w(T) ≥ D`, AND
     - Every `T ∈ triples` is contained in AT MOST ONE `x ∈ C0` (proved directly from `|x ∩ y| ≤ 2` for `x ≠ y` in `C0`!),
     THEN: `C0.length * D ≤ ∑_{T ∈ triples} w(T)`!
   - Instantiate this with our exact compact cyclic integer dual weight certificate `D = 20` (`16` nonzero cyclic triple orbits mod `23`, `sum_w = 55`, `23 * 55 = 1265`, `1265 < 64 * 20 = 1280` -> **`|C_0| ≤ 63` => `|C| ≤ 86 ≤ 88`**!) AND/OR our sharper `D = 1000` (`19` nonzero cyclic triple orbits, `sum_w = 2608`, `23 * 2608 = 59984 < 60 * 1000` -> **`|C_0| ≤ 59` => `|C| ≤ 82 ≤ 88`**!):
     - Exact `D = 20` nonzero `(canonical_orbit, weight)` pairs:
       `((0,1,4), 2), ((0,1,13), 1), ((0,1,19), 11), ((0,2,6), 3), ((0,2,8), 3), ((0,2,10), 2), ((0,3,7), 6), ((0,3,16), 4), ((0,3,19), 4), ((0,4,9), 1), ((0,4,10), 3), ((0,4,11), 3), ((0,4,12), 4), ((0,4,13), 2), ((0,4,15), 4), ((0,4,18), 2)`
     - Exact `D = 1000` nonzero `(canonical_orbit, weight)` pairs:
       `((0,1,4), 159), ((0,1,13), 51), ((0,1,19), 541), ((0,2,4), 59), ((0,2,6), 110), ((0,2,8), 136), ((0,2,10), 53), ((0,3,7), 252), ((0,3,13), 15), ((0,3,16), 193), ((0,3,19), 200), ((0,4,9), 50), ((0,4,10), 109), ((0,4,11), 146), ((0,4,12), 154), ((0,4,13), 95), ((0,4,15), 190), ((0,4,18), 70), ((0,5,14), 25)`
   - **CRITICAL:** Make sure the Lean kernel proves **FOR ALL `100,947` weight-6 subsets of `Fin 23`** (via cyclic-shift reduction to the `4,389 = C(23,6)/23` canonical weight-6 subsets containing `0` — super fast in Lean kernel `decide`! Wait: check speed in Lean, if `4,389` takes > 5s, use `0`-anchored `5`-subsets of `{1..22}` grouped or check exact runtime and keep total `lake build` < 30s!) that EVERY weight-`6` subset `x ⊆ Fin 23` EITHER has `|x ∩ b| ≥ 3` for some `b ∈ cyclicC1` OR has `orbitWeightSum x ≥ D`!
   - Then combine with `weighted_triple_packing_bound` to prove **UNCONDITIONALLY FOR THE CYCLIC LINK PACKING `cyclicC1`**:
     - `cyclicC1_extension_le_59` (or `le_63` with `D = 20` AND `le_59` with `D = 1000`!): `∀ C0, IsValidCyclicExtension C0 → C0.length ≤ 59`!
     - `cyclicC1_total_le_82_le_88`: `23 + C0.length ≤ 82` and `23 + C0.length ≤ 88`!
   - **Honest Scope Statement (Law 4):** Clearly document in code comments & receipt that `cyclicC1` is the unique cyclic `(23, 8, 5)` packing up to `AGL(1, 23)`, while extending `|C_0| ≤ 65` to all non-cyclic `(23, 8, 5)` packings of size `23` remains the exact open barrier to unconditional `A(24, 8, 6) ≤ 88`!

## Verification Checklist Before Finishing
1. Run `lake build` in `strike3_incentre_cwc/` -> MUST be `RC=0` with `0` warnings.
2. Run `lake env lean VerifyAxioms.lean` -> confirm EVERY public theorem prints `does not depend on any axioms` (100% literal `[]`, 0 `propext`, 0 `Quot.sound`, 0 `Classical.choice`, 0 `sorryAx`). Save output to `axioms.log`.
3. Run `$HOME/.local/bin/leanchecker --fresh IncentreCWCBridge` and `$HOME/.local/bin/leanchecker --fresh VerifyAxioms` (inside `lake env`) -> BOTH MUST be `RC=0`!
4. Run `verify_incentre_cwc_bridge.py --check` in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> verify bit-exact SHA-256 parity and `0 B` stderr (also independently verify that `(0,1,3,8,14)` is unique up to `AGL(1,23)` among cyclic `(23,8,5)` packings, check all `100,947` weight-6 subsets, verify `SilverPolytope` `Z[sqrt(2)]` shell distances and `6+` R5 controls!).
5. Run `test_incentre_cwc_bridge.py` via isolated unittest discovery across all 3 modes -> verify `100%` PASS and `0 B` stderr.
6. Remove `.lake/` and any `__pycache__/` before exiting!
7. Write a concise summary receipt to `$HOME/Projects/expedition/scratch/STRIKE3_INCENTRE_CWC_DEVIN_RECEIPT.md`.
