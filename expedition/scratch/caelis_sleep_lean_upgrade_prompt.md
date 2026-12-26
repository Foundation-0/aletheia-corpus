You are upgrading ONLY two files in `/tmp/wt-continuum-caelis-sleep/studies/caelis-sleep-resolvent/lean/`:
- `CaelisSleepResolvent.lean`
- `VerifyAxioms.lean`

Do NOT modify any other file in the repository, and remove any `.lake/` directory inside `studies/caelis-sleep-resolvent/lean/` before finishing (always build in a temp copy under `/tmp` or clean `.lake/` afterward, and wrap every `lake`/`lean`/`leanchecker` invocation in `flock /tmp/lean_build.lock ...`).

Strict constraints:
- Pure-`Init` Lean `4.36.0` ONLY (`0` Mathlib, `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`).
- Every public `theorem` in `CaelisSleepResolvent.lean` MUST be listed in `VerifyAxioms.lean` and have `AXIOMS = []` (zero axioms, not even `propext`/`Quot.sound`/`Classical.choice`).
- `flock /tmp/lean_build.lock leanchecker --fresh CaelisSleepResolvent` MUST exit 0 (set `LEAN_PATH` to the temp build's `.lake/build/lib/lean`).
- Keep zero internal tracking IDs, zero local host paths, and zero external tool/model names in comments.

Implement ALL seven mathematical upgrades cleanly (preserving existing theorems where appropriate or strengthening them):

1. **Positive-denominator existence (`d=3,4`), rational inverse uniqueness, and ridge-resolvent decoding:**
   - Define `SolvesPos (d : Nat) (A R : Mat) (D : Int) : Prop := 0 < D ∧ Solves d A R D`.
   - Prove **`solves_unique`**: if `PD d A`, `SolvesPos d A R1 D1`, `SolvesPos d A R2 D2`, then `EqM d d (matScale D2 R1) (matScale D1 R2)` (so the decoded rational inverse `R / D` is unique).
   - Prove **`psd_det2_nonneg`**, **`psd_det3_nonneg`**, **`psd_det4_nonneg`** for ANY `Sym d S` and `PSD d S` (via elementary Schur complement: if `S 0 0 = 0` then row/col 0 vanishes by PSD so det = 0; else `S 0 0 > 0` and the `(d-1) x (d-1)` Schur complement `S 0 0 * S_{i+1,j+1} - S_{i+1,0} * S_{0,j+1}` is symmetric PSD!).
   - Deduce that for ANY symmetric PSD `3x3` matrix `S` and `0 ≤ l`: `0 ≤ e1_3 S`, `0 ≤ e2_3 S`, `0 ≤ e3_3 S`, **`1 ≤ D3 l S`**, **`0 < D3 l S`**, and **`solvesPos3 : SolvesPos 3 (resolvent l S) (R3 l S) (D3 l S)`**.
   - Deduce that for ANY symmetric PSD `4x4` matrix `S` and `0 ≤ l`: `0 ≤ e1_4 S`, `0 ≤ e2_4 S`, `0 ≤ e3_4 S`, `0 ≤ e4_4 S`, **`1 ≤ D4 l S`**, **`0 < D4 l S`**, and **`solvesPos4 : SolvesPos 4 (resolvent l S) (R4 l S) (D4 l S)`**.
   - Prove explicit rational ridge-resolvent decoding **`ridge_resolvent_decode`**: for `0 < an`, `0 < ad` (representing $a = a_n / a_d$, $\lambda = a_d / a_n$), if `SolvesPos d (ridge ad an S) R D` (where `ridge ad an S = an * I + ad * S`), then `matMul d (matAdd (scalar an) (matScale ad S)) R = scalar D` AND `matMul d (resolvent_rational)` / cleared identity with `(ad * S + an * I) (an * R) = (an * D) * I` and the decoded WT filter `W * ((D * gd) I - (gd - gn) * an * R)` satisfies the cleared normal equation `W_WT * (an * I + ad * S) = W * (gn * an * I + gd * ad * S)` with strictly positive denominator `D * gd > 0` (when `0 < gd`).
   - Also strengthen `wt_unique_minimum` / `wt_global_optimum` (or add `SolvesPos` variants) so the non-zero denominator condition `0 < D` and `0 < gd` is explicitly carried when decoding rational filters.

2. **Eigenmode filter admissible regime (`0 < gd`, `gn < gd`):**
   - Add `modeDen_pos {gd x : Int} (hgd : 0 < gd) (hx : 0 ≤ x) : 0 < modeDen gd x`.
   - Add `mode_rational_increasing {gn gd x y : Int} (hgd : 0 < gd) (hg : gn < gd) (hx : 0 ≤ x) (hxy : x < y) : 0 < modeDen gd x ∧ 0 < modeDen gd y ∧ modeNum gn gd x * modeDen gd y < modeNum gn gd y * modeDen gd x`.

3. **Generalized weighted scaled rank ceiling & dimension ceiling:**
   - Keep `rank_ceiling` (or generalize it) AND add:
     - **`dim_ceiling`**: for `Sym d S`, `PSD d S`, `0 ≤ l`, `SolvesPos d (resolvent l S) R D`, prove `effective d D R ≤ Int.ofNat d * D` and `(0 < d → effective d D R < Int.ofNat d * D)` (using `matTrace d R > 0` for `d > 0`).
     - **`rank_ceiling_weighted`**: for ANY `c > 0`, ANY nonnegative weights `α : Vec` (`Weights r α`), ANY `V : Mat`, if `EqM d d (matScale c (covOp N w U)) (covOp r α V)` and `SolvesPos d (resolvent l (covOp N w U)) R D` with `0 ≤ l`, prove `finSum N (leverage d l R w U) ≤ Int.ofNat r * D ∧ (0 < r → finSum N (leverage d l R w U) < Int.ofNat r * D)`! (This covers EVERY rank-r rational PSD matrix via its exact cleared $LDL^\top$ sum-of-squares decomposition, including `S = [2]`!)

4. **Strict leverage monotonicity & strict grounding positivity:**
   - Keep weak `node_comparison`, `effective_increases`, `ground_nonnegative`, `grounded_psd` under `Weights N w` (`0 ≤ w i`).
   - Add:
     - **`node_comparison_strict`**: when `0 < a < b`, `0 < w i`, `Nonzero d (U i)`, `SolvesPos d (resolvent a S) Ra Da`, `SolvesPos d (resolvent b S) Rb Db`, prove strict `Db * leverage d a Ra w U i < Da * leverage d b Rb w U i`.
     - **`effective_increases_strict`**: when `0 < a < b`, `Weights N w`, and `∃ i, i < N ∧ 0 < w i ∧ Nonzero d (U i)`, prove strict `Db * effective d Da Ra < Da * effective d Db Rb`.
     - **`ground_positive`**: when `0 < l`, `0 < w i`, `Nonzero d (U i)`, `x i ≠ 0`, `SolvesPos d (resolvent l (covOp N w U)) R D`, prove strict `0 < groundTerm ...` (the grounding term at node `i` is strictly positive).

5. **Complete uniqueness characterization (`↔`) for Foster importance sampling:**
   - Prove **`weighted_cauchy_eq_iff`** / **`importance_unique`**: for `hp : ∀ i, i < n → 0 < p i`, any `L : Vec` with `0 < finSum n L`, and `q : Vec` with `∀ i, i < n → q i * p i = L i` (or directly in terms of cleared ratios `a : Vec` where `L i = p i * a i`, or rational weights `p i > 0`, `M` satisfying cleared moment `M * p_i = ...`):
     prove that the Lagrange / Cauchy–Schwarz gap `finSum n p * finSum n (fun i => p i * sq (a i)) - sq (finSum n (fun i => p i * a i)) = 0` **if and only if** `∀ i, i < n → ∀ j, j < n → a i = a j` (and equivalently, for cleared positive probability weights `p_i > 0` and scores `L_i` with `P_prod = ...` or `a i * P = L i`, prove `∀ i, i < n → p i * finSum n L = finSum n p * L i` iff the Cauchy–Schwarz variance bound is attained!).
   - Specifically make sure the theorem proves **both directions (`↔`)**: attainment holds iff `p` is proportional to `L` on all `i < n`!

6. **Formal 4x4 orthogonal matrix Cayley transform equivalence in Lean:**
   - Define `cayleySkew (x y z : Int) : Mat` (the 4x4 skew-symmetric matrix of right-multiplication by pure quaternion `(0, x, y, z)`), `cayleyMatNum (h x y z : Int) : Mat := matMul 4 (matAdd (scalar h) (cayleySkew x y z)) (matAdd (scalar h) (cayleySkew x y z))`, and `quatVec (q : Quat) : Vec := env [q.w, q.x, q.y, q.z]`.
   - Prove:
     - **`cayley_skew_antisym`**: `cayleySkew x y z i j = - cayleySkew x y z j i` for `i, j < 4`.
     - **`cayley_matrix_factor`**: `Solves 4 (matSub (scalar h) (cayleySkew x y z)) (matAdd (scalar h) (cayleySkew x y z)) (cayleyDen h x y z)` (and right-sided!).
     - **`cayley_matrix_orthogonal`**: `EqM 4 4 (matMul 4 (matT (cayleyMatNum h x y z)) (cayleyMatNum h x y z)) (scalar (sq (cayleyDen h x y z)))` (and `C C^T = den^2 I_4`).
     - **`cayley_matrix_equiv_quat`**: for ALL `q : Quat` and `h x y z : Int`, `∀ i, i < 4 → matVec 4 (cayleyMatNum h x y z) (quatVec q) i = quatVec (qMul q (cayleyNum h x y z)) i`!

7. **Fix Blocker 1 AND align ALL concrete witnesses with Python/C11:**
   - **Family 1 distortion witness:** keep `gn = 1, gd = 3, l = 2`, testing `mu = 1/2` (`distortionGap 2 1 2 1 3 = 0`), `mu = 2` (`distortionGap 2 2 1 1 3 = 36 > 0`), AND `mu = 1/8` (`distortionGap 2 1 8 1 3 = 144 > 0`).
   - **Family 2 `d=3` witness:** align `weights3 := rowsOf [env [1,2,-1], env [3,0,2], env [-1,1,4]]` (`3x3`), prove `sample3_normal` (3x3 normal equation!) and exact cleared values of `W_FL3 weights3 sample3 2 1 3`.
   - **Family 2 `d=4` witness:** align `weights4 := rowsOf [env [2,-1,1,0], env [0,3,-2,1], env [1,1,2,-1], env [-1,0,1,3]]` (`4x4`), prove `sample4_denominators` for `l = 1, 2, 3`, `sample4_normal`, and exact cleared `W_FL4 weights4 sample4 2 1 4` (`lam4 = 2`, `gamma4 = 1/4`).
   - **Family 4 witnesses (FIX BLOCKER 1!):**
     - `quietSignal` aligned to the exact 12-step signal `[1,3,5,7,4,2,6,7,5,3,2,4]` (`fun i => env [1,3,5,7,4,2,6,7,5,3,2,4] i`) proving `clean_twelve` (`0` flips, `false` state, unperturbed `(initial, 1)`).
     - **`boundarySignal := spike 9 (alt 4 6)`** (`[9, 4, 6, 4, 6, ...]`), proving `boundary_sixteen`: **`singleGateFlips 5 16 false boundarySignal = 16`** ∧ `schmittFlips 3 8 16 false boundarySignal = 1` ∧ `schmittRun 3 8 16 false boundarySignal = true`!
     - **`frame` angular trajectory** aligned to the exact cyclic 4-vector sequence used in Python/C11:
       - `t % 4 = 0`: `(1, 2, 0)`
       - `t % 4 = 1`: `(-1, 1, 2)`
       - `t % 4 = 2`: `(2, -1, 1)`
       - `t % 4 = 3`: `(0, 2, -1)`
       with `lo = 3, hi = 8, h = 5, initial = ⟨3, 4, 0, 0⟩`, and prove in `dwell_motion` the exact final dwell quaternion after 7 steps on `dwellSignal = [8, 6, 4, 2, 4, 6, 8]` satisfies `5 * (frame dwellSignal 7).2` matches the exact rational fraction `-357472/446865` (check the exact numerator/denominator via `decide +kernel` — specifically `446865 * q.w = -357472 * (5 * den)` and similarly for `x, y, z`!).

8. **Update `VerifyAxioms.lean` and verify:**
   - Regenerate `VerifyAxioms.lean` so EVERY public `theorem` in `CaelisSleepResolvent.lean` is checked via `#print axioms CaelisSleepResolvent.<name>` (100% exact set equality!).
   - Build in a temp directory `/tmp/lean_upgrade_check_$$` using `flock /tmp/lean_build.lock lake build`, verify `VerifyAxioms.lean` outputs 100% empty axiom sets (`AXIOMS=[]`), run `flock /tmp/lean_build.lock leanchecker --fresh CaelisSleepResolvent` and confirm `RC=0`, then remove the temp directory AND ensure no `.lake/` exists inside `/tmp/wt-continuum-caelis-sleep/studies/caelis-sleep-resolvent/lean/`.
   - Report the exact final public theorem count, verification output, and confirmed dwell quaternion components.
