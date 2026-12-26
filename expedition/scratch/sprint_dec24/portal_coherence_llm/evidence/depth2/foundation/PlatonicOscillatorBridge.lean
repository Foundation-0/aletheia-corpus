/-
Rung 0 (substrate) — PLATONIC OSCILLATOR BRIDGE: connecting Gram-matrix rigidity,
linear-isometry hub factorization, and radial sphere-projection geometry into
Foundation's oscillator primitives (`BridgeLohe.loheVelocity`, spine-rooted
`BridgeLohe.loheRHS`, `GeneralizedDirectedLoheField`, and `NormalizedResidualRetraction`).

WHAT IS PROVEN (kernel-checked; zero `sorry`, standard axioms only):
1. `platonic_rotation_intertwines_loheVelocity` (`PlatonicProcrustes` ↔ `BridgeLohe`):
   Equal pairwise Gram matrices supply a UNIQUE (`∃!`) linear isometry equivalence
   `R : span(range a) ≃ₗᵢ[ℝ] span(range b)` mapping `a i ↦ b i`; and (since every linear
   isometry intertwines `loheVelocity`) this unique `R` intertwines the generic unit-sphere
   descent operator `Foundation.Rung0.loheVelocity` (`-tangentProj`) across the two spans.
   (Note per `BridgeLohe.lean`: `loheVelocity` is an independently defined generic
   unit-sphere descent map; it coincides with spine-rooted `loheRHS` only on unit
   quaternions in `ℍ`.)
2. `loheRHS_equivariant_of_linearIsometryEquiv`, `isometryHub_unique_up_to_global_gauge`,
   `isometryHub_gauge_and_consistent_loheRHS`, & `isometryHub_intertwines_loheRHS`
   (`OrthogonalHubFactorization` ↔ spine-rooted `Foundation.Rung0.loheRHS`):
   On unit quaternions `S³ ⊂ ℍ` (`⟪z, z⟫ = 1`), every linear isometry `φ : ℍ ≃ₗᵢ[ℝ] ℍ`
   (full orthogonal group `O(4)`, reflections included) intertwines the homogeneous
   (`Ω = 0`) spine-rooted `loheRHS`. For any inverse-consistent, zero-triangle-holonomy
   family of pairwise linear isometries `R : ι → ι → (ℍ ≃ₗᵢ[ℝ] ℍ)`:
   - there exists a shared linear-isometry hub `U : ι → (ℍ ≃ₗᵢ[ℝ] ℍ)` factoring
     `R i j = (U j).trans (U i).symm`, unique up to a global gauge transform `Q : ℍ ≃ₗᵢ[ℝ] ℍ`;
   - by `O(4)`-equivariance of `loheRHS` on `S³`, every pairwise map `R i j` and every hub
     chart `U i` intertwines `loheRHS`;
   - by zero-holonomy hub factorization (`R m n = (U n).trans (U m).symm`), any `R`-related
     unit states `z_m = R m n z_n`, `g_m = R m n g_n` yield identical hub-frame velocities
     `U m (loheRHS z_m g_m) = U n (loheRHS z_n g_n)`.
3. `loheRHS_hub_holonomy_obstruction` (`OrthogonalHubFactorization`, `.mathematics`):
   Instantiates the quantitative sum and `δ / 3` max-edge holonomy obstruction bounds at
   `v = loheRHS z g` (tagged `.mathematics`, NOT `.rooted`, because the proof uses no
   spine-specific property of `loheRHS`).
4. `isometryHub_intertwines_directedLoheField` (`OrthogonalHubFactorization` ↔
   `GeneralizedDirectedLoheField`):
   Zero triangle holonomy produces a shared linear-isometry hub `U : ι → (E ≃ₗᵢ[ℝ] E)`
   (unique up to global `O(E)` gauge via `isometryHub_unique_up_to_global_gauge`). For
   EVERY hub `U` factoring `R`, whenever every model's `(a m, B m)` matches a shared hub
   field `(a_hub, B_hub)` through `U m`, BOTH each hub chart `U m` AND every pairwise
   transfer `R m n` intertwine the `generalizedDirectedLoheField` vector fields.
5. `sphereRetraction_eq_shellProj_one`,
   `normalizedResidualUpdate_closer_than_euler_point`, &
   `generalizedDirectedLoheRetractionStep_closer_than_euler_point`
   (`PlatonicSubspaceGeometry` ↔ `NormalizedResidualRetraction` ↔
   `GeneralizedDirectedLoheField`):
   Identifies `NormalizedResidualRetraction.sphereRetraction x v` with `shellProj 1 (x + v)`
   (both sharing the Lean total-function junk value `0` when `x + v = 0`), and proves that
   retracting any nonzero tangent Euler step `y = x + h • F x` back onto the unit sphere
   strictly lowers squared distance to every unit target `b` RELATIVE TO the unretracted
   Euler point `y` (NOT relative to the starting point `x`).

HARD BOUNDARY (do not round up):
- Connects algebraic/geometric theorems to Foundation's oscillator primitives (`loheRHS`,
  `loheVelocity`, `generalizedDirectedLoheField`, `normalizedResidualUpdate`).
- Linear isometries `ℍ ≃ₗᵢ[ℝ] ℍ` and `E ≃ₗᵢ[ℝ] E` form the full orthogonal groups `O(4)`
  and `O(E)` (including reflections), NOT exclusively proper rotations `SO(4)` / `SO(E)`.
- Statements in Section 2 act on unit quaternions `S³ ⊂ ℍ` (`⟪z, z⟫ = 1`); the bijective
  group isomorphism `unitary ℍ ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ` lives in
  `Foundation.Upstream.QuaternionSU2` (`unitaryToSpecialUnitaryGroup`) and `SpineSU2`,
  and is not re-invoked here. `O(4)`-equivariance holds for the homogeneous (`Ω = 0`)
  `loheRHS`; heterogeneous natural-frequency terms `Ω ∈ 𝔰𝔲(2)` break `O(4)` symmetry.
- Section 3 proves a static vector-field intertwining identity, NOT ODE flow equivalence.
- Section 4 proves `‖retract(y) - b‖² < ‖y - b‖²` relative to the unretracted Euler state
  `y = x + h • F x`, NOT contraction relative to the start point `x` (taking `b = x` gives
  `‖retract(y) - x‖ > 0 = ‖x - b‖`, moving strictly away from `b`).
- `sphereRetraction x v = shellProj 1 (x + v)` carries the Lean division-by-zero junk value
  `0 ∉ S(E)` when `x + v = 0`; the geometric theorems exclude this via unit tangency
  (`NormalizedResidualRetraction.add_smul_ne_zero_of_unit_tangent`, `norm_sq_add_smul_of_unit_tangent`).
- Does NOT claim that empirically trained systems have zero holonomy or exact Gram equality.
- `NodeMeta.imports := []` follows `Foundation.Meta.NodeMeta.imports` (external carried
  results only; Lean-level dependencies are tracked mechanically by `Tools/GenViews.lean`).
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.BridgeLohe
import Foundation.Rung0_Substrate.GeneralizedDirectedLoheField
import Foundation.Rung0_Substrate.NormalizedResidualRetraction
import Foundation.Rung0_Substrate.OrthogonalHubFactorization
import Foundation.Rung0_Substrate.PlatonicProcrustes
import Foundation.Rung0_Substrate.PlatonicSubspaceGeometry

namespace Foundation.Rung0.PlatonicOscillatorBridge

open Foundation.Meta Foundation.Rung0
open Foundation.Rung0.OrthogonalHub
open Foundation.Rung0.PlatonicProcrustes
open Foundation.Rung0.PlatonicSubspace
open scoped RealInnerProductSpace Quaternion

/-! ## 1. Gram-Matrix Rigidity & Generic Sphere-Descent (`loheVelocity`) Intertwining -/

section GramToLohe

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Gram Rigidity Supplies Unique Span Linear Isometry Intertwining `loheVelocity`.**
If two representations `a : ι → E` and `b : ι → F` share identical pairwise Gram matrices
(`∀ i j, ⟪a i, a j⟫ = ⟪b i, b j⟫`), there exists a UNIQUE (`∃!`) linear isometry equivalence
`R : span(range a) ≃ₗᵢ[ℝ] span(range b)` sending every `a i ↦ b i`; and this unique `R`
intertwines the generic unit-sphere descent map `loheVelocity` (`-tangentProj`) on the span.
(Note: equivariance of `loheVelocity` holds for EVERY linear isometry equivalence; Gram
equality supplies existence and uniqueness of `R` matching `a i ↦ b i`. Per `BridgeLohe.lean`,
`loheVelocity` is generic unit-sphere descent, not the independently-specified `𝔰𝔲(2)` Lohe
ODE `loheRHS`.) -/
theorem platonic_rotation_intertwines_loheVelocity
    (a : ι → E) (b : ι → F)
    (hgram : ∀ i j, inner ℝ (a i) (a j) = inner ℝ (b i) (b j)) :
    (∃! R : Submodule.span ℝ (Set.range a) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range b),
      ∀ i, (R ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩).1 = b i) ∧
    (∀ R : Submodule.span ℝ (Set.range a) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range b),
      (∀ i, (R ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩).1 = b i) →
      ∀ z g : Submodule.span ℝ (Set.range a),
        R (loheVelocity z g) = loheVelocity (R z) (R g)) :=
  ⟨(platonic_isometry_existsUnique_iff_gram_eq a b).mp hgram,
   fun R _ z g => loheVelocity_linearIsometryEquiv R z g⟩

end GramToLohe

/-! ## 2. Spine-Rooted Unit-Quaternion (`S³ ⊂ ℍ`) `loheRHS` Equivariance & Hub Factorization -/

section SpineLoheHub

/-- On unit quaternions (`⟪z, z⟫ = 1`, `S³ ⊂ ℍ`), every linear isometry `φ : ℍ ≃ₗᵢ[ℝ] ℍ`
(full orthogonal group `O(4)`, reflections included) is equivariant with respect to the
spine-rooted `loheRHS`. -/
theorem loheRHS_equivariant_of_linearIsometryEquiv
    (φ : ℍ ≃ₗᵢ[ℝ] ℍ) {z : ℍ} (g : ℍ) (hz : inner ℝ z z = 1) :
    φ (loheRHS z g) = loheRHS (φ z) (φ g) := by
  have hφz : inner ℝ (φ z) (φ z) = 1 := by
    rw [φ.inner_map_map, hz]
  rw [loheRHS_eq_loheVelocity hz, loheRHS_eq_loheVelocity hφz]
  exact loheVelocity_linearIsometryEquiv φ z g

/-- **Hub Gauge Uniqueness up to Global Linear Isometry (`O(E)`).**
Re-exports `OrthogonalHub.exactIsometryHub_unique_up_to_gauge`: any two shared
linear-isometry hubs `U, U' : ι → (E ≃ₗᵢ[ℝ] E)` factoring the same pairwise maps `R`
differ by a single global linear isometry `Q : E ≃ₗᵢ[ℝ] E` (`∀ i, U' i = (U i).trans Q`). -/
theorem isometryHub_unique_up_to_global_gauge
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ι → ι → (E ≃ₗᵢ[ℝ] E)) (U U' : ι → (E ≃ₗᵢ[ℝ] E))
    (hU : ∀ i j, R i j = (U j).trans (U i).symm)
    (hU' : ∀ i j, R i j = (U' j).trans (U' i).symm) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ i, U' i = (U i).trans Q :=
  exactIsometryHub_unique_up_to_gauge U U' (fun i j => (hU i j).symm.trans (hU' i j))

/-- **Spine-Rooted Hub Factorization, Gauge Uniqueness & `R`-Related Hub Consistency for `loheRHS`.**
For ANY family of pairwise orthogonal maps `R : ι → ι → (ℍ ≃ₗᵢ[ℝ] ℍ)` (reflections included)
satisfying inverse consistency and zero triangle holonomy:
1. There exists a shared linear-isometry hub `U : ι → (ℍ ≃ₗᵢ[ℝ] ℍ)` factoring
   `R i j = (U j).trans (U i).symm`;
2. Any two hubs `U, U'` factoring `R` differ by a single global `Q : ℍ ≃ₗᵢ[ℝ] ℍ`;
3. By `O(4)`-equivariance of `loheRHS` on `S³` (holds for any linear isometry), every
   pairwise map `R i j` intertwines `loheRHS` on unit states `⟪z, z⟫ = 1`;
4. For EVERY hub `U` factoring `R`:
   - each hub chart intertwines `loheRHS` (by `O(4)`-equivariance alone),
   - pairwise transfers decompose through `U`: `R i j (loheRHS z g) = (U i).symm (loheRHS (U j z) (U j g))`
     (uses `hU`), and
   - **hub-factorization consistency for `R`-related states** (genuinely uses `hU`):
     whenever `z_m = R m n z_n` and `g_m = R m n g_n` on unit `z_n`, both local charts
     produce the identical hub-frame vector `U m (loheRHS z_m g_m) = U n (loheRHS z_n g_n)`. -/
theorem isometryHub_gauge_and_consistent_loheRHS
    {ι : Type*}
    (R : ι → ι → (ℍ ≃ₗᵢ[ℝ] ℍ))
    (hsymm : IsSymmConsistent R)
    (htri : HasTrivialIsometryTriangles R) :
    (∃ U : ι → (ℍ ≃ₗᵢ[ℝ] ℍ), ∀ i j, R i j = (U j).trans (U i).symm) ∧
    (∀ U U' : ι → (ℍ ≃ₗᵢ[ℝ] ℍ),
      (∀ i j, R i j = (U j).trans (U i).symm) →
      (∀ i j, R i j = (U' j).trans (U' i).symm) →
      ∃ Q : ℍ ≃ₗᵢ[ℝ] ℍ, ∀ i, U' i = (U i).trans Q) ∧
    (∀ i j (z g : ℍ), inner ℝ z z = 1 →
      R i j (loheRHS z g) = loheRHS (R i j z) (R i j g)) ∧
    (∀ U : ι → (ℍ ≃ₗᵢ[ℝ] ℍ), (∀ i j, R i j = (U j).trans (U i).symm) →
      (∀ i (z g : ℍ), inner ℝ z z = 1 →
        U i (loheRHS z g) = loheRHS (U i z) (U i g)) ∧
      (∀ i j (z g : ℍ), inner ℝ z z = 1 →
        R i j (loheRHS z g) = (U i).symm (loheRHS (U j z) (U j g))) ∧
      (∀ m n (z_m g_m z_n g_n : ℍ),
        inner ℝ z_n z_n = 1 →
        z_m = R m n z_n → g_m = R m n g_n →
        U m (loheRHS z_m g_m) = U n (loheRHS z_n g_n))) := by
  refine ⟨(exactIsometryHub_iff_symm_and_triangle R).mpr ⟨hsymm, htri⟩,
    fun U U' hU hU' => isometryHub_unique_up_to_global_gauge R U U' hU hU',
    fun i j z g hz => loheRHS_equivariant_of_linearIsometryEquiv (R i j) g hz,
    fun U hU => ⟨?_, ?_, ?_⟩⟩
  · intro i z g hz
    exact loheRHS_equivariant_of_linearIsometryEquiv (U i) g hz
  · intro i j z g hz
    rw [hU i j, LinearIsometryEquiv.trans_apply,
      loheRHS_equivariant_of_linearIsometryEquiv (U j) g hz]
  · intro m n z_m g_m z_n g_n hzn hz_eq hg_eq
    have hzm : inner ℝ z_m z_m = 1 := by
      rw [hz_eq, (R m n).inner_map_map, hzn]
    have hUz : U m z_m = U n z_n := by
      rw [hz_eq, hU m n, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    have hUg : U m g_m = U n g_n := by
      rw [hg_eq, hU m n, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [loheRHS_equivariant_of_linearIsometryEquiv (U m) g_m hzm,
      loheRHS_equivariant_of_linearIsometryEquiv (U n) g_n hzn, hUz, hUg]

/-- Existential convenience projection of `isometryHub_gauge_and_consistent_loheRHS`
(preserved for backward compatibility with downstream modules). -/
theorem isometryHub_intertwines_loheRHS
    {ι : Type*}
    (R : ι → ι → (ℍ ≃ₗᵢ[ℝ] ℍ))
    (hsymm : IsSymmConsistent R)
    (htri : HasTrivialIsometryTriangles R) :
    ∃ U : ι → (ℍ ≃ₗᵢ[ℝ] ℍ),
      (∀ i j, R i j = (U j).trans (U i).symm) ∧
      (∀ i (z g : ℍ), inner ℝ z z = 1 →
        U i (loheRHS z g) = loheRHS (U i z) (U i g)) ∧
      (∀ i j (z g : ℍ), inner ℝ z z = 1 →
        R i j (loheRHS z g) = (U i).symm (loheRHS (U j z) (U j g))) := by
  obtain ⟨⟨U, hU⟩, _, _, hAll⟩ := isometryHub_gauge_and_consistent_loheRHS R hsymm htri
  obtain ⟨h1, h2, _⟩ := hAll U hU
  exact ⟨U, hU, h1, h2⟩

/-- **Quantitative Triangle-Holonomy Obstruction Instantiated at `loheRHS z g`.**
Instantiates `triangleHolonomy_le_sum_hub_errors` and `third_holonomy_le_max_hub_errors`
at `v = loheRHS z g`: the triangle holonomy defect is bounded above by the sum of the
three pairwise hub-routing errors along the orbit of `loheRHS z g`, and consequently the
worst of the three pairwise errors is at least one-third of that defect.
Note: this theorem is purely geometric (tagged `.mathematics`, NOT `.rooted`), because
`loheRHS` velocities range over all of `ℍ` and no spine-specific property of `loheRHS`
is used in the proof. -/
theorem loheRHS_hub_holonomy_obstruction
    {ι : Type*}
    (R : ι → ι → (ℍ ≃ₗᵢ[ℝ] ℍ)) (U : ι → (ℍ ≃ₗᵢ[ℝ] ℍ))
    (i j k : ι) (z g : ℍ) :
    ‖R i j (R j k (R k i (loheRHS z g))) - loheRHS z g‖ ≤
      ‖R i j (R j k (R k i (loheRHS z g))) - (U i).symm (U j (R j k (R k i (loheRHS z g))))‖ +
      ‖R j k (R k i (loheRHS z g)) - (U j).symm (U k (R k i (loheRHS z g)))‖ +
      ‖R k i (loheRHS z g) - (U k).symm (U i (loheRHS z g))‖ ∧
    ‖R i j (R j k (R k i (loheRHS z g))) - loheRHS z g‖ / 3 ≤
      max ‖R i j (R j k (R k i (loheRHS z g))) - (U i).symm (U j (R j k (R k i (loheRHS z g))))‖
        (max ‖R j k (R k i (loheRHS z g)) - (U j).symm (U k (R k i (loheRHS z g)))‖
          ‖R k i (loheRHS z g) - (U k).symm (U i (loheRHS z g))‖) :=
  ⟨triangleHolonomy_le_sum_hub_errors R U i j k (loheRHS z g),
   third_holonomy_le_max_hub_errors R U i j k (loheRHS z g)⟩

end SpineLoheHub

/-! ## 3. Shared Linear-Isometry Hub for Generalized Directed Lohe Vector Fields -/

section DirectedLoheHub

variable {ι τ E : Type*} [Fintype τ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Shared Linear-Isometry Hub for Generalized Directed Lohe Vector Fields.**
When pairwise linear isometries `R m n : E ≃ₗᵢ[ℝ] E` (reflections included) satisfy
inverse consistency and zero triangle holonomy:
1. There exists a shared linear-isometry hub `U : ι → (E ≃ₗᵢ[ℝ] E)` factoring
   `R m n = (U n).trans (U m).symm` (unique up to global `O(E)` gauge via
   `isometryHub_unique_up_to_global_gauge`);
2. For **EVERY** hub `U` factoring `R`, whenever all models' weights `a m` and transports
   `B m` match a shared hub field `(a_hub, B_hub)` through `U`, BOTH:
   - each hub chart `U m` intertwines `generalizedDirectedLoheField (a m) (B m)` with
     `generalizedDirectedLoheField a_hub B_hub`, AND
   - every pairwise transfer `R m n` directly intertwines model `n`'s vector field with
     model `m`'s vector field:
     `R m n (generalizedDirectedLoheField (a n) (B n) x t) = generalizedDirectedLoheField (a m) (B m) (fun j => R m n (x j)) t`.
(Static vector-field identity; no ODE flow equivalence is claimed.) -/
theorem isometryHub_intertwines_directedLoheField
    (R : ι → ι → (E ≃ₗᵢ[ℝ] E))
    (hsymm : IsSymmConsistent R)
    (htri : HasTrivialIsometryTriangles R)
    (a_hub : (τ → E) → τ → τ → ℝ)
    (B_hub : τ → τ → E →L[ℝ] E)
    (a : ι → (τ → E) → τ → τ → ℝ)
    (B : ι → τ → τ → E →L[ℝ] E) :
    (∃ U : ι → (E ≃ₗᵢ[ℝ] E), ∀ m n, R m n = (U n).trans (U m).symm) ∧
    (∀ U : ι → (E ≃ₗᵢ[ℝ] E),
      (∀ m n, R m n = (U n).trans (U m).symm) →
      (∀ m (x : τ → E) p q, a_hub (fun j => U m (x j)) p q = a m x p q) →
      (∀ m p q z, B_hub p q (U m z) = U m (B m p q z)) →
      (∀ m (x : τ → E) (t : τ),
        U m (generalizedDirectedLoheField (a m) (B m) x t) =
          generalizedDirectedLoheField a_hub B_hub (fun j => U m (x j)) t) ∧
      (∀ m n (x : τ → E) (t : τ),
        R m n (generalizedDirectedLoheField (a n) (B n) x t) =
          generalizedDirectedLoheField (a m) (B m) (fun j => R m n (x j)) t)) := by
  refine ⟨(exactIsometryHub_iff_symm_and_triangle R).mpr ⟨hsymm, htri⟩,
    fun U hU ha hB => ?_⟩
  have hhub : ∀ m (x : τ → E) (t : τ),
      U m (generalizedDirectedLoheField (a m) (B m) x t) =
        generalizedDirectedLoheField a_hub B_hub (fun j => U m (x j)) t :=
    fun m x t => generalizedDirectedLoheField_linearIsometryEquiv
      (U m) (a m) a_hub (B m) B_hub x t (ha m x) (hB m)
  refine ⟨hhub, fun m n x t => ?_⟩
  let x' : τ → E := fun j => R m n (x j)
  have hUx' : (fun j => U m (x' j)) = fun j => U n (x j) := by
    funext j
    simp only [x', hU m n, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hm := hhub m x' t
  rw [hUx', ← hhub n x t] at hm
  have hsymm_eq := congrArg (fun v => (U m).symm v) hm
  simp only [LinearIsometryEquiv.symm_apply_apply] at hsymm_eq
  simpa [x', hU m n] using hsymm_eq.symm

end DirectedLoheHub

/-! ## 4. Sphere Retraction = Unit-Shell Projection & Distance Reduction Relative to Euler State -/

section RetractionShellBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact Bridge: `sphereRetraction x v` IS unit-shell projection `shellProj 1 (x + v)`.**
Note (total Lean definition): when `x + v = 0`, both sides evaluate to the Lean junk value
`0 ∉ S(E)`; unit tangency (`add_smul_ne_zero_of_unit_tangent`) guarantees `x + h • F x ≠ 0`. -/
theorem sphereRetraction_eq_shellProj_one (x v : E) :
    sphereRetraction x v = shellProj 1 (x + v) := by
  simp [sphereRetraction, shellProj, NormedSpace.normalize, div_eq_mul_inv]

/-- **Unit-Target Distance Reduction of `normalizedResidualUpdate` Relative to the Unretracted
Euler State.**
For ANY unit state `x` (`⟪x, x⟫ = 1`), ANY vector field `F` tangent at `x` (`⟪F x, x⟫ = 0`),
ANY nonzero tangent increment (`h • F x ≠ 0`), and ANY unit target `b` (`‖b‖ = 1`):
the unretracted Euler state `y = x + h • F x` lies strictly outside the unit sphere
(`‖y‖² = 1 + ‖h • F x‖² > 1`), so retracting `y` back to `S(E)` via
`normalizedResidualUpdate h F x` STRICTLY lowers squared Euclidean distance to `b`
**relative to `y`** (NOT relative to `x`; for `b = x`, `‖retract(y) - x‖ > 0 = ‖x - b‖`). -/
theorem normalizedResidualUpdate_closer_than_euler_point
    (h : ℝ) (F : E → E) (x b : E)
    (hx : inner ℝ x x = 1) (hF : inner ℝ (F x) x = 0)
    (hb : ‖b‖ = 1) (hstep : h • F x ≠ 0) :
    ‖normalizedResidualUpdate h F x - b‖ ^ 2 < ‖(x + h • F x) - b‖ ^ 2 := by
  rw [normalizedResidualUpdate_eq_retractionEuler, sphereRetraction_eq_shellProj_one]
  have hsq : ‖x + h • F x‖ ^ 2 = 1 + h ^ 2 * ‖F x‖ ^ 2 :=
    norm_sq_add_smul_of_unit_tangent x (F x) h hx hF
  have hpos : 0 < h ^ 2 * ‖F x‖ ^ 2 := by
    have hn : 0 < ‖h • F x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hstep)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hn
    exact hn
  have hgt : 1 < ‖x + h • F x‖ := by
    nlinarith [norm_nonneg (x + h • F x)]
  exact shellProj_strictly_improves_outside_shell (by norm_num) hb hgt

/-- Backward-compatible alias for `normalizedResidualUpdate_closer_than_euler_point`.
Note: compares `normalizedResidualUpdate h F x` against the unretracted Euler state
`x + h • F x`, NOT against the starting state `x`. -/
@[deprecated normalizedResidualUpdate_closer_than_euler_point (since := "2026-11-26")]
theorem normalizedResidualUpdate_strictly_contracts_to_unit_target
    (h : ℝ) (F : E → E) (x b : E)
    (hx : inner ℝ x x = 1) (hF : inner ℝ (F x) x = 0)
    (hb : ‖b‖ = 1) (hh : h ≠ 0) (hFx : F x ≠ 0) :
    ‖normalizedResidualUpdate h F x - b‖ ^ 2 < ‖(x + h • F x) - b‖ ^ 2 :=
  normalizedResidualUpdate_closer_than_euler_point h F x b hx hF hb (smul_ne_zero hh hFx)

/-- **Concrete Instantiation on `generalizedDirectedLoheRetractionStep`.**
Retracting any nonzero generalized-directed-Lohe Euler step `y = x i + h • F x i` back to
the unit sphere strictly reduces squared distance to every unit target `b` RELATIVE TO the
unretracted Euler point `y` (NOT relative to `x i`). -/
theorem generalizedDirectedLoheRetractionStep_closer_than_euler_point
    {τ : Type*} [Fintype τ]
    (a : (τ → E) → τ → τ → ℝ) (B : τ → τ → E →L[ℝ] E)
    (h : ℝ) (x : τ → E) (i : τ) (b : E)
    (hi : inner ℝ (x i) (x i) = 1) (hb : ‖b‖ = 1)
    (hstep : h • generalizedDirectedLoheField a B x i ≠ 0) :
    ‖generalizedDirectedLoheRetractionStep a B h x i - b‖ ^ 2 <
      ‖(x i + h • generalizedDirectedLoheField a B x i) - b‖ ^ 2 := by
  have htan : inner ℝ (generalizedDirectedLoheField a B x i) (x i) = 0 :=
    generalizedDirectedLoheField_tangent a B x i hi
  have heq : generalizedDirectedLoheRetractionStep a B h x i =
      normalizedResidualUpdate h (fun _ => generalizedDirectedLoheField a B x i) (x i) := by
    rw [generalizedDirectedLoheRetractionStep_eq, normalizedResidualUpdate]
  rw [heq]
  exact normalizedResidualUpdate_closer_than_euler_point
    h (fun _ => generalizedDirectedLoheField a B x i) (x i) b hi htan hb hstep

/-- Backward-compatible alias for `generalizedDirectedLoheRetractionStep_closer_than_euler_point`. -/
@[deprecated generalizedDirectedLoheRetractionStep_closer_than_euler_point (since := "2026-11-26")]
theorem generalizedDirectedLoheRetractionStep_strictly_contracts_to_unit_target
    {τ : Type*} [Fintype τ]
    (a : (τ → E) → τ → τ → ℝ) (B : τ → τ → E →L[ℝ] E)
    (h : ℝ) (x : τ → E) (i : τ) (b : E)
    (hi : inner ℝ (x i) (x i) = 1) (hb : ‖b‖ = 1)
    (hh : h ≠ 0) (hF : generalizedDirectedLoheField a B x i ≠ 0) :
    ‖generalizedDirectedLoheRetractionStep a B h x i - b‖ ^ 2 <
      ‖(x i + h • generalizedDirectedLoheField a B x i) - b‖ ^ 2 :=
  generalizedDirectedLoheRetractionStep_closer_than_euler_point
    a B h x i b hi hb (smul_ne_zero hh hF)

end RetractionShellBridge

/-! ## Registered Foundation Nodes -/

section RegisteredNodes

def node_platonic_rotation_intertwines_loheVelocity : Foundation.Meta.NodeMeta :=
  { decl := ``platonic_rotation_intertwines_loheVelocity,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "GRAM RIGIDITY & GENERIC SPHERE-DESCENT INTERTWINING: equal pairwise Gram matrices yield a unique (∃!) span linear isometry equivalence intertwining BridgeLohe.loheVelocity",
    paper := "Platonic Centroid Lean Formalization 2026-11-26; bridges PlatonicProcrustes to BridgeLohe" }

def node_loheRHS_equivariant_of_linearIsometryEquiv : Foundation.Meta.NodeMeta :=
  { decl := ``loheRHS_equivariant_of_linearIsometryEquiv,
    rung := 0, kind := .proven, root := .rooted,
    imports := [],
    title := "SPINE-ROOTED LOHE O(4) EQUIVARIANCE: every linear isometry φ : ℍ ≃ₗᵢ[ℝ] ℍ (reflections included) intertwines spine-rooted loheRHS on unit quaternions S³ ⊂ ℍ",
    paper := "Platonic Centroid Lean Formalization 2026-11-26; bridges orthogonal symmetry directly to spine-rooted loheRHS" }

def node_isometryHub_unique_up_to_global_gauge : Foundation.Meta.NodeMeta :=
  { decl := ``isometryHub_unique_up_to_global_gauge,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "SHARED HUB GAUGE UNIQUENESS: any two linear-isometry hubs U, U' factoring the same pairwise maps R differ by a single global Q : E ≃ₗᵢ[ℝ] E",
    paper := "Platonic Centroid Lean Formalization 2026-11-26; re-exports OrthogonalHubFactorization gauge uniqueness" }

def node_isometryHub_gauge_and_consistent_loheRHS : Foundation.Meta.NodeMeta :=
  { decl := ``isometryHub_gauge_and_consistent_loheRHS,
    rung := 0, kind := .proven, root := .rooted,
    imports := [],
    title := "SPINE-ROOTED SHARED HUB FOR LOHE: zero-holonomy O(4) maps factor through a hub U (unique up to global O(4)); by O(4)-equivariance of loheRHS on S³, hub charts and pairwise maps intertwine loheRHS, and R-related states agree in hub coordinates",
    paper := "Platonic Centroid Lean Formalization 2026-11-26; connects OrthogonalHubFactorization directly to spine-rooted loheRHS" }

def node_loheRHS_hub_holonomy_obstruction : Foundation.Meta.NodeMeta :=
  { decl := ``loheRHS_hub_holonomy_obstruction,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "TRIANGLE-HOLONOMY OBSTRUCTION AT loheRHS VECTORS: triangle defect of loheRHS z g is bounded by the sum of the 3 edge errors and forces max edge error ≥ defect / 3",
    paper := "Platonic Centroid Lean Formalization 2026-11-26; instantiates OrthogonalHubFactorization bounds on ℍ" }

def node_isometryHub_intertwines_directedLoheField : Foundation.Meta.NodeMeta :=
  { decl := ``isometryHub_intertwines_directedLoheField,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "SHARED HUB FOR GENERALIZED DIRECTED LOHE FIELDS: zero-holonomy O(E) linear isometries yield hubs U where matching (a_m, B_m) to (a_hub, B_hub) gives both hub-chart and pairwise R_mn field intertwining",
    paper := "Platonic Centroid Lean Formalization 2026-11-26; bridges OrthogonalHubFactorization to GeneralizedDirectedLoheField" }

def node_sphereRetraction_eq_shellProj_one : Foundation.Meta.NodeMeta :=
  { decl := ``sphereRetraction_eq_shellProj_one,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "SPHERE RETRACTION = UNIT-SHELL PROJECTION: NormalizedResidualRetraction.sphereRetraction x v = shellProj 1 (x + v)",
    paper := "Platonic Centroid Lean Formalization 2026-11-26; bridges PlatonicSubspaceGeometry to NormalizedResidualRetraction" }

def node_normalizedResidualUpdate_closer_than_euler_point : Foundation.Meta.NodeMeta :=
  { decl := ``normalizedResidualUpdate_closer_than_euler_point,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "SPHERE RETRACTION CLOSER THAN UNRETRACTED EULER POINT: for nonzero tangent step h•F x at unit x, normalizedResidualUpdate strictly reduces squared distance to every unit b relative to x + h•F x",
    paper := "Platonic Centroid Lean Formalization 2026-11-26; bridges PlatonicSubspaceGeometry to NormalizedResidualRetraction" }

def node_generalizedDirectedLoheRetractionStep_closer_than_euler_point : Foundation.Meta.NodeMeta :=
  { decl := ``generalizedDirectedLoheRetractionStep_closer_than_euler_point,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "DIRECTED-LOHE RETRACTION CLOSER THAN EULER POINT: for nonzero directed-Lohe tangent step at unit x_i, retraction strictly reduces squared distance to every unit b relative to x_i + h•F x_i",
    paper := "Platonic Centroid Lean Formalization 2026-11-26; bridges PlatonicSubspaceGeometry to GeneralizedDirectedLoheField" }

end RegisteredNodes

end Foundation.Rung0.PlatonicOscillatorBridge

#print axioms Foundation.Rung0.PlatonicOscillatorBridge.platonic_rotation_intertwines_loheVelocity
#print axioms Foundation.Rung0.PlatonicOscillatorBridge.loheRHS_equivariant_of_linearIsometryEquiv
#print axioms Foundation.Rung0.PlatonicOscillatorBridge.isometryHub_unique_up_to_global_gauge
#print axioms Foundation.Rung0.PlatonicOscillatorBridge.isometryHub_gauge_and_consistent_loheRHS
#print axioms Foundation.Rung0.PlatonicOscillatorBridge.isometryHub_intertwines_loheRHS
#print axioms Foundation.Rung0.PlatonicOscillatorBridge.loheRHS_hub_holonomy_obstruction
#print axioms Foundation.Rung0.PlatonicOscillatorBridge.isometryHub_intertwines_directedLoheField
#print axioms Foundation.Rung0.PlatonicOscillatorBridge.sphereRetraction_eq_shellProj_one
#print axioms Foundation.Rung0.PlatonicOscillatorBridge.normalizedResidualUpdate_closer_than_euler_point
#print axioms Foundation.Rung0.PlatonicOscillatorBridge.generalizedDirectedLoheRetractionStep_closer_than_euler_point
