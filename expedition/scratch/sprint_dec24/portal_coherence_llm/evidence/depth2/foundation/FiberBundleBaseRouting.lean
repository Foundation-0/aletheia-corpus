/-
Rung 0 (substrate) — UNIFIED FIBER BUNDLE BASE vs. ROUTING-FIBER DECOMPOSITION &
MULTI-MODAL SPOKE CONSISTENCY (Families 3, 6 & 7).

Formalizes the orthogonal base-vs-routing decomposition `E = B ⊕ Bᗮ` used across:
- Golden Manifold Phase-1 semantic base vs. Phase-2 PLM routing fiber,
- Coupling Manifold `d_eff` write-back subspace vs. `d_total` routing fiber,
- Platonic `D*` canonical hub subspace vs. orthogonal complement.

WHAT IS PROVEN (kernel-checked; zero `sorry`, standard axioms only):
1. **Orthogonal Base + Routing-Fiber Split (`baseProj`, `fiberProj`):**
   Built directly on Mathlib's `Submodule.starProjection` API for any submodule `B : Submodule ℝ E`
   with `[B.HasOrthogonalProjection]`:
   - `fiberProj_eq_orth_starProjection`: identifies `fiberProj B x = x - baseProj B x` with
     Mathlib's canonical orthogonal projection `Bᗮ.starProjection x` onto the routing fiber `Bᗮ`,
     with continuous linear map forms `baseProjCLM` and `fiberProjCLM`.
   - `baseProj_eq_self_iff` & `fiberProj_eq_zero_iff`: `baseProj B x = x ↔ x ∈ B ↔ fiberProj B x = 0`.
   - `pythagorean_base_fiber_energy` & `pythagorean_base_fiber_dist`: exact Pythagorean energy and
     distance splits; `baseProj_contraction` & `fiberProj_contraction` (1-Lipschitz bounds).
   - `baseProj_truncation_error_tradeoff` & `baseProj_truncation_improves_iff`: deterministic
     orthogonal truncation identity `‖baseProj B (s + n) - s‖² - ‖n‖² = ‖fiberProj B s‖² - ‖fiberProj B n‖²`
     and strict improvement iff `‖baseProj B (s + n) - s‖ < ‖n‖ ↔ ‖fiberProj B s‖ < ‖fiberProj B n‖`.
2. **Hub-Transport Base Invariance & Automatic Routing-Complement Split:**
   If a linear isometry `R : E₁ ≃ₗᵢ[ℝ] E₂` maps base `B₁` onto base `B₂` (`∀ x, x ∈ B₁ ↔ R x ∈ B₂`):
   - `hasOrthogonalProjection_of_linearIsometryEquiv_map`: `[B₁.HasOrthogonalProjection]` transfers
     automatically to `B₂.HasOrthogonalProjection` (no completeness assumption needed).
   - `linearIsometryEquiv_maps_routing_fiber`: `R` automatically maps `B₁ᗮ` onto `B₂ᗮ`.
   - `linearIsometryEquiv_comm_baseProj` & `linearIsometryEquiv_comm_fiberProj`: `R` commutes with
     both `baseProj` and `fiberProj` and preserves base/fiber energies separately.
   - `baseEquivOfMap : B₁ ≃ₗᵢ[ℝ] B₂` and `fiberEquivOfMap : B₁ᗮ ≃ₗᵢ[ℝ] B₂ᗮ` with `@[simp]` API.
3. **Multi-Modal Spoke Consistency (Heterogeneous Base & Ambient Base+Fiber Factorization):**
   - **Heterogeneous modalities (`E : ι → Type*`):** Given isometric spokes `π m : H →ₗᵢ[ℝ] E m`
     of a shared hub `H` into heterogeneous spaces `E m`:
     * `hasOrthogonalProjection_spokeBase`: under `[CompleteSpace H]`, every modality base
       `spokeBase π m = range (π m)` automatically admits orthogonal projection.
     * `coe_loheVelocity_submodule` & `loheVelocity_linearIsometry`: explicit bridges between
       intrinsic subtype `loheVelocity` on `spokeBase π m` and ambient `loheVelocity` in `E m`.
     * `heterogeneous_spoke_consistency`: pairwise translators `spokeTranslator π m n` are uniquely
       determined among ALL functions agreeing on hub anchors, satisfy inverse consistency and zero
       triangle holonomy, preserve hub Gram matrices `⟪π m h₁, π m h₂⟫ = ⟪h₁, h₂⟫`, and intertwine
       BOTH subtype and ambient `loheVelocity`.
     * *Boundary note:* In heterogeneous spaces `E m`, routing fibers `(spokeBase π m)ᗮ` may have
       different dimensions across modalities and need not be mutually isometric.
   - **Ambient homogeneous bundle (`spokePair_preserves_base_fiber` & non-circular converse
     `ambient_hub_base_fiber_factorization`):**
     * Forward: hub-defined `spokePair π m n = (π n).symm.trans (π m)` transports base/fiber splits
       and inherits `∀ m, (B m).HasOrthogonalProjection` from a single `[B_H.HasOrthogonalProjection]`.
     * Converse (`ambient_hub_base_fiber_factorization`): given ANY inverse-consistent,
       zero-holonomy family `R : ι → ι → (E ≃ₗᵢ[ℝ] E)` preserving a base family `B` with a single
       `[(B m₀).HasOrthogonalProjection]`, deduces `∀ m, (B m).HasOrthogonalProjection`, a hub `U`
       and shared hub base `B_H` (`B_H.HasOrthogonalProjection`) factoring `R m n = (U n).trans (U m).symm`,
       commuting with `baseProj`/`fiberProj` in both pairwise and hub charts, and intertwining `loheVelocity`.
4. **Spine-Rooted Quaternion Base/Fiber Lohe Preservation (`root := .rooted`):**
   On `ℍ ≅ ℝ⁴` (whose unit sphere is `S³ ≅ SU(2)` and whose linear isometries `ℍ ≃ₗᵢ[ℝ] ℍ` form the
   full orthogonal group `O(4)`, reflections included; using Foundation's gradient-descent convention
   `loheRHS z g = -tangentProj z g` from `BridgeLohe.lean`):
   - `loheRHS_mem_base_and_zero_fiber_leakage`: for any unit `z ∈ B` and `g ∈ B`, `loheRHS z g ∈ B`
     and `fiberProj B (loheRHS z g) = 0` (non-vacuous whenever `B ≠ ⊥`).
   - `quaternion_hub_base_fiber_loheRHS` (choice-free!): given a reference `j₀ : ι` and reference
     base `B₀ : Submodule ℝ ℍ`, defines `B i := Submodule.map (R i j₀).toLinearMap B₀` explicitly
     (independent of hub choice!) and proves: (i) existence of a hub `U` (unique up to global O(4)
     by `hub_unique_up_to_global`) factoring `R` and intertwining `loheRHS`, (ii) general `R i j`
     equivariance on ALL unit states,
     (iii) base/routing-fiber preservation and `baseProj`/`fiberProj` commutation, AND (iv) explicit
     base confinement AND zero routing-fiber leakage `fiberProj (B j) (loheRHS z g) = 0` and
     `fiberProj (B i) (loheRHS (R i j z) (R i j g)) = 0`.

HARD BOUNDARY (do not round up):
- Proves exact Hilbert-space orthogonal bundle decomposition, spoke factorization, and
  base-invariant Lohe flow confinement. Does NOT claim that empirical multimodal neural encoders
  realize exact isometric spokes without measured distortion.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.BridgeLohe
import Foundation.Rung0_Substrate.OrthogonalHubFactorization
import Foundation.Rung0_Substrate.PlatonicSubspaceGeometry
import Foundation.Rung0_Substrate.PlatonicOscillatorBridge

namespace Foundation.Rung0.FiberBundle

open Foundation.Meta Foundation.Rung0
open Foundation.Rung0.OrthogonalHub
open Foundation.Rung0.PlatonicSubspace
open Foundation.Rung0.PlatonicOscillatorBridge
open scoped RealInnerProductSpace

local notation "ℍ" => Quaternion ℝ

/-! ## 1. Orthogonal Base vs. Routing-Fiber Decomposition `E = B ⊕ Bᗮ` -/

section BaseFiberSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (B : Submodule ℝ E) [B.HasOrthogonalProjection]

/-- Continuous linear map form of the orthogonal projection onto the base subspace `B`
(thin wrapper around Mathlib's `B.starProjection`). -/
noncomputable def baseProjCLM : E →L[ℝ] E := B.starProjection

/-- Continuous linear map form of the orthogonal projection onto the routing fiber `Bᗮ`. -/
noncomputable def fiberProjCLM : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - B.starProjection

/-- Orthogonal projection onto the base subspace `B` (viewed in `E`). -/
noncomputable def baseProj (x : E) : E := baseProjCLM B x

/-- Orthogonal projection onto the routing fiber `Bᗮ` (viewed in `E`). -/
noncomputable def fiberProj (x : E) : E := fiberProjCLM B x

/-- `fiberProj B x` unfolds to `x - baseProj B x`. -/
@[simp] theorem fiberProj_def (x : E) : fiberProj B x = x - baseProj B x := rfl

/-- The base projection lies in `B`. -/
theorem baseProj_mem (x : E) : baseProj B x ∈ B := by
  change B.starProjection x ∈ B
  rw [Submodule.starProjection_apply]
  exact (B.orthogonalProjection x).2

/-- The routing-fiber projection lies in `Bᗮ`. -/
theorem fiberProj_mem (x : E) : fiberProj B x ∈ Bᗮ :=
  Submodule.sub_starProjection_mem_orthogonal x

/-- Exact additive decomposition `baseProj B x + fiberProj B x = x`. -/
theorem base_add_fiber (x : E) : baseProj B x + fiberProj B x = x := by
  rw [fiberProj_def]
  abel

/-- Every base component is orthogonal to every routing-fiber component. -/
theorem inner_baseProj_fiberProj (x y : E) : inner ℝ (baseProj B x) (fiberProj B y) = 0 :=
  Submodule.inner_right_of_mem_orthogonal (baseProj_mem B x) (fiberProj_mem B y)

/-- `baseProj B` is additive. -/
theorem baseProj_add (x y : E) : baseProj B (x + y) = baseProj B x + baseProj B y :=
  map_add (baseProjCLM B) x y

/-- `baseProj B` preserves subtraction. -/
theorem baseProj_sub (x y : E) : baseProj B (x - y) = baseProj B x - baseProj B y :=
  map_sub (baseProjCLM B) x y

/-- `baseProj B` preserves scalar multiplication. -/
theorem baseProj_smul (c : ℝ) (x : E) : baseProj B (c • x) = c • baseProj B x :=
  map_smul (baseProjCLM B) c x

/-- `fiberProj B` is additive. -/
theorem fiberProj_add (x y : E) : fiberProj B (x + y) = fiberProj B x + fiberProj B y :=
  map_add (fiberProjCLM B) x y

/-- `fiberProj B` preserves subtraction. -/
theorem fiberProj_sub (x y : E) : fiberProj B (x - y) = fiberProj B x - fiberProj B y :=
  map_sub (fiberProjCLM B) x y

/-- `fiberProj B` preserves scalar multiplication. -/
theorem fiberProj_smul (c : ℝ) (x : E) : fiberProj B (c • x) = c • fiberProj B x :=
  map_smul (fiberProjCLM B) c x

/-- Uniqueness characterization: if `b ∈ B` and `x - b ∈ Bᗮ`, then `b = baseProj B x`. -/
theorem eq_baseProj_of_mem_of_sub_mem_orth {x b : E} (hb : b ∈ B) (horth : x - b ∈ Bᗮ) :
    b = baseProj B x := by
  have h1 : b - baseProj B x ∈ B := B.sub_mem hb (baseProj_mem B x)
  have h2 : b - baseProj B x ∈ Bᗮ := by
    have heq : b - baseProj B x = fiberProj B x - (x - b) := by
      rw [fiberProj_def]; abel
    rw [heq]
    exact Bᗮ.sub_mem (fiberProj_mem B x) horth
  have hinner : inner ℝ (b - baseProj B x) (b - baseProj B x) = 0 :=
    Submodule.inner_right_of_mem_orthogonal h1 h2
  rw [real_inner_self_eq_norm_sq] at hinner
  have hnorm : ‖b - baseProj B x‖ = 0 := sq_eq_zero_iff.mp hinner
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- **Routing-Fiber Orthogonal Projection Existence:** `[B.HasOrthogonalProjection]`
automatically induces `Bᗮ.HasOrthogonalProjection`. -/
theorem hasOrthogonalProjection_orthogonal : Bᗮ.HasOrthogonalProjection := by
  refine ⟨fun v => ⟨fiberProj B v, fiberProj_mem B v, ?_⟩⟩
  have hsub : v - fiberProj B v = baseProj B v := by rw [fiberProj_def]; abel
  rw [hsub, Submodule.mem_orthogonal]
  intro w hw
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (baseProj_mem B v) hw

/-- **Exact Bridge to Mathlib's `Bᗮ.starProjection`:**
`fiberProj B x` equals the canonical orthogonal projection `Bᗮ.starProjection x` onto the
routing fiber `Bᗮ` (enabling full access to Mathlib's `starProjection` API on `Bᗮ`). -/
theorem fiberProj_eq_orth_starProjection [Bᗮ.HasOrthogonalProjection] (x : E) :
    fiberProj B x = Bᗮ.starProjection x := by
  have hsub : x - fiberProj B x ∈ Bᗮᗮ := by
    have heq : x - fiberProj B x = baseProj B x := by rw [fiberProj_def]; abel
    rw [heq, Submodule.mem_orthogonal]
    intro w hw
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (baseProj_mem B x) hw
  exact eq_baseProj_of_mem_of_sub_mem_orth Bᗮ (fiberProj_mem B x) hsub

/-- `baseProj B x = x` if `x ∈ B`. -/
theorem baseProj_eq_self_of_mem {x : E} (hx : x ∈ B) : baseProj B x = x :=
  (eq_baseProj_of_mem_of_sub_mem_orth B hx (by rw [sub_self]; exact Bᗮ.zero_mem)).symm

/-- `baseProj B x = x` IF AND ONLY IF `x ∈ B`. -/
theorem baseProj_eq_self_iff (x : E) : baseProj B x = x ↔ x ∈ B := by
  constructor
  · intro h; rw [← h]; exact baseProj_mem B x
  · exact baseProj_eq_self_of_mem B

/-- A vector lies in the base subspace `B` iff its routing-fiber component vanishes. -/
theorem fiberProj_eq_zero_iff (x : E) : fiberProj B x = 0 ↔ x ∈ B := by
  constructor
  · intro h
    have hx : x = baseProj B x := sub_eq_zero.mp h
    rw [hx]
    exact baseProj_mem B x
  · intro hx
    rw [fiberProj_def, baseProj_eq_self_of_mem B hx, sub_self]

/-- **Pythagorean Base + Routing-Fiber Energy Split:**
`‖x‖² = ‖baseProj B x‖² + ‖fiberProj B x‖²`. -/
theorem pythagorean_base_fiber_energy (x : E) :
    ‖x‖ ^ 2 = ‖baseProj B x‖ ^ 2 + ‖fiberProj B x‖ ^ 2 := by
  conv_lhs => rw [← base_add_fiber B x]
  rw [norm_add_sq_real, inner_baseProj_fiberProj]
  ring

/-- **Pythagorean Base + Routing-Fiber Distance Split:**
`‖x - y‖² = ‖baseProj B x - baseProj B y‖² + ‖fiberProj B x - fiberProj B y‖²`. -/
theorem pythagorean_base_fiber_dist (x y : E) :
    ‖x - y‖ ^ 2 = ‖baseProj B x - baseProj B y‖ ^ 2 + ‖fiberProj B x - fiberProj B y‖ ^ 2 := by
  have h := pythagorean_base_fiber_energy B (x - y)
  rwa [baseProj_sub, fiberProj_sub] at h

/-- **1-Lipschitz Base Contraction:** `‖baseProj B x - baseProj B y‖ ≤ ‖x - y‖`
(standard orthogonal projection contraction, following from the Pythagorean distance split). -/
theorem baseProj_contraction (x y : E) :
    ‖baseProj B x - baseProj B y‖ ≤ ‖x - y‖ := by
  have hsq : ‖baseProj B x - baseProj B y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [pythagorean_base_fiber_dist B x y]
    linarith [sq_nonneg ‖fiberProj B x - fiberProj B y‖]
  nlinarith [norm_nonneg (baseProj B x - baseProj B y), norm_nonneg (x - y)]

/-- **1-Lipschitz Routing-Fiber Contraction:** `‖fiberProj B x - fiberProj B y‖ ≤ ‖x - y‖`. -/
theorem fiberProj_contraction (x y : E) :
    ‖fiberProj B x - fiberProj B y‖ ≤ ‖x - y‖ := by
  have hsq : ‖fiberProj B x - fiberProj B y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [pythagorean_base_fiber_dist B x y]
    linarith [sq_nonneg ‖baseProj B x - baseProj B y‖]
  nlinarith [norm_nonneg (fiberProj B x - fiberProj B y), norm_nonneg (x - y)]

/-- **Deterministic Orthogonal Truncation Error Identity (Operator Form):**
Upgrades `PlatonicSubspace.orthogonal_truncation_error_tradeoff` to `baseProj`/`fiberProj`:
  `‖baseProj B (s + n) - s‖² - ‖n‖² = ‖fiberProj B s‖² - ‖fiberProj B n‖²`. -/
theorem baseProj_truncation_error_tradeoff (s n : E) :
    ‖baseProj B (s + n) - s‖ ^ 2 - ‖n‖ ^ 2 =
      ‖fiberProj B s‖ ^ 2 - ‖fiberProj B n‖ ^ 2 := by
  have hs : baseProj B s + fiberProj B s = s := base_add_fiber B s
  have hn : baseProj B n + fiberProj B n = n := base_add_fiber B n
  have h := orthogonal_truncation_error_tradeoff
    (baseProj B s) (fiberProj B s) (baseProj B n) (fiberProj B n)
    (inner_baseProj_fiberProj B n s) (inner_baseProj_fiberProj B n n)
  rw [hs, hn, add_sub_cancel_left] at h
  rw [baseProj_add]
  exact h

/-- **Strict Deterministic Truncation Improvement Criterion (iff):**
Projecting a perturbed signal `s + n` onto the base subspace `B` strictly reduces Euclidean
error relative to the unprojected perturbation `‖n‖` IF AND ONLY IF the eliminated routing-fiber
perturbation norm exceeds the discarded routing-fiber signal norm:
  `‖baseProj B (s + n) - s‖ < ‖n‖ ↔ ‖fiberProj B s‖ < ‖fiberProj B n‖`. -/
theorem baseProj_truncation_improves_iff (s n : E) :
    ‖baseProj B (s + n) - s‖ < ‖n‖ ↔ ‖fiberProj B s‖ < ‖fiberProj B n‖ := by
  have hid := baseProj_truncation_error_tradeoff B s n
  have ha : 0 ≤ ‖baseProj B (s + n) - s‖ := norm_nonneg _
  have hb : 0 ≤ ‖n‖ := norm_nonneg _
  have hc : 0 ≤ ‖fiberProj B s‖ := norm_nonneg _
  have hd : 0 ≤ ‖fiberProj B n‖ := norm_nonneg _
  constructor
  · intro hlt
    have hsq : ‖baseProj B (s + n) - s‖ ^ 2 < ‖n‖ ^ 2 := by nlinarith
    have hsq' : ‖fiberProj B s‖ ^ 2 < ‖fiberProj B n‖ ^ 2 := by linarith
    nlinarith
  · intro hlt
    have hsq' : ‖fiberProj B s‖ ^ 2 < ‖fiberProj B n‖ ^ 2 := by nlinarith
    have hsq : ‖baseProj B (s + n) - s‖ ^ 2 < ‖n‖ ^ 2 := by linarith
    nlinarith

end BaseFiberSplit

/-! ## 2. Hub-Transport Base Invariance & Automatic Routing-Complement Split -/

section HubBaseTransport

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Base preservation equivalence: `Submodule.map R.toLinearMap B₁ = B₂` iff `∀ x, x ∈ B₁ ↔ R x ∈ B₂`. -/
theorem map_eq_iff_mem_iff (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂) :
    Submodule.map R.toLinearMap B₁ = B₂ ↔ ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂ := by
  constructor
  · intro h x
    rw [← h, Submodule.mem_map]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have heq : y = x := R.injective hyx
      rwa [← heq]
  · intro h
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).mp hx
    · intro hy
      refine ⟨R.symm y, (h (R.symm y)).mpr (by simpa using hy), by simp⟩

/-- **Automatic Routing-Fiber Invariance:**
If a linear isometry `R : E₁ ≃ₗᵢ[ℝ] E₂` maps base `B₁` onto base `B₂`, then `R`
AUTOMATICALLY maps the orthogonal routing fiber `B₁ᗮ` onto `B₂ᗮ`. -/
theorem linearIsometryEquiv_maps_routing_fiber
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) :
    ∀ x : E₁, x ∈ B₁ᗮ ↔ R x ∈ B₂ᗮ := by
  intro x
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro hx u hu
    have hpre : R.symm u ∈ B₁ := (hBase (R.symm u)).mpr (by simpa using hu)
    have h0 := hx (R.symm u) hpre
    calc inner ℝ u (R x) = inner ℝ (R (R.symm u)) (R x) := by simp
      _ = inner ℝ (R.symm u) x := R.inner_map_map _ _
      _ = 0 := h0
  · intro hRx u hu
    have hu2 : R u ∈ B₂ := (hBase u).mp hu
    calc inner ℝ u x = inner ℝ (R u) (R x) := (R.inner_map_map u x).symm
      _ = 0 := hRx (R u) hu2

/-- **Automatic Transfer of `HasOrthogonalProjection` Across Linear Isometries:**
If `R : E₁ ≃ₗᵢ[ℝ] E₂` maps `B₁` onto `B₂` and `B₁` admits orthogonal projection, then `B₂`
automatically admits orthogonal projection (no completeness assumption required!). -/
theorem hasOrthogonalProjection_of_linearIsometryEquiv_map
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    [B₁.HasOrthogonalProjection]
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) :
    B₂.HasOrthogonalProjection := by
  refine ⟨fun y => ?_⟩
  refine ⟨R (baseProj B₁ (R.symm y)), (hBase _).mp (baseProj_mem B₁ _), ?_⟩
  have horth : R (fiberProj B₁ (R.symm y)) ∈ B₂ᗮ :=
    (linearIsometryEquiv_maps_routing_fiber R B₁ B₂ hBase (fiberProj B₁ (R.symm y))).mp
      (fiberProj_mem B₁ (R.symm y))
  have heq : y - R (baseProj B₁ (R.symm y)) = R (fiberProj B₁ (R.symm y)) := by
    rw [fiberProj_def, map_sub, R.apply_symm_apply]
  rwa [heq]

/-- **Commutation of Hub Transport with Base Projection:**
If `R : E₁ ≃ₗᵢ[ℝ] E₂` maps `B₁` onto `B₂`, then `R (baseProj B₁ x) = baseProj B₂ (R x)`.
(Note: `[B₂.HasOrthogonalProjection]` can always be derived from `[B₁.HasOrthogonalProjection]`
via `hasOrthogonalProjection_of_linearIsometryEquiv_map`; standard Hilbert-space equivariance of
`starProjection` packaged in the `hBase` membership form.) -/
theorem linearIsometryEquiv_comm_baseProj
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    [B₁.HasOrthogonalProjection] [B₂.HasOrthogonalProjection]
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) (x : E₁) :
    R (baseProj B₁ x) = baseProj B₂ (R x) := by
  have hb : R (baseProj B₁ x) ∈ B₂ := (hBase (baseProj B₁ x)).mp (baseProj_mem B₁ x)
  have horth : R x - R (baseProj B₁ x) ∈ B₂ᗮ := by
    rw [← map_sub]
    exact (linearIsometryEquiv_maps_routing_fiber R B₁ B₂ hBase (fiberProj B₁ x)).mp
      (fiberProj_mem B₁ x)
  exact eq_baseProj_of_mem_of_sub_mem_orth B₂ hb horth

/-- **Commutation of Hub Transport with Routing-Fiber Projection:**
If `R : E₁ ≃ₗᵢ[ℝ] E₂` maps `B₁` onto `B₂`, then `R (fiberProj B₁ x) = fiberProj B₂ (R x)`. -/
theorem linearIsometryEquiv_comm_fiberProj
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    [B₁.HasOrthogonalProjection] [B₂.HasOrthogonalProjection]
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) (x : E₁) :
    R (fiberProj B₁ x) = fiberProj B₂ (R x) := by
  rw [fiberProj_def, fiberProj_def, map_sub, linearIsometryEquiv_comm_baseProj R B₁ B₂ hBase x]

/-- Hub transport preserving base preserves base energy and routing-fiber energy separately. -/
theorem linearIsometryEquiv_preserves_base_fiber_energy
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    [B₁.HasOrthogonalProjection] [B₂.HasOrthogonalProjection]
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) (x : E₁) :
    ‖baseProj B₂ (R x)‖ ^ 2 = ‖baseProj B₁ x‖ ^ 2 ∧
    ‖fiberProj B₂ (R x)‖ ^ 2 = ‖fiberProj B₁ x‖ ^ 2 := by
  rw [← linearIsometryEquiv_comm_baseProj R B₁ B₂ hBase x,
      ← linearIsometryEquiv_comm_fiberProj R B₁ B₂ hBase x,
      R.norm_map, R.norm_map]
  exact ⟨rfl, rfl⟩

/-- Explicit induced linear isometry equivalence on the base subspace `B₁ ≃ₗᵢ[ℝ] B₂`
(restriction of `R` to `B₁` and `B₂`, packaging Mathlib's submodule map restriction). -/
noncomputable def baseEquivOfMap
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) : B₁ ≃ₗᵢ[ℝ] B₂ where
  toFun v := ⟨R v.1, (hBase v.1).mp v.2⟩
  invFun w := ⟨R.symm w.1, (hBase (R.symm w.1)).mpr (by simp [w.2])⟩
  map_add' _ _ := Subtype.ext (map_add R _ _)
  map_smul' _ _ := Subtype.ext (map_smul R _ _)
  left_inv v := Subtype.ext (R.symm_apply_apply v.1)
  right_inv w := Subtype.ext (R.apply_symm_apply w.1)
  norm_map' v := R.norm_map v.1

@[simp] theorem baseEquivOfMap_apply
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) (v : B₁) :
    (baseEquivOfMap R B₁ B₂ hBase v).1 = R v.1 := rfl

@[simp] theorem baseEquivOfMap_symm_apply
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) (w : B₂) :
    ((baseEquivOfMap R B₁ B₂ hBase).symm w).1 = R.symm w.1 := rfl

/-- Explicit induced linear isometry equivalence on the routing fiber `B₁ᗮ ≃ₗᵢ[ℝ] B₂ᗮ`. -/
noncomputable def fiberEquivOfMap
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) : B₁ᗮ ≃ₗᵢ[ℝ] B₂ᗮ :=
  baseEquivOfMap R B₁ᗮ B₂ᗮ (linearIsometryEquiv_maps_routing_fiber R B₁ B₂ hBase)

@[simp] theorem fiberEquivOfMap_apply
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) (v : B₁ᗮ) :
    (fiberEquivOfMap R B₁ B₂ hBase v).1 = R v.1 := rfl

@[simp] theorem fiberEquivOfMap_symm_apply
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) (w : B₂ᗮ) :
    ((fiberEquivOfMap R B₁ B₂ hBase).symm w).1 = R.symm w.1 := rfl

/-- Ties `fiberEquivOfMap` directly to `linearIsometryEquiv_comm_fiberProj`. -/
theorem fiberEquivOfMap_fiberProj
    (R : E₁ ≃ₗᵢ[ℝ] E₂) (B₁ : Submodule ℝ E₁) (B₂ : Submodule ℝ E₂)
    [B₁.HasOrthogonalProjection] [B₂.HasOrthogonalProjection]
    (hBase : ∀ x : E₁, x ∈ B₁ ↔ R x ∈ B₂) (x : E₁) :
    fiberEquivOfMap R B₁ B₂ hBase ⟨fiberProj B₁ x, fiberProj_mem B₁ x⟩ =
      ⟨fiberProj B₂ (R x), fiberProj_mem B₂ (R x)⟩ := by
  ext
  exact linearIsometryEquiv_comm_fiberProj R B₁ B₂ hBase x

end HubBaseTransport

/-! ## 3. Multi-Modal Spoke Consistency (Heterogeneous Base & Ambient Base+Fiber Bundles) -/

section MultimodalSpokes

section LoheSubmoduleBridge

/-- **Subtype-vs-Ambient Bridge for `loheVelocity`:**
For any submodule `B : Submodule ℝ E`, intrinsic `loheVelocity` computed on the subtype `B`
with the induced inner product coerces identically to ambient `loheVelocity` in `E`
(giving base confinement of ambient `loheVelocity` for free). -/
theorem coe_loheVelocity_submodule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Submodule ℝ E) (z g : B) :
    ((loheVelocity z g : B) : E) = loheVelocity z.1 g.1 := by
  unfold loheVelocity tangentProj
  simp only [Submodule.coe_neg, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_inner]

/-- **Non-Surjective Linear-Isometry Equivariance for `loheVelocity`:**
Any isometric embedding `π : H →ₗᵢ[ℝ] E` (need NOT be surjective!) strictly intertwines
intrinsic `loheVelocity` on `H` with ambient `loheVelocity` in `E`. -/
theorem loheVelocity_linearIsometry
    {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : H →ₗᵢ[ℝ] E) (z g : H) :
    π (loheVelocity z g) = loheVelocity (π z) (π g) := by
  unfold loheVelocity tangentProj
  rw [map_neg, map_sub, map_smul, π.inner_map_map]

end LoheSubmoduleBridge

section HeterogeneousSpokes

variable {ι H : Type*} {E : ι → Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [∀ m, NormedAddCommGroup (E m)] [∀ m, InnerProductSpace ℝ (E m)]

/-- The embedded base manifold of modality `m` under isometric spoke `π m : H →ₗᵢ[ℝ] E m`. -/
def spokeBase (π : ∀ m : ι, H →ₗᵢ[ℝ] E m) (m : ι) : Submodule ℝ (E m) :=
  LinearMap.range (π m).toLinearMap

/-- Canonical linear isometry equivalence `H ≃ₗᵢ[ℝ] spokeBase π m` induced by spoke `π m`. -/
noncomputable def spokeBaseEquiv (π : ∀ m : ι, H →ₗᵢ[ℝ] E m) (m : ι) :
    H ≃ₗᵢ[ℝ] spokeBase π m :=
  (π m).equivRange

/-- Induced pairwise cross-modal base translator `T m n : spokeBase π n ≃ₗᵢ[ℝ] spokeBase π m`
(encodes modality `n` into canonical hub `H` via `(π n)⁻¹` and decodes into modality `m` via `π m`). -/
noncomputable def spokeTranslator (π : ∀ m : ι, H →ₗᵢ[ℝ] E m) (m n : ι) :
    spokeBase π n ≃ₗᵢ[ℝ] spokeBase π m :=
  (spokeBaseEquiv π n).symm.trans (spokeBaseEquiv π m)

/-- **Derived Orthogonal Projection on Heterogeneous Spoke Bases:**
When the shared hub `H` is complete (`[CompleteSpace H]`), every modality's embedded base
`spokeBase π m = range (π m)` is a complete subspace of `E m` and therefore automatically admits
orthogonal base/fiber projections `baseProj (spokeBase π m)` and `fiberProj (spokeBase π m)`.
(Note: the complementary routing fibers `(spokeBase π m)ᗮ` live in heterogeneous spaces `E m`,
may have different dimensions across `m`, and are NOT generally isometric across modalities.) -/
theorem hasOrthogonalProjection_spokeBase [CompleteSpace H]
    (π : ∀ m : ι, H →ₗᵢ[ℝ] E m) (m : ι) :
    (spokeBase π m).HasOrthogonalProjection := by
  have hcomp : IsComplete ((spokeBase π m : Submodule ℝ (E m)) : Set (E m)) := by
    have hrange : ((spokeBase π m : Submodule ℝ (E m)) : Set (E m)) = Set.range (π m) := by
      ext y; rfl
    rw [hrange]
    exact (π m).isometry.isUniformInducing.isComplete_range
  haveI : CompleteSpace (spokeBase π m) := completeSpace_coe_iff_isComplete.mpr hcomp
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (spokeBase π m)

/-- **Heterogeneous Multi-Modal Spoke Consistency Theorem:**
Given isometric spoke embeddings `π m : H →ₗᵢ[ℝ] E m` of a shared hub `H` into heterogeneous
modality spaces `E m`, the induced pairwise cross-modal base translators
`T m n = spokeTranslator π m n : spokeBase π n ≃ₗᵢ[ℝ] spokeBase π m`:
1. Map every hub anchor `π n h ↦ π m h`, and are **UNIQUELY DETERMINED among ALL functions**
   `f : spokeBase π n → spokeBase π m` satisfying this anchor condition.
2. Satisfy exact **inverse consistency** (`T n m = (T m n).symm`) and **zero triangle holonomy**.
3. Preserve all hub **Gram inner products** `⟪π m h₁, π m h₂⟫ = ⟪h₁, h₂⟫` (hence also cross-modal
   Gram equality and translator inner-product preservation).
4. **Intertwine BOTH hub-to-ambient and cross-modal ambient `loheVelocity`**:
   `π m (loheVelocity h₁ h₂) = loheVelocity (π m h₁) (π m h₂)` and
   `(T m n (loheVelocity z g)).1 = loheVelocity (T m n z).1 (T m n g).1`.
*(Scope note: this theorem governs the shared base `spokeBase π m`; heterogeneous routing fibers
`(spokeBase π m)ᗮ` can have distinct dimensions across modalities and are not transported here.)* -/
theorem heterogeneous_spoke_consistency
    (π : ∀ m : ι, H →ₗᵢ[ℝ] E m) :
    (∀ m n (h : H), (spokeTranslator π m n (spokeBaseEquiv π n h)).1 = π m h) ∧
    (∀ m n (f : spokeBase π n → spokeBase π m),
      (∀ h : H, (f (spokeBaseEquiv π n h)).1 = π m h) → f = spokeTranslator π m n) ∧
    (∀ m n, spokeTranslator π n m = (spokeTranslator π m n).symm) ∧
    (∀ i j k,
      ((spokeTranslator π k i).trans (spokeTranslator π j k)).trans (spokeTranslator π i j) =
        LinearIsometryEquiv.refl ℝ (spokeBase π i)) ∧
    (∀ m (h₁ h₂ : H), inner ℝ (π m h₁) (π m h₂) = inner ℝ h₁ h₂) ∧
    (∀ m n (h₁ h₂ : H), inner ℝ (π m h₁) (π m h₂) = inner ℝ (π n h₁) (π n h₂)) ∧
    (∀ m n (x y : spokeBase π n),
      inner ℝ (spokeTranslator π m n x) (spokeTranslator π m n y) = inner ℝ x y) ∧
    (∀ m (h₁ h₂ : H), π m (loheVelocity h₁ h₂) = loheVelocity (π m h₁) (π m h₂)) ∧
    (∀ m n (z g : spokeBase π n),
      (spokeTranslator π m n (loheVelocity z g)).1 =
        loheVelocity (spokeTranslator π m n z).1 (spokeTranslator π m n g).1) := by
  have hanchor : ∀ m n (h : H), (spokeTranslator π m n (spokeBaseEquiv π n h)).1 = π m h := by
    intro m n h
    unfold spokeTranslator spokeBaseEquiv
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    exact rfl
  refine ⟨hanchor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n f hf
    funext x
    obtain ⟨h, hh⟩ : ∃ h : H, spokeBaseEquiv π n h = x :=
      ⟨(spokeBaseEquiv π n).symm x, (spokeBaseEquiv π n).apply_symm_apply x⟩
    rw [← hh]
    exact Subtype.ext ((hf h).trans (hanchor m n h).symm)
  · intro m n
    ext x
    simp [spokeTranslator]
  · intro i j k
    ext x
    simp [spokeTranslator]
  · intro m h₁ h₂
    exact (π m).inner_map_map h₁ h₂
  · intro m n h₁ h₂
    rw [(π m).inner_map_map, (π n).inner_map_map]
  · intro m n x y
    exact (spokeTranslator π m n).inner_map_map x y
  · intro m h₁ h₂
    exact loheVelocity_linearIsometry (π m) h₁ h₂
  · intro m n z g
    rw [loheVelocity_linearIsometryEquiv (spokeTranslator π m n) z g]
    exact coe_loheVelocity_submodule (spokeBase π m)
      (spokeTranslator π m n z) (spokeTranslator π m n g)

end HeterogeneousSpokes

section AmbientSpokes

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise translator induced by ambient spoke isometries `π : ι → (E ≃ₗᵢ[ℝ] E)`:
encodes modality `n` into the hub via `(π n).symm` and decodes into modality `m` via `π m`. -/
noncomputable def spokePair (π : ι → (E ≃ₗᵢ[ℝ] E)) (m n : ι) : E ≃ₗᵢ[ℝ] E :=
  (π n).symm.trans (π m)

/-- **Forward Spoke Bundle Base/Fiber Transport (`spokePair_preserves_base_fiber`):**
Given ambient spoke isometries `π : ι → (E ≃ₗᵢ[ℝ] E)`, a hub base subspace `B_H` admitting
orthogonal projection (`[B_H.HasOrthogonalProjection]`), and modality bases `B m` matching
`π m` (`∀ m x, x ∈ B_H ↔ π m x ∈ B m`):
1. Every modality base `B m` **automatically inherits** `(B m).HasOrthogonalProjection` from `B_H`
   (no per-modality projection assumption required!).
2. The spoke-defined pairwise maps `R := spokePair π` satisfy `IsExactIsometryHub R`,
   `IsSymmConsistent R`, and `HasTrivialIsometryTriangles R` (by construction from `π`).
3. Every `R m n` preserves both base `B n ↔ B m` and routing fiber `(B n)ᗮ ↔ (B m)ᗮ`,
   commutes with both `baseProj` and `fiberProj`, and intertwines `loheVelocity`.
*(For the non-circular converse starting from arbitrary pairwise `R`, see
`ambient_hub_base_fiber_factorization` below.)* -/
theorem spokePair_preserves_base_fiber
    (π : ι → (E ≃ₗᵢ[ℝ] E))
    (B_H : Submodule ℝ E) [B_H.HasOrthogonalProjection]
    (B : ι → Submodule ℝ E)
    (hB : ∀ m x, x ∈ B_H ↔ π m x ∈ B m) :
    (∀ m, (B m).HasOrthogonalProjection) ∧
    IsExactIsometryHub (spokePair π) ∧
    IsSymmConsistent (spokePair π) ∧
    HasTrivialIsometryTriangles (spokePair π) ∧
    (∀ m n x, x ∈ B n ↔ spokePair π m n x ∈ B m) ∧
    (∀ m n x, x ∈ (B n)ᗮ ↔ spokePair π m n x ∈ (B m)ᗮ) ∧
    (∀ m n,
      haveI := hasOrthogonalProjection_of_linearIsometryEquiv_map (π n) B_H (B n) (hB n)
      haveI := hasOrthogonalProjection_of_linearIsometryEquiv_map (π m) B_H (B m) (hB m)
      ∀ x : E,
        spokePair π m n (baseProj (B n) x) = baseProj (B m) (spokePair π m n x) ∧
        spokePair π m n (fiberProj (B n) x) = fiberProj (B m) (spokePair π m n x)) ∧
    (∀ m n (z g : E),
      spokePair π m n (loheVelocity z g) =
        loheVelocity (spokePair π m n z) (spokePair π m n g)) := by
  have hProj : ∀ m, (B m).HasOrthogonalProjection :=
    fun m => hasOrthogonalProjection_of_linearIsometryEquiv_map (π m) B_H (B m) (hB m)
  have hExact : IsExactIsometryHub (spokePair π) := by
    refine ⟨fun m => (π m).symm, fun m n => ?_⟩
    ext x; simp [spokePair]
  have hSymm : IsSymmConsistent (spokePair π) := by
    intro m n; ext x; simp [spokePair]
  have hTri : HasTrivialIsometryTriangles (spokePair π) := by
    intro i j k; ext x; simp [spokePair]
  have hBasePair : ∀ m n x, x ∈ B n ↔ spokePair π m n x ∈ B m := by
    intro m n x
    have h1 : x ∈ B n ↔ (π n).symm x ∈ B_H := by
      simpa using (hB n ((π n).symm x)).symm
    have h2 : (π n).symm x ∈ B_H ↔ π m ((π n).symm x) ∈ B m := hB m ((π n).symm x)
    simpa [spokePair] using h1.trans h2
  have hFiberPair : ∀ m n x, x ∈ (B n)ᗮ ↔ spokePair π m n x ∈ (B m)ᗮ :=
    fun m n => linearIsometryEquiv_maps_routing_fiber (spokePair π m n) (B n) (B m) (hBasePair m n)
  refine ⟨hProj, hExact, hSymm, hTri, hBasePair, hFiberPair, ?_, ?_⟩
  · intro m n x
    haveI := hProj n
    haveI := hProj m
    exact ⟨linearIsometryEquiv_comm_baseProj (spokePair π m n) (B n) (B m) (hBasePair m n) x,
           linearIsometryEquiv_comm_fiberProj (spokePair π m n) (B n) (B m) (hBasePair m n) x⟩
  · intro m n z g
    exact loheVelocity_linearIsometryEquiv (spokePair π m n) z g

/-- **Global O(E) Uniqueness of Hub Factorizations (`hub_unique_up_to_global`):**
Any two hub factorizations `U, U' : ι → (E ≃ₗᵢ[ℝ] E)` of the same pairwise transition family `R`
(`R m n = (U n).trans (U m).symm = (U' n).trans (U' m).symm`) differ by a single global
post-composition `V := (U m₀).symm.trans (U' m₀) : E ≃ₗᵢ[ℝ] E` independent of `m`:
  `∀ m, U' m = (U m).trans ((U m₀).symm.trans (U' m₀))`. -/
theorem hub_unique_up_to_global
    (R : ι → ι → (E ≃ₗᵢ[ℝ] E))
    (U U' : ι → (E ≃ₗᵢ[ℝ] E))
    (hU : ∀ m n, R m n = (U n).trans (U m).symm)
    (hU' : ∀ m n, R m n = (U' n).trans (U' m).symm) (m₀ : ι) :
    ∀ m, U' m = (U m).trans ((U m₀).symm.trans (U' m₀)) := by
  intro m
  apply LinearIsometryEquiv.ext
  intro x
  have h := congrArg (fun T => T x) ((hU m₀ m).symm.trans (hU' m₀ m))
  simp only [LinearIsometryEquiv.trans_apply] at h ⊢
  rw [h, LinearIsometryEquiv.apply_symm_apply]

/-- **Non-Circular Converse — Ambient Hub & Base/Routing-Fiber Factorization (`ambient_hub_base_fiber_factorization`):**
Given ANY arbitrary family of pairwise linear isometries `R : ι → ι → (E ≃ₗᵢ[ℝ] E)` satisfying
inverse consistency (`IsSymmConsistent R`) and zero triangle holonomy (`HasTrivialIsometryTriangles R`),
an `R`-invariant family of modality bases `B : ι → Submodule ℝ E` (`∀ m n x, x ∈ B n ↔ R m n x ∈ B m`),
and a SINGLE reference modality `m₀ : ι` whose base admits orthogonal projection
(`[(B m₀).HasOrthogonalProjection]`):
1. Every modality base `B m` **automatically inherits** `(B m).HasOrthogonalProjection` from `m₀`.
2. There exist a hub `U : ι → (E ≃ₗᵢ[ℝ] E)` (unique up to global post-composition in `O(E)` by
   `hub_unique_up_to_global`) and a shared hub base `B_H : Submodule ℝ E`
   (`B_H.HasOrthogonalProjection`) such that:
   - `∀ m n, R m n = (U n).trans (U m).symm` (exact hub factorization),
   - `∀ m x, x ∈ B m ↔ U m x ∈ B_H` (every modality base maps onto the SAME hub base `B_H`),
   - `∀ m n x, x ∈ (B n)ᗮ ↔ R m n x ∈ (B m)ᗮ` (automatic routing-fiber transport),
   - `R m n` commutes with `baseProj` and `fiberProj` across all modality pairs `(m, n)`,
   - `U m` commutes with `baseProj` and `fiberProj` into the shared hub base `B_H`, and
   - `R m n` intertwines ambient `loheVelocity` across all modality pairs `(m, n)`. -/
theorem ambient_hub_base_fiber_factorization
    (R : ι → ι → (E ≃ₗᵢ[ℝ] E))
    (hsymm : IsSymmConsistent R)
    (htri : HasTrivialIsometryTriangles R)
    (B : ι → Submodule ℝ E)
    (hBase : ∀ m n x, x ∈ B n ↔ R m n x ∈ B m)
    (m₀ : ι) [(B m₀).HasOrthogonalProjection] :
    (∀ m, (B m).HasOrthogonalProjection) ∧
    ∃ (U : ι → (E ≃ₗᵢ[ℝ] E)) (B_H : Submodule ℝ E) (_ : B_H.HasOrthogonalProjection),
      (∀ m n, R m n = (U n).trans (U m).symm) ∧
      (∀ m x, x ∈ B m ↔ U m x ∈ B_H) ∧
      (∀ m n x, x ∈ (B n)ᗮ ↔ R m n x ∈ (B m)ᗮ) ∧
      (∀ m n,
        haveI := hasOrthogonalProjection_of_linearIsometryEquiv_map (R n m₀) (B m₀) (B n) (hBase n m₀)
        haveI := hasOrthogonalProjection_of_linearIsometryEquiv_map (R m m₀) (B m₀) (B m) (hBase m m₀)
        ∀ x : E,
          R m n (baseProj (B n) x) = baseProj (B m) (R m n x) ∧
          R m n (fiberProj (B n) x) = fiberProj (B m) (R m n x)) ∧
      (∀ m,
        haveI := hasOrthogonalProjection_of_linearIsometryEquiv_map (R m m₀) (B m₀) (B m) (hBase m m₀)
        ∀ x : E,
          U m (baseProj (B m) x) = baseProj B_H (U m x) ∧
          U m (fiberProj (B m) x) = fiberProj B_H (U m x)) ∧
      (∀ m n (z g : E),
        R m n (loheVelocity z g) = loheVelocity (R m n z) (R m n g)) := by
  haveI : Nonempty ι := ⟨m₀⟩
  have hProj : ∀ m, (B m).HasOrthogonalProjection :=
    fun m => hasOrthogonalProjection_of_linearIsometryEquiv_map (R m m₀) (B m₀) (B m) (hBase m m₀)
  obtain ⟨U, hU⟩ := (exactIsometryHub_iff_symm_and_triangle R).mpr ⟨hsymm, htri⟩
  let B_H : Submodule ℝ E := Submodule.map (U m₀).toLinearMap (B m₀)
  have hBm₀_H : ∀ x : E, x ∈ B m₀ ↔ U m₀ x ∈ B_H :=
    (map_eq_iff_mem_iff (U m₀) (B m₀) B_H).mp rfl
  have hProjH : B_H.HasOrthogonalProjection :=
    hasOrthogonalProjection_of_linearIsometryEquiv_map (U m₀) (B m₀) B_H hBm₀_H
  have hBU : ∀ m x, x ∈ B m ↔ U m x ∈ B_H := by
    intro m x
    have h1 : x ∈ B m ↔ R m₀ m x ∈ B m₀ := hBase m₀ m x
    have h2 : R m₀ m x ∈ B m₀ ↔ U m₀ (R m₀ m x) ∈ B_H := hBm₀_H (R m₀ m x)
    have h3 : U m₀ (R m₀ m x) = U m x := by
      rw [hU m₀ m, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    simpa [h3] using h1.trans h2
  have hFiber : ∀ m n x, x ∈ (B n)ᗮ ↔ R m n x ∈ (B m)ᗮ :=
    fun m n => linearIsometryEquiv_maps_routing_fiber (R m n) (B n) (B m) (hBase m n)
  refine ⟨hProj, U, B_H, hProjH, hU, hBU, hFiber, ?_, ?_, ?_⟩
  · intro m n x
    haveI := hProj n
    haveI := hProj m
    exact ⟨linearIsometryEquiv_comm_baseProj (R m n) (B n) (B m) (hBase m n) x,
           linearIsometryEquiv_comm_fiberProj (R m n) (B n) (B m) (hBase m n) x⟩
  · intro m x
    haveI := hProj m
    haveI := hProjH
    exact ⟨linearIsometryEquiv_comm_baseProj (U m) (B m) B_H (hBU m) x,
           linearIsometryEquiv_comm_fiberProj (U m) (B m) B_H (hBU m) x⟩
  · intro m n z g
    exact loheVelocity_linearIsometryEquiv (R m n) z g

/-- Choice-free transported base family `transportedBase R j₀ B₀ i := map (R i j₀) B₀`.
Depends only on `(R, j₀, B₀)`, independent of any hub choice `U`. -/
def transportedBase
    (R : ι → ι → (E ≃ₗᵢ[ℝ] E)) (j₀ : ι) (B₀ : Submodule ℝ E) (i : ι) : Submodule ℝ E :=
  Submodule.map (R i j₀).toLinearMap B₀

/-- Under inverse consistency and zero triangle holonomy, `transportedBase R j₀ B₀` satisfies
`transportedBase R j₀ B₀ j₀ = B₀` and is `R`-invariant across all pairs `(i, j)`. -/
theorem transportedBase_invariant
    (R : ι → ι → (E ≃ₗᵢ[ℝ] E))
    (hsymm : IsSymmConsistent R)
    (htri : HasTrivialIsometryTriangles R)
    (j₀ : ι) (B₀ : Submodule ℝ E) :
    transportedBase R j₀ B₀ j₀ = B₀ ∧
    ∀ i j x, x ∈ transportedBase R j₀ B₀ j ↔ R i j x ∈ transportedBase R j₀ B₀ i := by
  haveI : Nonempty ι := ⟨j₀⟩
  obtain ⟨U, hU⟩ := (exactIsometryHub_iff_symm_and_triangle R).mpr ⟨hsymm, htri⟩
  have hdiag : R j₀ j₀ = LinearIsometryEquiv.refl ℝ E := by
    rw [hU j₀ j₀]; ext x; simp
  have hself : transportedBase R j₀ B₀ j₀ = B₀ := by
    ext y
    simp [transportedBase, hdiag]
    rfl
  have hinv : ∀ i j x, x ∈ transportedBase R j₀ B₀ j ↔ R i j x ∈ transportedBase R j₀ B₀ i := by
    intro i j x
    have hcomp : (R j j₀).trans (R i j) = R i j₀ := by
      rw [hU j j₀, hU i j, hU i j₀]; ext y; simp
    have hj : ∀ y, y ∈ B₀ ↔ R j j₀ y ∈ transportedBase R j₀ B₀ j :=
      (map_eq_iff_mem_iff (R j j₀) B₀ (transportedBase R j₀ B₀ j)).mp rfl
    have hi : ∀ y, y ∈ B₀ ↔ R i j₀ y ∈ transportedBase R j₀ B₀ i :=
      (map_eq_iff_mem_iff (R i j₀) B₀ (transportedBase R j₀ B₀ i)).mp rfl
    have h1 : x ∈ transportedBase R j₀ B₀ j ↔ (R j j₀).symm x ∈ B₀ := by
      simpa using (hj ((R j j₀).symm x)).symm
    have h2 : (R j j₀).symm x ∈ B₀ ↔ R i j₀ ((R j j₀).symm x) ∈ transportedBase R j₀ B₀ i :=
      hi ((R j j₀).symm x)
    have h3 : R i j₀ ((R j j₀).symm x) = R i j x := by
      rw [← hcomp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    simpa [h3] using h1.trans h2
  exact ⟨hself, hinv⟩

end AmbientSpokes

end MultimodalSpokes

/-! ## 4. Spine-Rooted Quaternion Base/Fiber Lohe Preservation (`root := .rooted`) -/

section SpineQuaternionBundle

/-- **Base-Manifold Closure of Spine-Rooted `loheRHS` (Zero Routing-Fiber Leakage):**
On `ℍ ≅ ℝ⁴` (unit sphere `S³ ≅ SU(2)`), using Foundation's gradient-descent convention
`loheRHS z g = -tangentProj z g` (`BridgeLohe.lean`), whenever a unit state `z ∈ B`
(`⟪z, z⟫ = 1`) and ambient gradient `g ∈ B` lie in a base subspace `B : Submodule ℝ ℍ`,
the spine-rooted `loheRHS z g` remains strictly inside `B`, with IDENTICALLY ZERO
routing-fiber leakage: `fiberProj B (loheRHS z g) = 0`.
*(Non-vacuity: satisfiable whenever `B ≠ ⊥`; vacuous at `B = ⊥` since `0` is not unit.)* -/
theorem loheRHS_mem_base_and_zero_fiber_leakage
    (B : Submodule ℝ ℍ)
    {z g : ℍ} (hz : inner ℝ z z = 1) (hzB : z ∈ B) (hgB : g ∈ B) :
    loheRHS z g ∈ B ∧ fiberProj B (loheRHS z g) = 0 := by
  have hmem : loheRHS z g ∈ B := by
    rw [loheRHS_eq_neg_tangentProj hz]
    unfold tangentProj
    exact B.neg_mem (B.sub_mem hgB (B.smul_mem (inner ℝ g z) hzB))
  exact ⟨hmem, (fiberProj_eq_zero_iff B (loheRHS z g)).mpr hmem⟩

/-- Concrete proper-subspace non-vacuity witness for `loheRHS_mem_base_and_zero_fiber_leakage`
at the 2D base `B = span ℝ {1, ⟨0, 1, 0, 0⟩} ⊊ ℍ` (so the routing fiber `Bᗮ` is genuinely
non-trivial, witnessed by `⟨0, 0, 1, 0⟩ ∈ Bᗮ` with `⟨0, 0, 1, 0⟩ ≠ 0`), at `z = 1`,
`g = ⟨0, 1, 0, 0⟩`, also recording the gradient-descent sign `⟪loheRHS 1 g, g⟫ = -1`. -/
theorem loheRHS_zero_fiber_leakage_witness :
    let z : ℍ := 1
    let g : ℍ := ⟨0, 1, 0, 0⟩
    let f : ℍ := ⟨0, 0, 1, 0⟩
    let B : Submodule ℝ ℍ := Submodule.span ℝ ({z, g} : Set ℍ)
    f ∈ Bᗮ ∧ f ≠ 0 ∧
    inner ℝ z z = 1 ∧ z ∈ B ∧ g ∈ B ∧
    loheRHS z g ≠ 0 ∧ inner ℝ (loheRHS z g) g = -1 ∧
    loheRHS z g ∈ B ∧ fiberProj B (loheRHS z g) = 0 := by
  intro z g f B
  have hf_orth : f ∈ Bᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [Quaternion.inner_def]; simp [z, f]
      · rw [Quaternion.inner_def]; simp [g, f]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : ℍ => q.imJ) h0
    change (1 : ℝ) = 0 at hc
    norm_num at hc
  have hz : inner ℝ z z = 1 := by rw [Quaternion.inner_self, map_one]
  have hzB : z ∈ B := Submodule.subset_span (by simp)
  have hgB : g ∈ B := Submodule.subset_span (by simp)
  have hval : loheRHS z g = -g := by
    ext <;> simp [loheRHS, su2Proj, z, g]
  have hne : loheRHS z g ≠ 0 := by
    intro h0
    rw [hval] at h0
    have hcomp := congrArg (fun q : ℍ => q.imI) h0
    change (-1 : ℝ) = 0 at hcomp
    norm_num at hcomp
  have hsign : inner ℝ (loheRHS z g) g = -1 := by
    rw [hval, inner_neg_left, Quaternion.inner_self]
    simp [g, Quaternion.normSq_def']
  obtain ⟨hmem, hzero⟩ := loheRHS_mem_base_and_zero_fiber_leakage B hz hzB hgB
  exact ⟨hf_orth, hf_ne, hz, hzB, hgB, hne, hsign, hmem, hzero⟩

/-- **Choice-Free Spine-Rooted Quaternion Hub Base/Fiber Lohe Preservation:**
Given any family of inverse-consistent, zero-holonomy `O(4)` linear isometries
`R : ι → ι → (ℍ ≃ₗᵢ[ℝ] ℍ)` (reflections included, preserving the unit sphere `S³ ≅ SU(2)`),
a reference model `j₀ : ι`, and a reference base subspace `B₀ : Submodule ℝ ℍ`, define the
choice-free transported base family `B := transportedBase R j₀ B₀` (`B i = map (R i j₀) B₀`,
with `B j₀ = B₀` and NO dependence on any chosen hub `U`). Then:
1. Every `R i j` preserves BOTH base subspaces (`B j ↔ B i`) AND routing fibers (`(B j)ᗮ ↔ (B i)ᗮ`)
   and commutes with BOTH `baseProj` and `fiberProj`.
2. Every `R i j` intertwines the spine-rooted `loheRHS` on ALL unit states `z ∈ S³` (regardless
   of subspace membership).
3. For any unit base state `z ∈ B j` and base gradient `g ∈ B j`, BOTH `loheRHS z g ∈ B j` and
   its transported image `loheRHS (R i j z) (R i j g) ∈ B i` have **explicitly zero routing-fiber
   leakage**: `fiberProj (B j) (loheRHS z g) = 0` and `fiberProj (B i) (loheRHS (R i j z) (R i j g)) = 0`.
4. There exists a hub `U : ι → (ℍ ≃ₗᵢ[ℝ] ℍ)` (unique up to global `O(4)` post-composition by
   `hub_unique_up_to_global`) factoring `R i j = (U j).trans (U i).symm`, mapping every `B i` onto
   the shared hub base `Submodule.map (U j₀).toLinearMap B₀`, and intertwining `loheRHS` through
   both `U i` and `R i j = (U i)⁻¹ ∘ U j`. -/
theorem quaternion_hub_base_fiber_loheRHS
    {ι : Type*}
    (R : ι → ι → (ℍ ≃ₗᵢ[ℝ] ℍ))
    (hsymm : IsSymmConsistent R)
    (htri : HasTrivialIsometryTriangles R)
    (j₀ : ι) (B₀ : Submodule ℝ ℍ) :
    (transportedBase R j₀ B₀ j₀ = B₀) ∧
    (∀ i j x,
      (x ∈ transportedBase R j₀ B₀ j ↔ R i j x ∈ transportedBase R j₀ B₀ i) ∧
      (x ∈ (transportedBase R j₀ B₀ j)ᗮ ↔ R i j x ∈ (transportedBase R j₀ B₀ i)ᗮ) ∧
      R i j (baseProj (transportedBase R j₀ B₀ j) x) =
        baseProj (transportedBase R j₀ B₀ i) (R i j x) ∧
      R i j (fiberProj (transportedBase R j₀ B₀ j) x) =
        fiberProj (transportedBase R j₀ B₀ i) (R i j x)) ∧
    (∀ i j (z g : ℍ), inner ℝ z z = 1 →
      R i j (loheRHS z g) = loheRHS (R i j z) (R i j g)) ∧
    (∀ i j (z g : ℍ), inner ℝ z z = 1 →
      z ∈ transportedBase R j₀ B₀ j → g ∈ transportedBase R j₀ B₀ j →
      loheRHS z g ∈ transportedBase R j₀ B₀ j ∧
      fiberProj (transportedBase R j₀ B₀ j) (loheRHS z g) = 0 ∧
      loheRHS (R i j z) (R i j g) ∈ transportedBase R j₀ B₀ i ∧
      fiberProj (transportedBase R j₀ B₀ i) (loheRHS (R i j z) (R i j g)) = 0) ∧
    (∃ U : ι → (ℍ ≃ₗᵢ[ℝ] ℍ),
      (∀ i j, R i j = (U j).trans (U i).symm) ∧
      (∀ i x, x ∈ transportedBase R j₀ B₀ i ↔ U i x ∈ Submodule.map (U j₀).toLinearMap B₀) ∧
      (∀ i (z g : ℍ), inner ℝ z z = 1 →
        U i (loheRHS z g) = loheRHS (U i z) (U i g)) ∧
      (∀ i j (z g : ℍ), inner ℝ z z = 1 →
        R i j (loheRHS z g) = (U i).symm (loheRHS (U j z) (U j g)))) := by
  haveI : Nonempty ι := ⟨j₀⟩
  obtain ⟨hself, hBasePair⟩ := transportedBase_invariant R hsymm htri j₀ B₀
  have hFiberPair : ∀ i j x,
      x ∈ (transportedBase R j₀ B₀ j)ᗮ ↔ R i j x ∈ (transportedBase R j₀ B₀ i)ᗮ :=
    fun i j => linearIsometryEquiv_maps_routing_fiber (R i j)
      (transportedBase R j₀ B₀ j) (transportedBase R j₀ B₀ i) (hBasePair i j)
  have hGenEquiv : ∀ i j (z g : ℍ), inner ℝ z z = 1 →
      R i j (loheRHS z g) = loheRHS (R i j z) (R i j g) :=
    fun i j z g hz => loheRHS_equivariant_of_linearIsometryEquiv (R i j) g hz
  obtain ⟨U, hU, hUlohe, hRviaU⟩ := isometryHub_intertwines_loheRHS R hsymm htri
  have hBU : ∀ i x, x ∈ transportedBase R j₀ B₀ i ↔ U i x ∈ Submodule.map (U j₀).toLinearMap B₀ := by
    intro i x
    have h1 : x ∈ transportedBase R j₀ B₀ i ↔ R j₀ i x ∈ transportedBase R j₀ B₀ j₀ :=
      hBasePair j₀ i x
    rw [hself] at h1
    have h2 : R j₀ i x ∈ B₀ ↔ U j₀ (R j₀ i x) ∈ Submodule.map (U j₀).toLinearMap B₀ :=
      (map_eq_iff_mem_iff (U j₀) B₀ (Submodule.map (U j₀).toLinearMap B₀)).mp rfl (R j₀ i x)
    have h3 : U j₀ (R j₀ i x) = U i x := by
      rw [hU j₀ i, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    simpa [h3] using h1.trans h2
  refine ⟨hself, ?_, hGenEquiv, ?_, ⟨U, hU, hBU, hUlohe, hRviaU⟩⟩
  · intro i j x
    exact ⟨hBasePair i j x, hFiberPair i j x,
      linearIsometryEquiv_comm_baseProj (R i j) _ _ (hBasePair i j) x,
      linearIsometryEquiv_comm_fiberProj (R i j) _ _ (hBasePair i j) x⟩
  · intro i j z g hz hzB hgB
    obtain ⟨hloc, hloc0⟩ :=
      loheRHS_mem_base_and_zero_fiber_leakage (transportedBase R j₀ B₀ j) hz hzB hgB
    have hRz : inner ℝ (R i j z) (R i j z) = 1 := by rw [(R i j).inner_map_map, hz]
    have hRzB : R i j z ∈ transportedBase R j₀ B₀ i := (hBasePair i j z).mp hzB
    have hRgB : R i j g ∈ transportedBase R j₀ B₀ i := (hBasePair i j g).mp hgB
    obtain ⟨hdest, hdest0⟩ :=
      loheRHS_mem_base_and_zero_fiber_leakage (transportedBase R j₀ B₀ i) hRz hRzB hRgB
    exact ⟨hloc, hloc0, hdest, hdest0⟩

end SpineQuaternionBundle

/-! ## Registered Foundation Nodes (One Dedicated Decl per Claim) -/

section RegisteredNodes

-- `imports := []` denotes zero external/empirical imports per `Foundation/Meta.lean`;
-- Lean DAG dependencies and `.rooted` provenance are checked automatically by `Tools/GenViews.lean`.

def node_pythagorean_base_fiber_energy : NodeMeta :=
  { decl := ``pythagorean_base_fiber_energy,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "PYTHAGOREAN BASE + ROUTING-FIBER ENERGY SPLIT: ‖x‖² = ‖baseProj B x‖² + ‖fiberProj B x‖²",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_fiberProj_eq_orth_starProjection : NodeMeta :=
  { decl := ``fiberProj_eq_orth_starProjection,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "ROUTING-FIBER PROJECTION EQUALS ORTHOGONAL COMPLEMENT PROJECTION: fiberProj B x = Bᗮ.starProjection x",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_hub_unique_up_to_global : NodeMeta :=
  { decl := ``hub_unique_up_to_global,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "GLOBAL O(E) UNIQUENESS OF HUB FACTORIZATIONS: any two hubs U, U' factoring R differ by one global isometry (U m₀)⁻¹ ∘ U' m₀",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_baseProj_truncation_improves_iff : NodeMeta :=
  { decl := ``baseProj_truncation_improves_iff,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "DETERMINISTIC ORTHOGONAL TRUNCATION CRITERION: ‖baseProj B (s + n) - s‖ < ‖n‖ iff ‖fiberProj B s‖ < ‖fiberProj B n‖",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_linearIsometryEquiv_maps_routing_fiber : NodeMeta :=
  { decl := ``linearIsometryEquiv_maps_routing_fiber,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "AUTOMATIC ROUTING-FIBER INVARIANCE: any linear isometry mapping base B₁ onto B₂ automatically maps B₁ᗮ onto B₂ᗮ",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_linearIsometryEquiv_comm_baseProj : NodeMeta :=
  { decl := ``linearIsometryEquiv_comm_baseProj,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "BASE-PROJECTION COMMUTATION: any linear isometry mapping base B₁ onto B₂ satisfies R (baseProj B₁ x) = baseProj B₂ (R x)",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_linearIsometryEquiv_comm_fiberProj : NodeMeta :=
  { decl := ``linearIsometryEquiv_comm_fiberProj,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "ROUTING-FIBER PROJECTION COMMUTATION: any linear isometry mapping base B₁ onto B₂ satisfies R (fiberProj B₁ x) = fiberProj B₂ (R x)",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_heterogeneous_spoke_consistency : NodeMeta :=
  { decl := ``heterogeneous_spoke_consistency,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "HETEROGENEOUS MULTI-MODAL SPOKE CONSISTENCY: isometric spokes π_m : H →ₗᵢ E_m induce function-unique, inverse-consistent, zero-holonomy, hub-Gram-preserving base translators intertwining ambient loheVelocity",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_spokePair_preserves_base_fiber : NodeMeta :=
  { decl := ``spokePair_preserves_base_fiber,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "FORWARD AMBIENT SPOKE TRANSPORT: hub-defined spoke pairs inherit orthogonal projection from B_H, preserve base/fiber splits, commute with baseProj/fiberProj, and intertwine loheVelocity",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_ambient_hub_base_fiber_factorization : NodeMeta :=
  { decl := ``ambient_hub_base_fiber_factorization,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "CONVERSE AMBIENT HUB BASE/FIBER FACTORIZATION: any inverse-consistent zero-holonomy family R preserving base family B with one (B m₀).HasOrthogonalProjection factors through a hub U and shared hub base B_H commuting with baseProj/fiberProj",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7)" }

def node_loheRHS_mem_base_and_zero_fiber_leakage : NodeMeta :=
  { decl := ``loheRHS_mem_base_and_zero_fiber_leakage,
    rung := 0, kind := .proven, root := .rooted,
    imports := [],
    title := "SPINE-ROOTED BASE CONFINEMENT & ZERO ROUTING-FIBER LEAKAGE: on ℍ, unit z ∈ B and g ∈ B imply loheRHS z g ∈ B and fiberProj B (loheRHS z g) = 0",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7); rooted on Foundation.Rung0.loheRHS" }

def node_quaternion_hub_base_fiber_loheRHS : NodeMeta :=
  { decl := ``quaternion_hub_base_fiber_loheRHS,
    rung := 0, kind := .proven, root := .rooted,
    imports := [],
    title := "SPINE-ROOTED CHOICE-FREE QUATERNION BASE/FIBER LOHE PRESERVATION: zero-holonomy O(4) linear isometries transport B₀ choice-freely, intertwine loheRHS on all unit states, keep base-driven loheRHS confined with fiberProj = 0, and factor through a hub U",
    paper := "Fiber Bundle Base-vs-Routing Unification (Families 3, 6 & 7); rooted on Foundation.Rung0.loheRHS" }

end RegisteredNodes

end Foundation.Rung0.FiberBundle

#print axioms Foundation.Rung0.FiberBundle.fiberProj_eq_orth_starProjection
#print axioms Foundation.Rung0.FiberBundle.hasOrthogonalProjection_orthogonal
#print axioms Foundation.Rung0.FiberBundle.baseProj_eq_self_iff
#print axioms Foundation.Rung0.FiberBundle.fiberProj_eq_zero_iff
#print axioms Foundation.Rung0.FiberBundle.pythagorean_base_fiber_energy
#print axioms Foundation.Rung0.FiberBundle.pythagorean_base_fiber_dist
#print axioms Foundation.Rung0.FiberBundle.baseProj_contraction
#print axioms Foundation.Rung0.FiberBundle.fiberProj_contraction
#print axioms Foundation.Rung0.FiberBundle.baseProj_truncation_error_tradeoff
#print axioms Foundation.Rung0.FiberBundle.baseProj_truncation_improves_iff
#print axioms Foundation.Rung0.FiberBundle.hasOrthogonalProjection_of_linearIsometryEquiv_map
#print axioms Foundation.Rung0.FiberBundle.linearIsometryEquiv_maps_routing_fiber
#print axioms Foundation.Rung0.FiberBundle.linearIsometryEquiv_comm_baseProj
#print axioms Foundation.Rung0.FiberBundle.linearIsometryEquiv_comm_fiberProj
#print axioms Foundation.Rung0.FiberBundle.linearIsometryEquiv_preserves_base_fiber_energy
#print axioms Foundation.Rung0.FiberBundle.baseEquivOfMap
#print axioms Foundation.Rung0.FiberBundle.fiberEquivOfMap
#print axioms Foundation.Rung0.FiberBundle.fiberEquivOfMap_fiberProj
#print axioms Foundation.Rung0.FiberBundle.coe_loheVelocity_submodule
#print axioms Foundation.Rung0.FiberBundle.loheVelocity_linearIsometry
#print axioms Foundation.Rung0.FiberBundle.hasOrthogonalProjection_spokeBase
#print axioms Foundation.Rung0.FiberBundle.heterogeneous_spoke_consistency
#print axioms Foundation.Rung0.FiberBundle.spokePair_preserves_base_fiber
#print axioms Foundation.Rung0.FiberBundle.hub_unique_up_to_global
#print axioms Foundation.Rung0.FiberBundle.ambient_hub_base_fiber_factorization
#print axioms Foundation.Rung0.FiberBundle.transportedBase_invariant
#print axioms Foundation.Rung0.FiberBundle.loheRHS_mem_base_and_zero_fiber_leakage
#print axioms Foundation.Rung0.FiberBundle.loheRHS_zero_fiber_leakage_witness
#print axioms Foundation.Rung0.FiberBundle.quaternion_hub_base_fiber_loheRHS
