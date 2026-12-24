/- Reading edition
Establishes local openness of the symmetric period domain, derivative formulas for
matrix-valued maps, analyticity of normalized theta coordinates, and the exact derivative
of theta coordinates along lower-block rational shifts.
-/

import P.MixedShimura.U.UltralimitRealizationOfModelPoints
import P.MixedShimura.E.ExponentialMonomialAndEmbeddingLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem hasDerivAt_line_of_differentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E} (h : DifferentiableAt ℂ f x)
    (y : E) : HasDerivAt (fun t : ℂ => f (x + t • y)) (fderiv ℂ f x y) 0 := h.hasFDerivAt.hasLineDerivAt y

theorem eventually_mem_of_symm {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : ∀ᶠ T' : CoordinateFamily (g + r) in 𝓝 T, T'.IsSymm → T' ∈ siegelBlockMatrices g r := by
  have hc : Continuous fun z : CoordinateFamily (g + r) × (Fin g → ℝ) => z.2 ⬝ᵥ ((tau2 z.1).map im) *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_fst.matrix_submatrix _ _).matrix_map continuous_im).matrix_mulVec continuous_snd)
  have := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := T)
    (P := fun T' m => 0 < m ⬝ᵥ ((tau2 T').map im) *ᵥ m) fun m hm =>
      hc.continuousAt.eventually (lt_mem_nhds (by
        have : m ≠ 0 := by rintro rfl; simp at hm
        exact hT.2.2.dotProduct_mulVec_pos this))
  refine this.mono fun T' h hs => ⟨hs, hs.submatrix _, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · exact isHermitian_iff_isSymm.2 ((hs.submatrix _).map _)
  · have n0 : 0 < ‖m‖ := norm_pos_iff.2 hm
    have := h (‖m‖⁻¹ • m) (by simp [norm_smul, n0.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    have i0 := inv_pos.2 n0
    exact (mul_pos_iff_of_pos_left i0).1 ((mul_pos_iff_of_pos_left i0).1 this)
theorem tendsto_line_within {T Δ : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (hΔ : Δ.IsSymm) :
    Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝[siegelBlockMatrices g r] T) := by
  have c : Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝 T) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 T (by simp)
  exact tendsto_nhdsWithin_iff.2 ⟨c, (c.eventually (eventually_mem_of_symm hT)).mono fun t h => h (hT.1.add (hΔ.smul t))⟩
abbrev EntryFunction (G : ℕ) := Fin G → Fin G → ℂ
theorem fderiv_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → EntryFunction G} {w : E}
    (h : DifferentiableAt ℂ β w) (y : E) (i j : Fin G) : fderiv ℂ β w y i j = fderiv ℂ (fun s => β s i j) w y := by
  rw [((hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h.hasFDerivAt i)) j).fderiv]; rfl
theorem fderiv_symm_of_eventually_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → EntryFunction G} {w : E}
    (h : DifferentiableAt ℂ β w) (hs : ∀ᶠ s in 𝓝 w, (Matrix.of (β s)).IsSymm) (y : E) :
    (Matrix.of (fderiv ℂ β w y)).IsSymm := by
  ext i j
  simp only [transpose_apply, of_apply, fderiv_entry h]
  have e : (fun s => β s j i) =ᶠ[𝓝 w] fun s => β s i j := hs.mono fun s e => e.apply i j
  rw [e.fderiv_eq]
theorem analytic_at_matrix_of_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → CoordinateFamily G} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun s => β s i j) w) : AnalyticAt ℂ (fun s i j => β s i j) w :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j
theorem symm_of_mem_tangent (l : auxiliaryForms) {𝔩 : Lie (g + r)} {T Δ : CoordinateFamily (g + r)} (h : TorsionMatrixCompatibility 𝔩 T) (hΔ : Δ ∈ lieTangentSubspace 𝔩 T) : Δ.IsSymm := by
  obtain ⟨D, Φ, Ξ, c⟩ := l.dataExists g r 𝔩 T h
  obtain ⟨hOp, -, hOneLeCo, hKCoLe, hOpRest⟩ := c.op
  obtain ⟨y, rfl⟩ := ((c.tan 0 hOneLeCo).2 Δ).1 (by rwa [hKCoLe])
  exact fderiv_symm_of_eventually_symm (analytic_at_matrix_of_entries fun i j => c.hAnalytic2 i j 0 hOneLeCo).differentiableAt
    (Filter.mem_of_superset (hOp.mem_nhds hOneLeCo) fun s hs => (hOpRest ▸ Set.mem_image_of_mem Φ hs : Φ s ∈ lieLocus 𝔩 T).1.1) y
theorem analytic_at_co (b1 : hBOne) (M : ℕ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (k : PreservesUpper g r M) :
    AnalyticAt ℂ (fun T' : EntryFunction (g + r) => co M (Matrix.of T') k) T := ((b1 g r).1 T hT).2.2.1 _
theorem analyticAt_normalized_theta (b1 : hBOne) {M : ℕ} {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {c₀ : PreservesUpper g r M} (h0 : co M T c₀ ≠ 0) (k : PreservesUpper g r M) :
    AnalyticAt ℂ (fun T' : EntryFunction (g + r) => F.embed2 (co M) c₀ (Matrix.of T') k) T := (analytic_at_co b1 M hT k).div (analytic_at_co b1 M hT c₀) h0
theorem exists_injective_derivative (b1 : hBOne) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {T : CoordinateFamily (g + r)}
    (hT : T ∈ siegelBlockMatrices g r) {c₀ : PreservesUpper g r M} (h0 : co M T c₀ ≠ 0) : ∃ L : CoordinateFamily (g + r) →ₗ[ℂ] PreservesUpper g r M → ℂ,
    (∀ Δ, exists_periodic_growth_bound (F.embed2 (co M) c₀) T Δ = L Δ) ∧ ∀ Δ : CoordinateFamily (g + r), Δ.IsSymm → L Δ = 0 → Δ = 0 := by
  refine ⟨LinearMap.pi fun k => (fderiv ℂ (fun T' : EntryFunction (g + r) => F.embed2 (co M) c₀ (Matrix.of T') k) T).toLinearMap,
    fun Δ => funext fun k => (hasDerivAt_line_of_differentiable (analyticAt_normalized_theta b1 hT h0 k).differentiableAt Δ).deriv, fun Δ hs h => ?_⟩
  have hd : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) _ 0 := fun k => hasDerivAt_line_of_differentiable (analytic_at_co b1 M hT k).differentiableAt Δ
  refine blockSumEmbedding.theta_tangent_eq_zero_of_proportional T hT Δ (deriv (fun t : ℂ => co M (T + t • Δ) c₀) 0 / co M T c₀) hs fun k => ?_
  have e1 : HasDerivAt (fun t : ℂ => co M (T + t • Δ) k / co M (T + t • Δ) c₀) 0 0 := by
    have := hasDerivAt_line_of_differentiable (analyticAt_normalized_theta b1 hT h0 k).differentiableAt Δ
    rwa [show fderiv ℂ (fun T' : EntryFunction (g + r) => F.embed2 (co M) c₀ (Matrix.of T') k) T Δ = 0 from congrFun h k] at this
  have e2 := e1.unique ((hd k).fun_div (hd c₀) (by simpa using h0))
  rw [(hd k).deriv, (hd c₀).deriv]
  simp only [zero_smul, add_zero] at e2
  have := (div_eq_zero_iff.1 e2.symm).resolve_right (pow_ne_zero _ h0)
  field_simp
  linear_combination this
def lowerBlockLinear (g r : ℕ) : CoordinateFamily r →ₗ[ℂ] CoordinateFamily (g + r) where
  toFun := idempotent_combination_mul g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [idempotent_combination_mul]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [idempotent_combination_mul]
theorem eq_zero_of_grid_corner_eq_zero {S : CoordinateFamily r} (h : idempotent_combination_mul g S = 0) : S = 0 := by
  ext i j
  simpa [idempotent_combination_mul] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
def indexQuadraticForm {M : ℕ} (S : ReducedFourVertexData r ℚ) (k : PreservesUpper g r M) : ℚ := pairIndicator k.1 ⬝ᵥ S *ᵥ pairIndicator k.1
theorem deriv_theta_lower_shift (l : auxiliaryForms) (b1 : hBOne) {M : ℕ} {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (c₀ : PreservesUpper g r M) {S : ReducedFourVertexData r ℚ}
    (hS : S.IsSymm) (k : PreservesUpper g r M) : exists_periodic_growth_bound (F.embed2 (co M) c₀) T (idempotent_combination_mul g ((Real.pi * I : ℂ)⁻¹ • local_rules (realMatrix S))) k =
      ((indexQuadraticForm S k - indexQuadraticForm S c₀ : ℚ) : ℂ) * F.embed2 (co M) c₀ T k := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ (t : ℂ) k, co M (T + t • idempotent_combination_mul g ((Real.pi * I : ℂ)⁻¹ • local_rules (realMatrix S))) k = co M T k * cexp (indexQuadraticForm S k * t) :=
    fun t k => by
      obtain ⟨c1, c2, hCSpec, hCBound⟩ := add_symm_block_coords l hT (S := t • (Real.pi * I : ℂ)⁻¹ • local_rules (realMatrix S)) ((((hS.map _).map _).smul _).smul _)
      have q : (fun j => (pairIndicator k.1 j : ℂ)) ⬝ᵥ local_rules (realMatrix S) *ᵥ (fun j => (pairIndicator k.1 j : ℂ)) = indexQuadraticForm S k := by
        simp [indexQuadraticForm, local_rules, realMatrix, dotProduct, mulVec]
      rw [show t • idempotent_combination_mul g ((Real.pi * I : ℂ)⁻¹ • local_rules (realMatrix S)) = idempotent_combination_mul g _ from ((lowerBlockLinear g r).map_smul t _).symm,
        (((b1 g r).1 _ c1).2.2.2 M k).1, (((b1 g r).1 _ hT).2.2.2 M k).1, c2, hCSpec, hCBound, add_mulVec, dotProduct_add,
        add_div, ex_add5, mul_assoc, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, q]
      congr 2
      rw [ex]; congr 1; simp only [smul_eq_mul]; field_simp
  have e2 : (fun t : ℂ => F.embed2 (co M) c₀ (T + t • idempotent_combination_mul g ((Real.pi * I : ℂ)⁻¹ • local_rules (realMatrix S))) k) =
      fun t => F.embed2 (co M) c₀ T k * cexp (((indexQuadraticForm S k - indexQuadraticForm S c₀ : ℚ) : ℂ) * t) := by
    ext t; simp only [F.embed2, e]; push_cast; rw [sub_mul, Complex.exp_sub, mul_div_mul_comm]
  rw [exists_periodic_growth_bound, e2, ((((hasDerivAt_id' (0 : ℂ)).const_mul _).cexp).const_mul _).deriv]
  simp [mul_comm]

end MixedShimura2
