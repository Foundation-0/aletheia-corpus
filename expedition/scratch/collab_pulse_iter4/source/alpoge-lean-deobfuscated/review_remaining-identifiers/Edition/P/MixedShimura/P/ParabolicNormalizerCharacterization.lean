/- Reading edition
Identifies the Lie span of parabolic infinitesimal matrices, shows duplication models pass
to normalizers intersected with it, and characterizes normalizer membership by explicit
commutator conditions.
-/

import P.MixedShimura.S.SymmetricLiftConjugation
import P.MixedShimura.L.LieNormalizerCommutatorCriteria

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (beta2 depth4)
open ThetaMatrixArithmetic (IntLatticeEnd queryKey)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem approx {ι : Type} [Fintype ι] [DecidableEq ι] (X : ℕ → Matrix ι ι ℤ) (U : Set (Matrix ι ι ℚ))
    (h : ∀ x, (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Matrix ι ι ℚ →ₗ[ℚ] Matrix κ κ ℚ) (W : Submodule ℚ _) (e : ℕ), 0 < e →
      (∀ L : ℕ, 0 < L → ∃ w ∈ W, ∃ z, (e : ℚ) • φ (queryKey (X L)) = w + queryKey ((L : ℤ) • z)) → φ x ∈ W) → x ∈ U) :
    ∃ e : ℕ, 0 < e ∧ ∀ L : ℕ, 0 < L → ∃ y, queryKey y ∈ U ∧ ThetaMatrixArithmetic.CongruentMod L (X (e * L)) y := by
  obtain ⟨S, hS, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    {B : Matrix ι ι ℤ | ∀ L : ℕ, 0 < L → (L : ℤ) ∣ (B * X L).trace}).1 (IsNoetherian.noetherian _)
  obtain ⟨n, n0, k⟩ := (ThetaMatrixArithmetic.hK6 ι).1 S
  refine ⟨n, n0, fun L hLie2 => ?_⟩
  obtain ⟨y, h1, h2⟩ := k L (X (n * L)) fun B hB => by exact_mod_cast hS hB (n * L) (by positivity)
  refine ⟨y, h _ fun κ _ _ φ W m m0 H => (ThetaMatrixArithmetic.traceOrthogonal_traceOrthogonal W).le fun b hb => ?_, h2⟩
  obtain ⟨d, c, d0, hc⟩ := ThetaMatrixArithmetic.exists_integral_matrix_multiple b
  let f := traceLinearMap κ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (queryKey c) ∘ₗ ((m : ℚ) • φ)
  obtain ⟨a, B, a0, hB⟩ := ThetaMatrixArithmetic.exists_integral_matrix_multiple (of fun j i => f (single i j 1))
  have t : ∀ x, ((B * x).trace : ℚ) = a * (queryKey c * (m : ℚ) • φ (queryKey x)).trace := fun x => by
    rw [← ThetaMatrixArithmetic.trace_intMatrixToRat, ThetaMatrixArithmetic.intMatrixToRat_mul, ← hB, Matrix.smul_mul, trace_smul]
    exact congrArg _ ((ThetaMatrixArithmetic.trace_map_mul_eq_sum (RingHom.id ℚ) _ _).trans (ThetaMatrixArithmetic.hScalePow f _).symm)
  have := t y
  rw [show (B * y).trace = 0 from (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι ℤ ℤ ∘ₗ
    LinearMap.mulRight ℤ y))).2 h1 (e ▸ Submodule.subset_span fun L hLie2 => by
      obtain ⟨w, hw, z, hz⟩ := H L hLie2
      refine ⟨a * (c * z).trace, Int.cast_injective (α := ℚ) ?_⟩
      rw [t, hz, mul_add, trace_add, ← ThetaMatrixArithmetic.intMatrixToRat_mul, ThetaMatrixArithmetic.trace_intMatrixToRat, ← hc, Matrix.smul_mul, trace_smul, hb w hw,
        Matrix.mul_smul, trace_smul]
      simp [mul_left_comm]), ← hc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_mul_comm] at this
  simpa [a0.ne', d0.ne', m0.ne'] using this

abbrev parabolicSpan (g r : ℕ) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | IsParabolicInfinitesimal A}

theorem mem_parabolicSpan_iff (hPullCompat : MumfordTateAlgebraStatement) (A : MatrixFamily (g + r) ℚ) : A ∈ parabolicSpan g r ↔ IsParabolicInfinitesimal A := by
  obtain ⟨𝔭, h, -⟩ := (hPullCompat g r).2.1
  rw [parabolicSpan, show {A : MatrixFamily (g + r) ℚ | IsParabolicInfinitesimal A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]

theorem property_conj {α A : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) (hA : IsParabolicInfinitesimal A) : IsParabolicInfinitesimal (α * A * α⁻¹) := by
  have u := SymplecticGroup.symplectic_det h.1
  obtain ⟨sp, c, hc⟩ := hA
  refine ⟨?_, c, fun j => ?_⟩
  · have s := SymplecticGroup.mem_iff'.1 h.1
    have e1 : αᵀ * J _ ℚ = J _ ℚ * α⁻¹ := by rw [← mul_nonsing_inv_cancel_right α (αᵀ * _) u, s]
    have e2 : J _ ℚ * α = α⁻¹ᵀ * J _ ℚ := by
      conv_rhs => rw [← s, mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ u, transpose_one, one_mul]
    rw [IsInfinitesimallySymplectic, transpose_mul, transpose_mul, mul_assoc, mul_assoc, e1, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), e2,
      mul_assoc α⁻¹ᵀ, mul_assoc α⁻¹ᵀ, ← mul_assoc Aᵀ, ← mul_add, ← add_mul, show Aᵀ * J _ ℚ + J _ ℚ * A = 0 from sp, zero_mul, mul_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, show α⁻¹ *ᵥ low ℚ g j = low ℚ g j by
      conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec], hc, mulVec_smul, h.2]

theorem duplication_normalizer_inf (hPullCompat : MumfordTateAlgebraStatement) (hRedInput : ConjugationTransportStatement) {α : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) {𝔪 lieSub2 : Lie (g + r)} (c : HasBoundedDuplicationModel α 𝔪 lieSub2) :
    HasBoundedDuplicationModel α (𝔪.normalizer ⊓ parabolicSpan g r) (lieSub2.normalizer ⊓ parabolicSpan g r) := fun A => by
  have u := SymplecticGroup.symplectic_det h.1
  have e : ∀ B, α * A * α⁻¹ * (α * B * α⁻¹) - α * B * α⁻¹ * (α * A * α⁻¹) = α * (A * B - B * A) * α⁻¹ := fun B => by
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul]
  simp only [LieSubalgebra.mem_inf, mem_normalizer_iff_commutator, mem_parabolicSpan_iff hPullCompat]
  refine and_congr ⟨fun H B hB => ?_, fun H B hB => (c _).2 (e B ▸ H _ ((c B).1 hB))⟩ ⟨property_conj h, fun H => ?_⟩
  · obtain ⟨B, rfl⟩ : ∃ B', α * B' * α⁻¹ = B := ⟨α⁻¹ * B * α, by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]⟩
    exact e B ▸ (c _).1 (H B ((c B).2 hB))
  · simpa only [mul_assoc, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_left _ _ u, nonsing_inv_mul _ u, mul_one]
      using property_conj (hRedInput g r α h).1 H

theorem exists_bounded_duplication_model (x : Ext) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {𝔲 : Sub r} (hyPolar : depth4 𝔲) : ∃ v s U L, s.IsSymm ∧
    IsSplitGadget (Siegel2.partner (tau2 T)) U L ∧ HasBoundedDuplicationModel (jacobiBlockMatrix 1 v s) (specialHull 𝔲 T) (mk true (Siegel2.partner (tau2 T)) U L) := by
  obtain ⟨f, -, -, ⟨m1, rho_inv_mul_rho, hBound, hExtra, hPullCompat, hRedInput, hLast⟩, -⟩ := x
  obtain ⟨v, s, hs, hw⟩ := (hLast g r T hT).1
  have h1 := ((hExtra g r T hT).2.2.2 _ (lift_isLowFixingSymplectic rho_inv_mul_rho v hs)).1
  have c := (hRedInput g r _ (lift_isLowFixingSymplectic rho_inv_mul_rho v hs)).2.2.1 𝔲 T hT
  rw [← (translate_components hBound f.hL2 hT v hs h1).1]
  generalize rationalSymplecticAction (jacobiBlockMatrix 1 v s) T = T₁ at h1 c hw
  obtain ⟨t, -, q, -⟩ := (hLast g r T₁ h1).2.2.1 _ ((hPullCompat g r).2.2 T₁ h1).1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace q := q hw
  rw [(hLast g r T₁ h1).2.2.2 hw] at t q
  generalize weight_polynomial_matrix_bound (MixedShimura2.partner T₁) = U at t q
  generalize two_pow_mono (MixedShimura2.partner T₁) = L at t q
  have t' : IsSplitGadget (Siegel2.partner (tau2 T₁)) U (L ⊔ 𝔲) := ⟨t.1, fun S hS => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
    exact (t.2.1 a ha).add (hyPolar b hb), t.2.2.1, fun v hv w hw => Submodule.mem_sup_left (t.2.2.2 v hv w hw)⟩
  have a := ((m1 g r).2.2.2 true _ _ _ t).1
  have b := ((m1 g r).2.2.2 true _ _ _ t').1
  suffices e : specialHull 𝔲 T₁ = mk true (Siegel2.partner (tau2 T₁)) U (L ⊔ 𝔲) from ⟨v, s, U, _, hs, t', e ▸ c⟩
  refine le_antisymm (sup_le (q.trans_le fun A hA => ?_) fun A hA => ?_) fun A hA => ?_
  · obtain ⟨c, h, m, hm, w, hw, S, hS, e⟩ := (a A).1 hA
    exact (b A).2 ⟨c, h, m, hm, w, hw, S, Submodule.mem_sup_left hS, e⟩
  · obtain ⟨S, hS, e⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (b A).2 ⟨0, by simp, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_right hS, e⟩
  · obtain ⟨c, h, m, hm, w, hw, S, hS, rfl⟩ := (b A).1 hA
    obtain ⟨R, hR, S', hS', rfl⟩ := Submodule.mem_sup.1 hS
    have := ((m1 g r).1 ℚ c 0 1 m 0 w 0 R S').1
    simp only [one_smul, add_zero, mul_zero] at this
    exact this ▸ add_mem (le_sup_left (a := MixedShimura2.partner T₁) (q.ge ((a _).2 ⟨c, h, m, hm, w, hw, R, hR, rfl⟩)))
      (le_sup_right (b := modular_uniform_below_budget g 𝔲) (((m1 g r).2.2.1 𝔲 _).2 ⟨S', hS', rfl⟩))

theorem mem_normalizer_iff_conditions (x : Ext) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {𝔲 : Sub r} (hyPolar : depth4 𝔲) {𝔩} (hl : IsOptimalLieSubalgebra 𝔩 (tau2 T)) (A) :
    (A ∈ beta2 𝔲 T → IsParabolicInfinitesimal A ∧ (∀ Y ∈ castBlockCommutatorPreimage (specialHull 𝔲 T), A * Y - Y * A ∈ castBlockCommutatorPreimage (specialHull 𝔲 T)) ∧ ∃ b ∈ 𝔩, castBlock A - b ∈ IntLatticeEnd (-hcLe2 (tau2 T))) ∧
    (IsParabolicInfinitesimal A → (∀ Y ∈ castBlockCommutatorPreimage (specialHull 𝔲 T), A * Y - Y * A ∈ specialHull 𝔲 T) → (∃ b ∈ 𝔩, castBlock A - b ∈ IntLatticeEnd (-hcLe2 (tau2 T))) → A ∈ beta2 𝔲 T) := by
  obtain ⟨v, s, U, L, hs, t, c⟩ := exists_bounded_duplication_model x hT hyPolar
  have hAux := height_bound2 x g r _ 𝔩 U L hl t
  obtain ⟨f, -, -, ⟨m1, rho_inv_mul_rho, -, -, hPullCompat, hRedInput, -⟩, -⟩ := x
  have hSymp := lift_isLowFixingSymplectic rho_inv_mul_rho v hs
  have u := SymplecticGroup.symplectic_det hSymp.1
  have hCoeff := fun c a v S => ((m1 g r).1 ℚ c 0 0 a 0 v 0 S 0).2.2.1
  have hRatSpec := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  have mem := ((m1 g r).2.2.2 true _ _ _ t).1
  have dec : ∀ A, IsParabolicInfinitesimal A → ∃ c w S, IsInfinitesimallySymplectic (castBlock A) ∧ jacobiBlockMatrix 1 v s * A * (jacobiBlockMatrix 1 v s)⁻¹ = toSubmodule2 c (castBlock A) w S := fun A h => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (mem_lieSpan_iff_exists_decomposition m1 hPullCompat A).1 ((mem_parabolicSpan_iff hPullCompat A).2 h)
    rw [hCoeff]
    exact ⟨_, _, _, sp, conj_lift_block_formula rho_inv_mul_rho v hs c w S sp⟩
  have pm := (((hPullCompat g r).2.2 T hT).2.2.2.2.2 𝔲 hyPolar).1.2.1
  have pb : ∀ A B : MatrixFamily (g + r) ℚ, IsParabolicInfinitesimal A → IsParabolicInfinitesimal B → castBlock (A * B - B * A) = castBlock A * castBlock B - castBlock B * castBlock A := fun A B a b => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (mem_lieSpan_iff_exists_decomposition m1 hPullCompat A).1 ((mem_parabolicSpan_iff hPullCompat A).2 a)
    obtain ⟨c, a, w, S, hCMem, -, rfl⟩ := (mem_lieSpan_iff_exists_decomposition m1 hPullCompat B).1 ((mem_parabolicSpan_iff hPullCompat B).2 b)
    rw [hRatSpec _ _ _ _ _ _ _ _ sp hCMem, hCoeff, hCoeff, hCoeff]
  have lift : ∀ c, ∀ a ∈ Siegel2.partner (tau2 T), ∀ w ∈ U, ∃ B ∈ specialHull 𝔲 T, castBlock B = a ∧ jacobiBlockMatrix 1 v s * B * (jacobiBlockMatrix 1 v s)⁻¹ = toSubmodule2 c a w 0 := by
    intro d a ha w hw
    have e : jacobiBlockMatrix 1 v s * ((jacobiBlockMatrix 1 v s)⁻¹ * toSubmodule2 d a w 0 * jacobiBlockMatrix 1 v s) * (jacobiBlockMatrix 1 v s)⁻¹ = toSubmodule2 d a w 0 := by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    have h := (c _).2 (e.symm ▸ (mem _).2 ⟨d, by simp, a, ha, w, hw, 0, zero_mem _, rfl⟩)
    obtain ⟨_, _, _, -, e'⟩ := dec _ (pm _ h)
    exact ⟨_, h, (hCoeff _ _ _ _).symm.trans ((congrArg castBlock (e'.symm.trans e)).trans (hCoeff _ _ _ _)), e⟩
  refine ⟨fun h => ?_, fun p H no => (duplication_normalizer_inf hPullCompat hRedInput hSymp c A).2 ((hAux _).2 ?_)⟩
  · have p := (mem_parabolicSpan_iff hPullCompat A).1 h.2
    obtain ⟨_, a, _, -, _, -, e, -, ⟨b, hb, no⟩, -⟩ := (hAux _).1 ((duplication_normalizer_inf hPullCompat hRedInput hSymp c A).1 h)
    obtain ⟨_, _, _, -, e'⟩ := dec A p
    obtain rfl : castBlock A = a := (hCoeff _ _ _ _).symm.trans ((congrArg castBlock (e'.symm.trans e)).trans (hCoeff _ _ _ _))
    refine ⟨p, fun Y hY => ⟨(mem_normalizer_iff_commutator _ _).1 h.1 Y hY.1, Submodule.subset_span ?_⟩, b, hb, no⟩
    obtain ⟨B, hB, rfl, -⟩ := lift 0 b (hl.2.1 hb) 0 (zero_mem _)
    refine ⟨B, hB, Y, hY.1, ?_⟩
    obtain ⟨_, _, _, -, e⟩ := dec Y (pm Y hY.1)
    obtain ⟨_, -, y, hy, _, -, _, -, e'⟩ := (mem _).1 ((c Y).1 hY.1)
    obtain rfl : castBlock Y = y := (hCoeff _ _ _ _).symm.trans ((congrArg castBlock (e.symm.trans e')).trans (hCoeff _ _ _ _))
    rw [pb _ _ p (pm Y hY.1), pb _ _ (pm B hB) (pm Y hY.1)]
    linear_combination (norm := noncomm_ring) -(mem_commutant_iff_commute f (τ := tau2 T) hT.2 _).1 no _ hy
  · obtain ⟨d, w, S, sp, e⟩ := dec A p
    replace H : ∀ c' : ℚ, ∀ w' ∈ U, castBlock A * w' - (0 : MatrixFamily g ℚ) * w + c' • w - d • w' ∈ U ∧ scaledBoxBudget w w' + (2 * c') • S - (2 * d) • 0 ∈ L := by
      intro c' w' hw'
      obtain ⟨Y, hY, p0, e'⟩ := lift c' 0 (zero_mem _) w' hw'
      have := (c _).1 (H Y ⟨hY, p0 ▸ zero_mem _⟩)
      rw [show jacobiBlockMatrix 1 v s * (A * Y - Y * A) * (jacobiBlockMatrix 1 v s)⁻¹ = toSubmodule2 d (castBlock A) w S * toSubmodule2 c' 0 w' 0 - toSubmodule2 c' 0 w' 0 * toSubmodule2 d (castBlock A) w S by
        simp only [← e, ← e', mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul],
        hRatSpec _ _ _ _ _ _ _ _ sp (t.1 0 (zero_mem _))] at this
      obtain ⟨_, -, _, -, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, -, e2, hE⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨e2 ▸ h2, hE ▸ h3⟩
    obtain ⟨h1, h2⟩ := H 1 0 (zero_mem _)
    refine ⟨d, _, w, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [scaledBoxBudget] using h2), e, sp, no, fun w' hw => ?_⟩
    simpa using add_mem (H 0 w' hw).1 (U.smul_mem d hw)

end MixedShimura2.MixedArithmeticBounds
