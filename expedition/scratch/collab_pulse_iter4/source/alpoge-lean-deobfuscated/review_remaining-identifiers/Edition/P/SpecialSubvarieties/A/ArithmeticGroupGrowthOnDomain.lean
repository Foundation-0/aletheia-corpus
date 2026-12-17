/- Reading edition
Shows the integer-to-real matrix cast is multiplicative and unital, and expresses a
Hodge-type norm as one plus a trace. These are used for growth and kernel-rank estimates
on domains under arithmetic subgroups.
-/

import P.SpecialSubvarieties.H.HermitianDomainTransferConditions
import P.SpecialSubvarieties.S.SiegelPoincareSeriesModularForms
import P.SpecialSubvarieties.P.PolynomialHeightBoundsSiegel
import P.SpecialSubvarieties.D.DatumActionBasics
import P.SpecialSubvarieties.R.RationalNormalizerConjugation

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.SiegelGrowth
open Matrix Complex Siegel4 Siegel4.Uniformity2 Siegel4.HasPermutationExpansion Siegel4.uniformThetaSelfBound
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod project2 anticommutingSubmodule IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization extendModuli TorsionMatrixCompatibility lieLocus)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

variable {𝔥 : Lie g}

theorem int_to_real_mul (δ δ' : SubFamily g) : graphPoint (δ * δ') = graphPoint δ * graphPoint δ' := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem int_to_real_one : graphPoint (1 : SubFamily g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem norm_bound_of_explicit_inequalities {δ : SubFamily g} (h : δ ∈ arithmeticSubgroup 𝔥) : IsPlaneNorm 𝔥 (graphPoint δ) := by
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact fun A a => ⟨A, a, by rw [int_to_real_one, one_mul, mul_one]⟩
  | mul x y _ _ hx hy =>
    intro A a
    obtain ⟨B, b, e⟩ := hy A a
    obtain ⟨C, c, e'⟩ := hx B b
    exact ⟨C, c, by rw [int_to_real_mul, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
  | inv x _ hx =>
    have hMulInv : graphPoint x * graphPoint x⁻¹ = 1 := by rw [← int_to_real_mul, mul_inv_cancel, int_to_real_one]
    have hInvMul : graphPoint x⁻¹ * graphPoint x = 1 := by rw [← int_to_real_mul, inv_mul_cancel, int_to_real_one]
    have inj : Function.Injective (toR (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
    let f := (LinearMap.mulLeft ℚ (intToRat x.1)).comp (LinearMap.mulRight ℚ (intToRat (x⁻¹).1))
    have z : ∀ y : SubFamily g, toR (intToRat y.1) = graphPoint y := fun y => Matrix.ext fun _ _ => Rat.cast_intCast _
    have hToRMul : ∀ A B : MatrixFamily g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
    have e : ∀ A, toR (f A) = graphPoint x * (toR A * graphPoint x⁻¹) := fun A => by rw [← z, ← z, ← hToRMul, ← hToRMul]; rfl
    have e' : ∀ A, graphPoint x⁻¹ * toR (f A) = toR A * graphPoint x⁻¹ := fun A => by rw [e, ← mul_assoc, hInvMul, one_mul]
    have mp : ∀ A ∈ 𝔥.toSubmodule, f A ∈ 𝔥.toSubmodule := fun A a => by
      obtain ⟨B, b, u⟩ := hx A a
      rwa [inj ((e A).trans (((mul_assoc _ _ _).symm.trans (congrArg (· * graphPoint x⁻¹) u)).trans
        ((mul_assoc _ _ _).trans (by rw [hMulInv]; exact mul_one (toR B)))))]
    intro A a
    obtain ⟨B, u⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (f.restrict mp) from fun B B' u =>
      Subtype.ext (inj (by
        rw [← mul_one (toR B.1), ← hInvMul, ← mul_assoc, ← e', show f B.1 = f B'.1 from congrArg Subtype.val u, e', mul_assoc,
          hInvMul, mul_one]))) ⟨A, a⟩
    exact ⟨B.1, B.2, (show f B.1 = A from congrArg Subtype.val u) ▸ e' B.1⟩

theorem datum_of_admissible (ac : BoundedThetaActionMatrices) (hReduce13 : ArithmeticSubgroupGivesDatum) {τ₀ : CoordinateFamily g} (h : IsAdmissibleExtension 𝔥 τ₀) (h0 : τ₀ ∈ domain2 𝔥) :
    ActionCompatibilityData 𝔥 (fun δ : arithmeticSubgroup 𝔥 => act2 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 := by
  obtain ⟨a1, a2, -⟩ := ac g
  let ι : arithmeticSubgroup 𝔥 →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨graphPoint δ.1, a2 _⟩) fun _ _ => Subtype.ext (int_to_real_mul _ _)
  have d := hReduce13 g 𝔥 ι.range h.2.1 ⟨_, h0⟩ (by rintro _ ⟨δ, rfl⟩; exact norm_bound_of_explicit_inequalities δ.2)
    ⟨{1}, fun ⟨_, δ, e⟩ => ⟨1, Finset.mem_singleton_self _, δ.1, by rw [inv_one, mul_one]; exact congrArg Subtype.val e.symm⟩⟩
    ⟨1, one_pos, fun δ _ u => ⟨ι.rangeRestrict ⟨δ, Subgroup.subset_closure u⟩, rfl⟩⟩
  have e1 : (fun δ : arithmeticSubgroup 𝔥 => act2 δ.1.1) = fun δ => symplecticAction (ι.rangeRestrict δ).1.1 := funext₂ fun δ τ => (a1 δ.1 τ).1.symm
  have e2 : (fun (δ : arithmeticSubgroup 𝔥) τ => (den δ.1.1 τ).det) = fun δ τ => (automorphyDenominator (ι.rangeRestrict δ).1.1 τ).det :=
    funext₂ fun δ τ => congrArg det (a1 δ.1 τ).2.symm
  rw [e1, e2]
  refine ⟨d.sp, d.ne, one_pos, fun τ u => ⟨?_, fun γ => ⟨((d.mul τ u).2 _).1, fun δ => ?_⟩⟩, fun γ => d.holomorphic _,
    fun γ => d.rat _, fun γ => d.wittVariables _, ⊤, 1, inferInstance, inferInstance, one_pos, fun γ _ => ⟨γ.1, fun τ _ =>
      ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩, fun δ _ u => ⟨⟨δ, Subgroup.subset_closure u⟩,
        trivial, fun τ _ => ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩⟩
  · simp only [map_one]
    exact (d.mul τ u).1
  · simp only [map_mul]
    exact ((d.mul τ u).2 _).2 _

theorem hodge_norm_eq_one_add_trace (τ : CoordinateFamily g) : growthWeight τ = 1 + ((extendModuli τ)ᵀ * extendModuli τ).trace := by
  rw [extendModuli, transpose_neg, neg_mul_neg, transpose_mul, J_transpose, mul_assoc, ← mul_assoc (-_), neg_mul, J_squared, neg_neg,
    one_mul, growthWeight]

theorem nu2 {τ₀ : CoordinateFamily g} (h : τ₀ ∈ siegelProof g) : hDivMul2 𝔥 fun τ => (τ.map im).det / ‖kernelDet τ τ₀‖ ^ 2 := by
  obtain ⟨κ, hKappaPos, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ τ ∈ siegelProof g, (τ.map im).det / ‖kernelDet τ τ₀‖ ^ 2 = (κ * meanDet (extendModuli τ) (extendModuli τ₀))⁻¹ :=
    ⟨2 ^ g * siegelNormalizer τ₀ ^ 2, mul_pos (by positivity) (pow_pos (normalizer_pos h).1 2), fun τ u => by
      have a := (normalizer_pos h).1.ne'
      have b := u.2.det_pos.ne'
      rw [← (limitForm_sq_eq ⟨τ, u⟩ ⟨τ₀, h⟩).1, siegelDistance, rho2, div_pow, mul_pow, sq (siegelNormalizer τ), (normalizer_pos u).2, ← inv_div]
      congr 1
      field_simp⟩
  have en : ∀ τ : CoordinateFamily g, 1 ≤ growthWeight τ ∧ ∀ i j, |extendModuli τ i j| ≤ growthWeight τ := fun τ => hodge_norm_eq_one_add_trace τ ▸ ThetaZerosAsModularZeros.one_le_trace_and_entry_le (extendModuli τ)
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (SymplecticIndex g) := ⟨_, rfl⟩
  have t0 := (en τ₀).1
  refine ⟨κ * (N.factorial * growthWeight τ₀ ^ N) + κ⁻¹ ^ (N + 4) * (1 + N * (N * (8 * growthWeight τ₀) ^ 2)), N + 4, by omega, fun τ u => ?_⟩
  obtain ⟨d1, -, d2, -⟩ := kernel_meanDet_bounds h u.1
  rw [meanDet_comm] at d1 d2
  have t1 := (en τ).1
  have d3 : meanDet (extendModuli τ) (extendModuli τ₀) ≤ N.factorial * growthWeight τ₀ ^ N * growthWeight τ ^ (N + 4) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := (2 : ℝ)⁻¹ • (extendModuli τ + extendModuli τ₀)) (x := growthWeight τ₀ * growthWeight τ) fun i j => by
      have a := abs_le.1 ((en τ).2 i j)
      have b := abs_le.1 ((en τ₀).2 i j)
      have c := mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1)
      exact abs_le.2 (show -(growthWeight τ₀ * growthWeight τ) ≤ 2⁻¹ * (extendModuli τ i j + extendModuli τ₀ i j) ∧ 2⁻¹ * (extendModuli τ i j + extendModuli τ₀ i j) ≤ growthWeight τ₀ * growthWeight τ from
        ⟨by nlinarith, by nlinarith⟩)
    rw [← hN, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact ((le_abs_self _).trans this).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by omega)) (by positivity))
  have hTauBound : growthWeight τ ≤ (1 + N * (N * (8 * growthWeight τ₀) ^ 2)) * meanDet (extendModuli τ) (extendModuli τ₀) ^ 4 := by
    have p := ((Siegel2.complex_structure_properties g).1 τ u.1).2.2.1
    have dg : ∀ i, extendModuli τ i i ≤ 4 * meanDet (extendModuli τ) (extendModuli τ₀) ^ 2 * growthWeight τ₀ := fun i => le_trans (by simpa using d2 (Pi.single i 1))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((en τ₀).2 i i)) (by positivity))
    have of : ∀ i j, extendModuli τ i j * extendModuli τ i j ≤ (8 * growthWeight τ₀) ^ 2 * meanDet (extendModuli τ) (extendModuli τ₀) ^ 4 := fun i j => by
      have s : extendModuli τ j i = extendModuli τ i j := p.1.apply i j
      have a := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
      have b := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
        mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, s] at a b
      have c : 0 ≤ meanDet (extendModuli τ) (extendModuli τ₀) ^ 2 * growthWeight τ₀ := by positivity
      exact (sq _).ge.trans ((sq_le_sq' (b := 8 * growthWeight τ₀ * meanDet (extendModuli τ) (extendModuli τ₀) ^ 2) (by linarith [dg i, dg j])
        (by linarith [dg i, dg j])).trans_eq (by ring))
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => of i j
    rw [Finset.card_univ, ← hN, nsmul_eq_mul, nsmul_eq_mul] at this
    rw [hodge_norm_eq_one_add_trace, add_mul, one_mul]
    exact add_le_add (one_le_pow₀ d1) (le_trans this (le_of_eq (by ring)))
  beta_reduce
  rw [hκ τ u.1]
  generalize meanDet (extendModuli τ) (extendModuli τ₀) = D at *
  refine ⟨by positivity, ?_, le_trans ?_ (le_add_of_nonneg_left (by positivity))⟩
  · rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity), add_mul, mul_assoc κ]
    exact (mul_le_mul_of_nonneg_left d3 hKappaPos.le).trans (le_add_of_nonneg_right (by positivity))
  · rw [mul_inv, mul_pow, mul_assoc, inv_pow D]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀' (by positivity)).2 (hTauBound.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by omega)) (by positivity)))) (by positivity)

theorem closed_set_reduction (hReduce13 : ArithmeticSubgroupGivesDatum) : ArithmeticClosedSetReduction := by
  intro ac hCond g 𝔥 τ₀ h
  have l1 := Siegel2.complex_structure_properties
  have hSpecAll : ∀ τ ∈ domain2 𝔥, isComplexStructureAt τ (hcLe2 τ) := fun τ u => (((l1 g).1 τ u.1).2.2.2.2 _).2 rfl
  have h0 : τ₀ ∈ domain2 𝔥 := ⟨h.1, _, h.2.2, (((l1 g).1 τ₀ h.1).2.2.2.2 _).2 rfl⟩
  have d := datum_of_admissible ac hReduce13 h h0
  have K := nsmul_eq_zero_of_mem_kernel (fun γ τ u => by
    rw [← ((ac g).1 γ τ).1, ← ((ac g).1 γ τ).2]; exact ((((ac g).2.2.2 _ ((ac g).2.1 γ)).2.2 τ u).2.2.1)) (arithmeticSubgroup 𝔥)
  have hn : ∀ τ ∈ domain2 𝔥, kernelDet τ τ₀ ≠ 0 := fun τ u => K.hNonzero ⟨τ, u.1⟩ ⟨τ₀, h.1⟩
  have hh : Differentiable ℂ fun τ : Fin g → Fin g → ℂ => kernelDet (of τ) τ₀ := by
    simp only [kernelDet, det_apply', Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fun_prop
  have D : GaussianFiltrationData 𝔥 (fun δ : arithmeticSubgroup 𝔥 => act2 δ.1.1) (fun δ τ => (den δ.1.1 τ).det * kernelDet (act2 δ.1.1 τ) τ₀ * (kernelDet τ τ₀)⁻¹)
      fun τ => (τ.map im).det / ‖kernelDet τ τ₀‖ ^ 2 := by
    refine ⟨d.sp, d.ne, fun τ u => ⟨(d.mul τ u).1, fun γ => ⟨a_mem_Icc d γ u, fun δ => ⟨act_mul4 d δ γ u, ?_⟩⟩⟩,
      fun γ => ⟨(DifferentiableOn.mul (d.holomorphic γ).1 (hh.comp_differentiableOn (differentiableOn_pi.2 fun p =>
        differentiableOn_pi.2 fun q => (d.holomorphic γ).2 p q))).mul (hh.differentiableOn.inv fun τ u => hn _ u), (d.holomorphic γ).2⟩,
      fun γ => (d.rat γ).imp fun φ ⟨ψ, u, v⟩ => ⟨ψ, u, fun τ w =>
        ((((l1 g).1 _ (a_mem_Icc d γ w).1).2.2.2.2 _).1 (v τ w _ (hSpecAll τ w))).symm⟩, fun γ τ u => ?_, nu2 h.1,
      Set.Finite.subset (s := (MulAction.stabilizer (arithmeticSubgroup 𝔥) (⟨τ₀, h.1⟩ : siegelProof g) : Set (arithmeticSubgroup 𝔥))) (K.fin ⟨τ₀, h.1⟩)
        fun δ u => Subtype.ext (u τ₀ h0),
      ⊤, inferInstance, fun γ _ => ⟨γ.1, γ.2, fun _ _ => rfl⟩⟩
    · obtain ⟨e1, e2⟩ := ((d.mul τ u).2 γ).2 δ
      have := hn _ (a_mem_Icc d γ u)
      beta_reduce at e1 e2 this ⊢
      rw [e1, e2]
      field_simp
    · have e := d.wittVariables γ τ u
      have := norm_ne_zero_iff.2 (hn _ (a_mem_Icc d γ u))
      beta_reduce at e this ⊢
      rw [pow_one, pow_one] at e
      rw [← e, norm_mul, norm_mul, norm_inv]
      field_simp
  refine ⟨d, fun Γ W => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨c1, c2⟩ := closed_iff_separating.1 c
    refine ⟨closed_iff_separating.2 ⟨c1, fun τ u v => (c2 τ u v).imp fun f w => ⟨?_, w.2⟩⟩,
      (saturate_eq_self_iff d c1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨k, f1, -, C, e, hFinite35⟩ := w.1
      refine ⟨f1, 1 + |C| * g.factorial ^ k, e + g * k, fun τ u => ?_⟩
      obtain ⟨t1, t2⟩ : 1 ≤ growthWeight τ ∧ ∀ i j, |hcLe2 τ i j| ≤ growthWeight τ := ThetaZerosAsModularZeros.one_le_trace_and_entry_le (hcLe2 τ)
      have p := u.1.2.det_pos
      have a : ‖f τ‖ ^ 2 * (τ.map im).det ^ (1 * k) ≤ C * growthWeight τ ^ e := hFinite35 τ u _ (hSpecAll τ u)
      have b := Matrix.det_le (abv := AbsoluteValue.abs) (A := (τ.map im)⁻¹) fun i j => t2 (.inr i) (.inl j)
      rw [det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, nsmul_eq_mul] at b
      rw [one_mul, ← le_mul_inv_iff₀ (by positivity), ← inv_pow] at a
      have c : ‖f τ‖ ^ 2 ≤ |C| * growthWeight τ ^ e * (g.factorial * growthWeight τ ^ g) ^ k := a.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (pow_le_pow_left₀ (by positivity)
          ((le_abs_self _).trans b) k) (by positivity) (by positivity))
      rw [add_mul, one_mul]
      exact le_trans (b := 1 + ‖f τ‖ ^ 2) (by nlinarith [sq_nonneg (‖f τ‖ - 1), norm_nonneg (f τ)])
        (add_le_add (one_le_pow₀ t1) (c.trans_eq (by ring)))
    · obtain ⟨f, ⟨k, f1⟩, f2, hFinite35⟩ := c2 _ (a_mem_Icc d γ (c1 v)) n
      exact f2 ((f1.inv γ u τ (c1 v)).trans (mul_eq_zero_of_right _ (hFinite35 τ v)))
  obtain ⟨c1, c2⟩ := closed_iff_separating.1 ((hCond g 𝔥 _ _ _ _ D Γ W).2 c)
  refine closed_iff_separating.2 ⟨c1, fun τ u v => ?_⟩
  obtain ⟨f, ⟨k, f1, f2, C, hFinite35⟩, hfProp, hfSpec⟩ := c2 τ u v
  refine ⟨fun σ => f σ * (kernelDet σ τ₀)⁻¹ ^ k, ⟨k, DifferentiableOn.mul f1 ((hh.differentiableOn.inv fun τ u => hn _ u).pow k),
    fun γ x σ y => ?_, C, 0, fun σ y _ _ => ?_⟩, mul_ne_zero hfProp (pow_ne_zero k (inv_ne_zero (hn τ u))),
    fun σ y => mul_eq_zero_of_left (hfSpec σ y) _⟩
  · have e := f2 γ x σ y
    have := hn _ (a_mem_Icc d γ y)
    beta_reduce at e this ⊢
    rw [e, mul_pow, mul_pow, inv_pow (kernelDet (act2 _ _) _)]
    field_simp
  · refine le_trans (le_of_eq ?_) ((hFinite35 σ y).trans_eq (by rw [pow_zero, mul_one]))
    beta_reduce
    rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
    ring

end HermitianTransfer.SiegelGrowth
