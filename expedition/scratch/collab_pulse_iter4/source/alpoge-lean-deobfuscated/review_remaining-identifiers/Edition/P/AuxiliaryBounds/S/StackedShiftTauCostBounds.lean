/- Reading edition
Bounds tau values of stacked expansion filtrations under shift matrices via Frobenius
scores and size-log costs, combining entry bounds and arithmetic estimates into a scaled
cost bound.
-/

module
public import P.AuxiliaryBounds.E.ExpansionHeightCostEstimates
public import P.AuxiliaryBounds.S.SaturatedSectionHeightBound
public import P.AuxiliaryBounds.S.StackedSubobjectReductions
public import P.AuxiliaryBounds.F.FrobeniusFamilyScoreInvariance
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.Auxiliary.S.StackedShiftMatricesForJets
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.Auxiliary.G.GradedShiftSpanSaturation
public import P.Auxiliary.G.GradedProductCompatibility
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors.ReductionDefect
open AuxiliaryTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

namespace StackedShiftBounds

theorem generated_sections6 {k : ℕ} (E : h.ExpansionData k) (e : ℕ) : h.W.Generated (E.sectionSubmodule e) := by
  unfold LocalModels.Data2.sectionSubmodule
  exact LocalModels.Determinant2.generated_iInf fun v =>
    SubmoduleModel.Generated.map _ (LocalModels.FiltrationTheory2.generated_sigma_tensor2 fun _ => (E.fin v).2 _)

theorem entries_bounded_reg_of_int {ι κ : Type} (t : Matrix κ ι ℤ) {N : ℝ} (hN : 0 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    entriesBoundedBy (reg2 h.b (toF (toCoordPolynomial t : Matrix κ ι (𝓞 L)) : Matrix κ ι L)) N := by
  intro p q
  have e1 : (toF (toCoordPolynomial t : Matrix κ ι (𝓞 L)) : Matrix κ ι L) p.1 q.1 = ((t p.1 q.1 : ℤ) : L) := by
    simp [toF, toCoordPolynomial]
  simp only [reg2, e1]
  rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs
  · simpa using ht p.1 q.1
  · simpa using hN

theorem tau_stack_le_score_bound {k : ℕ} (E : h.ExpansionData k) (e e' : ℕ) :
    h.A.tau2 (reg2 h.ω (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e e') : Matrix _ _ (𝓞 L)))
        (h.e _ (SubmoduleModel.Sub.stack fun _ : Fin (e' - e + 1) => E.sectionSubmodule e)) / Fintype.card h.D ≤
      ((e' - e + 1 : ℕ) : ℝ) * -h.normalizedDegreeScore (E.sectionSubmodule e) +
        (2 * sizeLogCost (e * (e' - e + 1) + e') +
          2 * (((e * (e' - e + 1) : ℕ) : ℝ) + (e' : ℝ)) * Real.log (Fintype.card h.D)) := by
  have hG := generated_sections6 h E e
  have hS : h.W.Generated (SubmoduleModel.Sub.stack fun _ : Fin (e' - e + 1) => E.sectionSubmodule e) := generated_stack h _ fun _ => hG
  have hN := entries_bounded_reg_of_int h (PrimeDefects2.stackedShiftMatrix e e') zero_le_one (PrimeDefects2.stackedShiftMatrix_entries_le_one e e')
  have hMatrixExt := h.toExt.score_kernel_image_bound _ hS (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e e') : Matrix _ _ (𝓞 L)) one_pos hN
  have hk := h.toExt.frobeniusFamilyScore_nonpos _ (SubmoduleModel.Generated.inf hS (SubmoduleModel.Generated.comap
    (toF (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) (SubmoduleModel.Generated.bot _)))
  have hi := h.toExt.frobeniusFamilyScore_nonpos _ (SubmoduleModel.Generated.map
    (toF (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) hS)
  have hpi := score_stack h (fun _ : Fin (e' - e + 1) => E.sectionSubmodule e) fun _ => hG
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_prod, Fintype.card_fin] at hMatrixExt
  rw [hpi] at hMatrixExt
  linarith

theorem size_log_cost_le2 {m : ℕ} {n H : ℝ} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    sizeLogCost m ≤ 3 * (m : ℝ) * Real.log (2 * H * n) := by
  unfold sizeLogCost
  have hTwoMulMPos : 0 < 2 * (m : ℝ) := by linarith
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hNLeHMulN : n ≤ H * n := by nlinarith
  have hNCubeLeHNCube : n ^ 3 ≤ (H * n) ^ 3 := pow_le_pow_left₀ (by linarith) hNLeHMulN 3
  have hb : 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 := by
    have : (2 * H * n) ^ 3 = 8 * (H * n) ^ 3 := by ring
    rw [this]; nlinarith
  have hl := Real.log_le_log hTwoMulMPos hb
  rw [Real.log_pow] at hl
  push_cast at hl
  have hm0 : (0 : ℝ) ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hm0]

theorem error_arith_bound {x e ld S logTerm3 m mainTerm2 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (heLeTwiceRadius : e ≤ 2 * x) (hLdNonneg : 0 ≤ ld)
    (hS : 0 ≤ S) (hHalfLeLog2 : 1 / 2 ≤ logTerm3) (hm : m = e * (2 * x + 1) + (e + 2 * x)) (exists_homogenization12 : mainTerm2 ≤ 3 * m * logTerm3) :
    2 * mainTerm2 + 2 * m * ld ≤ (24 + 16 * ld) * (x + 1) * (S + (x + 1) ^ 2 * logTerm3) := by
  set n := x + 1 with hn
  have hn1 : 1 ≤ n := by linarith
  have hmLe7 : m ≤ 4 * n ^ 2 := by rw [hm]; nlinarith
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith
  have hBoxIndexNonneg : 0 ≤ logTerm3 := by linarith
  have h1 : 2 * mainTerm2 ≤ 24 * n ^ 2 * logTerm3 := by nlinarith [mul_le_mul_of_nonneg_right hmLe7 hBoxIndexNonneg]
  have h2 : 2 * m * ld ≤ 8 * n ^ 2 * ld := by nlinarith [mul_le_mul_of_nonneg_right hmLe7 hLdNonneg]
  have hNSqLeNCube : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : 24 * n ^ 2 * logTerm3 ≤ 24 * n ^ 3 * logTerm3 := by nlinarith [mul_le_mul_of_nonneg_right hNSqLeNCube hBoxIndexNonneg]
  have h4 : 8 * n ^ 2 * ld ≤ 16 * ld * n ^ 3 * logTerm3 := by
    have a : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right hNSqLeNCube hLdNonneg
    have b : 0 ≤ n ^ 3 * ld := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hHalfLeLog2 b]
  have h5 : (24 + 16 * ld) * n ^ 3 * logTerm3 ≤ (24 + 16 * ld) * n * (S + n ^ 2 * logTerm3) := by
    have c0 : 0 ≤ (24 + 16 * ld) * n := by positivity
    have : (24 + 16 * ld) * n * (S + n ^ 2 * logTerm3) = (24 + 16 * ld) * n * S + (24 + 16 * ld) * n ^ 3 * logTerm3 := by
      ring
    rw [this]
    nlinarith [mul_nonneg c0 hS]
  nlinarith

end StackedShiftBounds

open StackedShiftBounds in
theorem exists_scaled_cost_tau_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.degree2 →
    h.A.tau2 (reg2 h.ω (toCoordPolynomial (PrimeDefects2.stackedShiftMatrix e (e + 2 * E.degree2)) : Matrix _ _ (𝓞 L)))
        (h.e _ (SubmoduleModel.Sub.stack fun _ : Fin (e + 2 * E.degree2 - e + 1) => E.sectionSubmodule e)) / Fintype.card h.D ≤
      scaledExpansionCost h c E 1 := by
  obtain ⟨c0, hc0, hg⟩ := exists_neg_saturated_height_bound h
  have hLdNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨2 * max 1 c0 + (24 + 16 * Real.log (Fintype.card h.D)), by positivity,
    fun {k} E e he1 heLeTwiceRadius => ?_⟩
  have hIntervalBound := tau_stack_le_score_bound h E e (e + 2 * E.degree2)
  have hc : e + 2 * E.degree2 - e + 1 = 2 * E.degree2 + 1 := by omega
  have hIntervalLengthCast : ((e + 2 * E.degree2 - e + 1 : ℕ) : ℝ) = 2 * (E.degree2 : ℝ) + 1 := by rw [hc]; push_cast; ring
  have hK : (((e * (e + 2 * E.degree2 - e + 1) : ℕ) : ℝ) + ((e + 2 * E.degree2 : ℕ) : ℝ)) =
      (e : ℝ) * (2 * E.degree2 + 1) + ((e : ℝ) + 2 * E.degree2) := by rw [hc]; push_cast; ring
  have hM : ((e * (e + 2 * E.degree2 - e + 1) + (e + 2 * E.degree2) : ℕ) : ℝ) =
      (e : ℝ) * (2 * E.degree2 + 1) + ((e : ℝ) + 2 * E.degree2) := by rw [← hK]; push_cast; ring
  rw [hIntervalLengthCast, hK] at hIntervalBound
  have hR : 1 ≤ E.degree2 := by omega
  have hx : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast hR
  have hOneLeECast : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have hELeRadius : (e : ℝ) ≤ 2 * E.degree2 := by exact_mod_cast heLeTwiceRadius
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.degree2 : ℝ) + 1) := by nlinarith
  have hHalfLeLog2 : 1 / 2 ≤ Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have hm1 : (1 : ℝ) ≤ ((e * (e + 2 * E.degree2 - e + 1) + (e + 2 * E.degree2) : ℕ) : ℝ) := by
    rw [hM]; nlinarith
  have hmLe7 : ((e * (e + 2 * E.degree2 - e + 1) + (e + 2 * E.degree2) : ℕ) : ℝ) ≤ 4 * ((E.degree2 : ℝ) + 1) ^ 2 := by
    rw [hM]; nlinarith
  have exists_homogenization12 := size_log_cost_le2 hm1 hmLe7 (by linarith) hH
  rw [hM] at exists_homogenization12
  have hCombinedBound := error_arith_bound hx hOneLeECast hELeRadius hLdNonneg (sum_expansion_heights_nonneg h E) hHalfLeLog2 rfl exists_homogenization12
  have hGAtE := hg E e he1 heLeTwiceRadius
  have hcop := mul_heightBound_le_scaledCost h (c := c0) E (Hp := 1) le_rfl
  have hFactorNonneg : (0 : ℝ) ≤ 2 * (E.degree2 : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hGAtE hFactorNonneg
  rw [← scaledExpansionCost_add_coeff]
  have hb : scaledExpansionCost h (24 + 16 * Real.log (Fintype.card h.D)) E 1 =
      (24 + 16 * Real.log (Fintype.card h.D)) * ((E.degree2 : ℝ) + 1) *
        (∑ v, h.negativeDegreeIntegral (E.z v) + ((E.degree2 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1))) := by
    unfold scaledExpansionCost; simp
  rw [hb]
  linarith

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts.ReductionErrors.ReductionDefect
