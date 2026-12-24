/- Reading edition
Controls heights of images under multiplication by powers of X and of finite suprema, then
bounds the height of the generated family by a multiple of the section height plus an
explicit error.
-/

module
public import P.AuxiliaryBounds.E.ExpansionHeightCostEstimates
public import P.AuxiliaryBounds.F.FrobeniusFamilyScoreInvariance
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.G.GradedShiftSpanSaturation
public import P.Auxiliary.G.GradedProductCompatibility
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

namespace GeneratedFamilyHeight

theorem generated_sections_of_finite_basic {k : ℕ} (E : h.ExpansionData k) (e : ℕ) : h.W.Generated (E.sectionSubmodule e) := by
  unfold LocalModels.Data2.sectionSubmodule
  exact LocalModels.Determinant2.generated_iInf fun v =>
    SubmoduleModel.Generated.map _ (LocalModels.FiltrationTheory2.generated_sigma_tensor2 fun _ => (E.fin v).2 _)

theorem tau_nonneg {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : h.A.M.Sub κ) :
    0 ≤ h.A.tau2 t S := by
  unfold ArithmeticModel.tau2 ArithmeticModel.localDefect
  exact tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

omit [NumberField L] [IsGalois ℚ L] in
theorem toF_multMatrix_X_pow (i e e' : ℕ) :
    (toF (LocalModels.multMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      LocalModels.multMatrix ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, LocalModels.map_multMatrix]
  simp

theorem shift_matrix_rep_bounded (i e e' : ℕ) :
    entriesBoundedBy (reg2 h.b (toF (LocalModels.multMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L)) 1 := by
  rw [toF_multMatrix_X_pow]
  intro p q
  simp only [reg2, LocalModels.multMatrix, ← pow_add, Polynomial.coeff_X_pow]
  split_ifs
  · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp

theorem generated_and_score_bound_map_monomial {k : ℕ} (E : h.ExpansionData k) (e e' i : ℕ) :
    h.W.Generated ((E.sectionSubmodule e).map (LocalModels.multMatrix ((Polynomial.X : Polynomial L) ^ i) e e')) ∧
      -h.normalizedDegreeScore ((E.sectionSubmodule e).map (LocalModels.multMatrix ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.normalizedDegreeScore (E.sectionSubmodule e) + (2 * sizeLogCost (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := generated_sections_of_finite_basic h E e
  refine ⟨SubmoduleModel.Generated.map _ hG, ?_⟩
  have hExtApplied := h.toExt.score_kernel_image_bound (E.sectionSubmodule e) hG (LocalModels.multMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos
    (shift_matrix_rep_bounded h i e e')
  rw [toF_multMatrix_X_pow] at hExtApplied
  have hk := h.toExt.frobeniusFamilyScore_nonpos
    (E.sectionSubmodule e ⊓ (⊥ : h.W.M.Sub (Fin e')).comap2 (LocalModels.multMatrix ((Polynomial.X : Polynomial L) ^ i) e e'))
    (SubmoduleModel.Generated.inf hG (SubmoduleModel.Generated.comap _ (SubmoduleModel.Generated.bot _)))
  have ht : 0 ≤ h.A.tau2 (reg2 h.ω (LocalModels.multMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.sectionSubmodule e)) / Fintype.card h.D :=
    div_nonneg (tau_nonneg h _ _) (Nat.cast_nonneg _)
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_fin] at hExtApplied
  linarith

theorem sup_left {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.Generated (T i)) {B : ℝ} (hB : ∀ i, -h.normalizedDegreeScore (T i) ≤ B) (s : Finset ι) :
    h.W.Generated (s.sup T) ∧ -h.normalizedDegreeScore (s.sup T) ≤ s.card * (B + 4 * Fintype.card κ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨SubmoduleModel.Generated.bot _, by rw [h.toExt.score_bot]; simp⟩
  | insert a s ha ih =>
    obtain ⟨hw, hd⟩ := ih
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    refine ⟨SubmoduleModel.Generated.sup (hT a) hw, ?_⟩
    have h1 := h.score_join_meet_local_defect (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.frobeniusFamilyScore_nonpos _ (SubmoduleModel.Generated.inf (hT a) hw)
    have h3 := hB a
    simp only [Finset.sum_empty, add_zero] at h1
    push_cast
    linarith

theorem eventually_error_le_mul_scale (m : ℕ) : sizeLogCost m ≤ 2 * (m : ℝ) ^ 2 := by
  unfold sizeLogCost
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hl : Real.log (2 * m) ≤ 2 * m := Real.log_le_self (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl hm]

theorem tower_error_le {x e ld S frac G J mainTerm3 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (heLeTwiceRadius : e ≤ 2 * x) (hLdNonneg2 : 0 ≤ ld)
    (hS : 0 ≤ S) (hHalfLeLog : 1 / 2 ≤ frac) (exists_homogenization12 : mainTerm3 ≤ 2 * (e + (e + 2 * x)) ^ 2)
    (key : J ≤ (2 * x + 1) * (G + (2 * mainTerm3 + 2 * (e + (e + 2 * x)) * ld) + 4 * (e + 2 * x))) :
    J ≤ (2 * x + 1) * G + (640 + 48 * ld) * (x + 1) * (S + (x + 1) ^ 2 * frac) := by
  set n := x + 1 with hn
  set m := e + (e + 2 * x) with hm
  have hn1 : 1 ≤ n := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hMLeSixN : m ≤ 6 * n := by linarith
  have hMSqLe : m ^ 2 ≤ 36 * n ^ 2 := by nlinarith
  have hMLdLe : m * ld ≤ 6 * n * ld := mul_le_mul_of_nonneg_right hMLeSixN hLdNonneg2
  have hA : 2 * mainTerm3 + 2 * m * ld + 4 * (e + 2 * x) ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by nlinarith
  have hPolyNonneg : 0 ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by positivity
  have hTwoXAddOneNonneg : 0 ≤ 2 * x + 1 := by linarith
  have hB1 : (2 * x + 1) * (2 * mainTerm3 + 2 * m * ld + 4 * (e + 2 * x)) ≤
      (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_left hA hTwoXAddOneNonneg
  have hProdLe : (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤
      (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_right (by linarith) hPolyNonneg
  have hNSqLeCube : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hNSqLdLe : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right hNSqLeCube hLdNonneg2
  have hTwoNMulLe : (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤ (320 + 24 * ld) * n ^ 3 := by nlinarith
  have hc0 : 0 ≤ (640 + 48 * ld) * n := by positivity
  have hR1 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) ≤ (640 + 48 * ld) * n * (S + n ^ 2 * frac) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : n ^ 2 * (1 / 2) ≤ n ^ 2 * frac := mul_le_mul_of_nonneg_left hHalfLeLog (by positivity)
    linarith
  have hCoeffEq : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) = (320 + 24 * ld) * n ^ 3 := by ring
  have hExpandEq : (2 * x + 1) * (G + (2 * mainTerm3 + 2 * m * ld) + 4 * (e + 2 * x)) =
      (2 * x + 1) * G + (2 * x + 1) * (2 * mainTerm3 + 2 * m * ld + 4 * (e + 2 * x)) := by ring
  linarith

end GeneratedFamilyHeight

open GeneratedFamilyHeight in
theorem exists_generated_height_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.degree2 →
    -h.normalizedDegreeScore (E.shiftSpan e (e + 2 * E.degree2)) ≤ (2 * (E.degree2 : ℝ) + 1) * -h.normalizedDegreeScore (E.sectionSubmodule e) + scaledExpansionCost h c E 1 := by
  have hLdNonneg2 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨640 + 48 * Real.log (Fintype.card h.D), by positivity, fun {k} E e he1 heLeTwiceRadius => ?_⟩
  have hSupEq : E.shiftSpan e (e + 2 * E.degree2) = Finset.univ.sup (fun i : Fin (e + 2 * E.degree2 - e + 1) =>
      (E.sectionSubmodule e).map (LocalModels.multMatrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.degree2))) := by
    rw [Finset.sup_univ_eq_iSup]; rfl
  have key := (sup_left h (fun i : Fin (e + 2 * E.degree2 - e + 1) =>
      (E.sectionSubmodule e).map (LocalModels.multMatrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.degree2)))
    (fun i => (generated_and_score_bound_map_monomial h E e _ i).1) (fun i => (generated_and_score_bound_map_monomial h E e _ i).2) Finset.univ).2
  rw [← hSupEq] at key
  have hc : e + 2 * E.degree2 - e + 1 = 2 * E.degree2 + 1 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, hc] at key
  push_cast at key
  have hR : 1 ≤ E.degree2 := by omega
  have hx : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast hR
  have hOneLeECast : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have hELeRadius : (e : ℝ) ≤ 2 * E.degree2 := by exact_mod_cast heLeTwiceRadius
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.degree2 : ℝ) + 1) := by nlinarith
  have hHalfLeLog : 1 / 2 ≤ Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have exists_homogenization12 := eventually_error_le_mul_scale (e + (e + 2 * E.degree2))
  push_cast at exists_homogenization12
  unfold scaledExpansionCost
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  exact tower_error_le hx hOneLeECast hELeRadius hLdNonneg2 (sum_expansion_heights_nonneg h E) hHalfLeLog exists_homogenization12 key

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
