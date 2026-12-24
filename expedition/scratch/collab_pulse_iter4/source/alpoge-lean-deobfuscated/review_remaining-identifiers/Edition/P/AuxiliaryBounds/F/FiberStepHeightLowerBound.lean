/- Reading edition
Relates generic fiber steps of expansion data to evaluation row images, bounds houses of
evaluation entries, and lower bounds the height of each fiber step for unipotent shear
data.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.AuxiliaryBounds.F.FiltrationDegreeEstimates
public import P.AuxiliaryBounds.T.TraceDualBasisCoordinateBounds
public import P.AuxiliaryBounds.S.SectionFiltrationShift
public import P.AuxiliaryBounds.U.UnipotentRowEvaluationHeights
public import P.AuxiliaryBounds.S.ShiftMatrixInverseScore
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.G.GradedShiftSpanSaturation
public import P.Auxiliary.G.GradedProductCompatibility

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory
namespace FiberStepHeights
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem generated_sections_of_finite_basic {k : ℕ} (E : h.ExpansionData k) (e : ℕ) : h.W.Generated (E.sectionSubmodule e) := by
  unfold LocalModels.Data2.sectionSubmodule
  exact LocalModels.Determinant2.generated_iInf fun v =>
    SubmoduleModel.Generated.map _ (LocalModels.FiltrationTheory2.generated_sigma_tensor2 fun _ => (E.fin v).2 _)

omit [IsGalois ℚ L] in
theorem toF_evalRow_cast (Q e : ℕ) :
    toF (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) e) = LocalModels.evalRow ((Q : L), (1 : L)) e := by
  ext u i
  simp [toF, LocalModels.evalRow]

omit [IsGalois ℚ L] in
theorem house_evalRow_le_pow {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (u : Unit) (i : Fin (e + 1)) :
    NumberField.house (((LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (e + 1)) u i : 𝓞 L) : L) ≤ (Q : ℝ) ^ e := by
  have hi : (i : ℕ) ≤ e := Nat.lt_succ_iff.1 i.2
  have hHouseQEq : NumberField.house ((Q : L)) = Q := by
    have := NumberField.house_intCast (K := L) (Q : ℤ)
    simpa using this
  simp only [LocalModels.evalRow, one_pow, mul_one]
  push_cast
  rw [NumberField.house_pow, hHouseQEq]
  exact pow_le_pow_right₀ (by exact_mod_cast hQ) hi

theorem genericFiber_step_eq_map {k : ℕ} (E : h.ExpansionData k) {p : L × L} (hp : E.IsAdapted p) (j : ℕ) :
    (E.eval2 p).step ((E.degree2 : ℝ) - j) = (E.sectionSubmodule (j + 1)).map (LocalModels.evalRow p (j + 1)) := by
  rw [E.toData2.eval_step_eq_map hp, FiltrationDegree.stepIndex_eq_succ h E (j := j) (a := (E.degree2 : ℝ) - j) ⟨by linarith, le_refl _⟩]

theorem dim_generic_fiber_step_eq_rho {k : ℕ} (E : h.ExpansionData k) {p : L × L} (hp : E.IsAdapted p) (j : ℕ) :
    FiniteRankModel.size2 ((E.eval2 p).step ((E.degree2 : ℝ) - j)) = E.rho2 (j + 1) := by
  rw [genericFiber_step_eq_map h E hp j, ← E.toData2.eval_generatedFamily_off_support (j + 1) hp, (E.toData2.generatedFamily (j + 1)).dim_eval_eq_growthRate hp.1,
    E.toData2.growthRate_generatedFamily]

theorem dim_sections_succ_eq_add_rho {k : ℕ} (E : h.ExpansionData k) (j : ℕ) :
    FiniteRankModel.size2 (E.sectionSubmodule (j + 1)) = FiniteRankModel.size2 (E.sectionSubmodule j) + E.rho2 (j + 1) := by
  simp [LocalModels.Data2.rho2]

theorem mul_rho_sub_degree_le_dim_saturated_family {k : ℕ} (E : h.ExpansionData k) (e : ℕ) :
    e * E.rho2 e - (E.toData2.generatedFamily e).degree4 ≤ FiniteRankModel.size2 (E.toData2.shiftPreimageFamily e e) := by
  have hm := (E.toData2.generatedFamily e).monotone_growth_deficit
  have ht := (E.toData2.generatedFamily_hasFiniteDegree e).tendsto_pairing
  have := hm.ge_of_tendsto ht e
  rw [E.toData2.growthRate_generatedFamily] at this
  have hb : (E.toData2.generatedFamily e).b e = E.toData2.shiftPreimageFamily e e := rfl
  rw [hb] at this
  linarith

theorem dim_le_one_unit (S : h.W.M.Sub Unit) : FiniteRankModel.size2 S ≤ 1 := by
  calc _ ≤ FiniteRankModel.size2 (⊤ : h.W.M.Sub Unit) := FiniteRankModel.dim_strictMono.monotone le_top
    _ = 1 := by rw [FiniteRankModel.dim_top, h.W.mass]; simp

theorem exists_step_height_lower_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) {Q : ℕ}, 1 ≤ Q →
    (∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) → ∀ {j : ℕ}, j < 2 * E.degree2 →
    h.normalizedDegreeScore (E.sectionSubmodule (j + 1)) - h.normalizedDegreeScore (E.sectionSubmodule j) - Real.log Q * (E.toData2.generatedFamily (j + 1)).degree4 -
        c * ((E.degree2 : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((E.degree2 : ℝ) + 1)) ≤
      h.normalizedDegreeScore ((E.eval2 ((Q : L), 1)).step ((E.degree2 : ℝ) - j)) := by
  obtain ⟨compatFactor, hCompatFactorSpec, hDivEq⟩ := ShiftMatrixScore.frobeniusScore_shift_le h
  obtain ⟨normConstant, hOneLeNormConstant, hnorm⟩ := TraceBounds2.exists_coord_matrix_entry_bound h
  have hLogConstNonneg : 0 ≤ Real.log normConstant := Real.log_nonneg hOneLeNormConstant
  refine ⟨Real.log normConstant + 8 + 4 * compatFactor, by positivity, fun {k} E {Q} hQ hg {j} hj => ?_⟩
  have hp : E.IsAdapted ((Q : L), 1) := FiltrationDegree.isAdapted_unipotent_pair h E hg hQ
  have hQCastPos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNormConstantQPowPos : 0 < normConstant * (Q : ℝ) ^ j := mul_pos (by linarith) (pow_pos hQCastPos j)
  have hN : entriesBoundedBy (reg2 h.b (toF (LocalModels.evalRow ((Q : 𝓞 L), (1 : 𝓞 L)) (j + 1)))) (normConstant * (Q : ℝ) ^ j) :=
    hnorm _ _ (fun u i => house_evalRow_le_pow hQ j u i)
  have hvol := h.toExt.score_kernel_image_bound (E.sectionSubmodule (j + 1)) (generated_sections_of_finite_basic h E (j + 1)) _ hNormConstantQPowPos hN
  rw [toF_evalRow_cast, SectionShift.sections_succ_inf_comap_eq_map_shift h E hp j, ← genericFiber_step_eq_map h E hp j] at hvol
  have hDivEqAtJ := hDivEq (E.sectionSubmodule j) (generated_sections_of_finite_basic h E j) hQ
  have hSuccEstimate := UnipotentEvaluation.log_mul_dim_drop_le_tau h E hg hQ (e := j + 1) (by omega) (by omega)
  have hlg := dim_generic_fiber_step_eq_rho h E hp j
  have h3 := mul_rho_sub_degree_le_dim_saturated_family h E (j + 1)
  have h4 := dim_sections_succ_eq_add_rho h E j
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  have hLogQMulEq := congrArg (Real.log Q * ·) h4
  have hLogNormConstantQPow : Real.log (normConstant * (Q : ℝ) ^ j) = Real.log normConstant + j * Real.log Q := by
    rw [Real.log_mul (by linarith) (pow_pos hQCastPos j).ne', Real.log_pow]
  rw [hLogNormConstantQPow, hlg] at hvol
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  push_cast at hvol h5 hLogQMulEq
  have hρ : E.rho2 (j + 1) ≤ 1 := by rw [← hlg]; exact dim_le_one_unit h _
  have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  have hm1 : (1 : ℝ) ≤ (E.degree2 : ℝ) + 1 := by linarith [(Nat.cast_nonneg E.degree2 : (0 : ℝ) ≤ E.degree2)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j : ℝ) + 1 + 1 ≤ 2 * ((E.degree2 : ℝ) + 1) := by
    have : (j : ℝ) + 1 ≤ 2 * E.degree2 := by exact_mod_cast hj
    linarith
  have hdm : 1 ≤ 4 * (Fintype.card h.D : ℝ) * ((E.degree2 : ℝ) + 1) := by nlinarith
  have hLogFourLeLogProduct : Real.log 4 ≤ Real.log (4 * Fintype.card h.D * ((E.degree2 : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hOneLeLogFour : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hOneLeLogProduct : 1 ≤ Real.log (4 * Fintype.card h.D * ((E.degree2 : ℝ) + 1)) := le_trans hOneLeLogFour hLogFourLeLogProduct
  set m : ℝ := (E.degree2 : ℝ) + 1 with hm
  set ℓ : ℝ := Real.log (4 * Fintype.card h.D * m) with hℓ
  have hOneLeMulEll : 1 ≤ m * ℓ := one_le_mul_of_one_le_of_one_le hm1 hOneLeLogProduct
  have hLogConstantMulBound : Real.log normConstant * E.rho2 (j + 1) ≤ Real.log normConstant * m * ℓ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hLogConstNonneg
  have hSuccSuccBound : sizeLogCost (j + 1 + 1) ≤ 2 * m * ℓ := by
    unfold sizeLogCost
    push_cast
    have hl : Real.log (2 * ((j : ℝ) + 1 + 1)) ≤ ℓ := Real.log_le_log (by positivity) (by nlinarith)
    have hLogNonneg36 : 0 ≤ Real.log (2 * ((j : ℝ) + 1 + 1)) := Real.log_nonneg (by linarith)
    exact mul_le_mul hjm hl hLogNonneg36 (by positivity)
  have hLogCardDLeEll : Real.log (Fintype.card h.D) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have hLogCardDNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_nonneg hd
  have hSuccSuccLogCardBound : ((j : ℝ) + 1 + 1) * Real.log (Fintype.card h.D) ≤ 2 * m * ℓ :=
    mul_le_mul hjm hLogCardDLeEll hLogCardDNonneg (by linarith)
  have hCompatLogProductBound : compatFactor * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 4 * compatFactor * m * ℓ := by
    have hj1 : (j : ℝ) + 1 ≤ 2 * m := by linarith
    have hOneMulOneLeCardDM : (1 : ℝ) * 1 ≤ Fintype.card h.D * m := mul_le_mul hd hm1 zero_le_one (by linarith)
    have hFourCardDNonneg : (0 : ℝ) ≤ 4 * Fintype.card h.D := by linarith
    have hOneMulOneLeCardDSucc : (1 : ℝ) * 1 ≤ Fintype.card h.D * ((j : ℝ) + 1) := mul_le_mul hd (by linarith) zero_le_one (by linarith)
    have hl : Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 2 * ℓ := by
      rw [show 2 * ℓ = Real.log ((4 * Fintype.card h.D * m) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      refine Real.log_le_log (by linarith) ?_
      calc 4 * (Fintype.card h.D : ℝ) * ((j : ℝ) + 1) ≤ 4 * Fintype.card h.D * (2 * m) :=
            mul_le_mul_of_nonneg_left hj1 hFourCardDNonneg
        _ = 2 * (4 * Fintype.card h.D * m) := by ring
        _ ≤ (4 * Fintype.card h.D * m) * (4 * Fintype.card h.D * m) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = (4 * Fintype.card h.D * m) ^ 2 := by ring
    have hLogNonneg36 : 0 ≤ Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    calc compatFactor * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1))
        ≤ compatFactor * (2 * m) * (2 * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj1 hCompatFactorSpec) hl hLogNonneg36 (by positivity)
      _ = 4 * compatFactor * m * ℓ := by ring
  linarith

end FiberStepHeights
end ZeroEstimates.Field
