/- Reading edition
Proves that mapping a saturated family through an evaluation row at an integral point of
bounded house loses at most an explicit amount of normalized degree height.
-/

module
public import P.AuxiliaryBounds.E.ExpansionHeightCostEstimates
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.AuxiliaryBounds.T.TraceDualBasisCoordinateBounds
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.M.MatrixActionMembershipCalculus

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

namespace EvaluationHeightLoss

theorem log_bounds_of_le_twice_radius2 {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have hLogTwoLe : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have hTwoLogEq : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have hLogELe : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [hTwoLogEq]; exact Real.log_le_log (by positivity) hsq
  have hLogENonneg : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) hLogELe hLogENonneg (by positivity)

theorem tower_error_le {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have hLNonneg : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have hCoeffNNonneg : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg hCoeffNNonneg hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hLNonneg hn2) hCoeffNNonneg
  have hTwoLeCoeffN : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right hTwoLeCoeffN (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have hAMono : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have hBMono : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have hNLNonneg : 0 ≤ n * l := mul_nonneg (by linarith) hLNonneg
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end EvaluationHeightLoss

theorem exists_eval_row_height_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.degree2 →
      -h.normalizedDegreeScore ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) ≤ -h.normalizedDegreeScore (E.shiftPreimageFamily e e) + scaledExpansionCost h c E Hp := by
  obtain ⟨regConst, hOneLeConst, hreg⟩ := TraceBounds2.exists_coord_matrix_entry_bound h
  have hLogCardNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hLogConstNonneg : 0 ≤ Real.log regConst := Real.log_nonneg hOneLeConst
  refine ⟨2 * Real.log regConst + 8 * Real.log (Fintype.card h.D) + 10, by positivity,
    fun {k} E p Hp _ hHp h1 h2 e he1 hELeTwiceRadius => ?_⟩
  have hw : h.W.Generated (E.shiftPreimageFamily e e) := (E.toData2.word_saturatedFamily_and_sections (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := LocalModels.evalRow p e
  have htF : (toF t : Matrix Unit (Fin e) L) = LocalModels.evalRow ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, LocalModels.evalRow]
  have hOneLeHp : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have hHouseBound : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, LocalModels.evalRow]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have hRegBound := hreg t _ hHouseBound
  have hBoundPos : 0 < regConst * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have hExtBound := h.toExt.score_kernel_image_bound (E.shiftPreimageFamily e e) hw t hBoundPos hRegBound
  rw [htF] at hExtBound
  have hk : h.W.Generated (E.shiftPreimageFamily e e ⊓ (⊥ : h.W.M.Sub Unit).comap2 (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) :=
    SubmoduleModel.Generated.inf hw (SubmoduleModel.Generated.comap _ (SubmoduleModel.Generated.bot _))
  have hK := h.toExt.frobeniusFamilyScore_nonpos _ hk
  have hτ : 0 ≤ h.A.tau2 (reg2 h.ω t) (h.e (Fin e) (E.shiftPreimageFamily e e)) / Fintype.card h.D :=
    div_nonneg (GeneratedSubmoduleCone.tau_nonneg _ (h.generated_e _ hw)) (Nat.cast_nonneg _)
  have hlg : FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ FiniteRankModel.size2 (⊤ : h.W.M.Sub Unit) := FiniteRankModel.dim_strictMono.monotone le_top
      _ = 1 := by rw [FiniteRankModel.dim_top, h.W.mass]; simp
  have hLogMulEq : Real.log (regConst * (Hp : ℝ) ^ (e - 1)) = Real.log regConst + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have hLogBoundNonneg : 0 ≤ Real.log (regConst * (Hp : ℝ) ^ (e - 1)) := by
    rw [hLogMulEq]; have := Real.log_nonneg hOneLeHp; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at hExtBound
  push_cast at hExtBound
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hOneLeH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hELeRadius : (e : ℝ) ≤ 2 * E.degree2 := by exact_mod_cast hELeTwiceRadius
  have hOneLeE : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, hLogConstBound⟩ := EvaluationHeightLoss.log_bounds_of_le_twice_radius2 hELeRadius hOneLeE hRadiusNonneg hOneLeH
  have hFuncBound : sizeLogCost (e + 1) ≤ 2 * ((E.degree2 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1))) := by
    unfold sizeLogCost; push_cast; exact hLogConstBound
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.degree2 : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have hLogHpNonneg : 0 ≤ Real.log Hp := Real.log_nonneg hOneLeHp
  have hPowLogLe : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.degree2 : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem hLogHpNonneg
  have hMapBound : FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) *
      Real.log (regConst * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (regConst * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg hLogBoundNonneg
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.degree2 : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) hLogCardNonneg
  have hLogSumLe : Real.log regConst + 2 * ((E.degree2 : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.degree2 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)))) +
      4 * ((E.degree2 : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      scaledExpansionCost h (2 * Real.log regConst + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [scaledExpansionCost_eq_mul_bracket]
    unfold expansionHeightCost
    exact EvaluationHeightLoss.tower_error_le (by linarith) hℓ (sum_expansion_heights_nonneg h E) hLogConstNonneg hLogCardNonneg hLogHpNonneg
  linarith [hLogMulEq]

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
