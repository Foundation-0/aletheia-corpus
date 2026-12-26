/- Reading edition
Computes the cardinality of a jet index type as twice the total of its ranks, and bounds
weighted sums of local dimension jumps by heights plus a logarithmic error term.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.ZeroEstimates.J.JetSymmetricPowerMatrixBounds
public import P.AuxiliaryBounds.B.BinomialRowFactorDimensionBounds
public import P.AuxiliaryBounds.T.TraceDualBasisCoordinateBounds
public import P.AuxiliaryBounds.S.SupportReductionHeightEstimate

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace LocalEvaluationBound
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem card_jetIndex_eq {k : ℕ} (R : Fin k → ℕ) : Fintype.card (SupportReduction.JetIndex R) = 2 * ∑ v, R v := by
  simp [SupportReduction.JetIndex, Fintype.card_sigma, Finset.mul_sum]

theorem tower_error_le {supportedSet d H : ℝ} (hOneLeScale12 : 1 ≤ supportedSet) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e : ℕ} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * Real.log (supportedSet * (2 * H) ^ (e - 1)) + 3 * sizeLogCost (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤
      (80 + 20 * (Real.log supportedSet + Real.log d) / Real.log 2) * (n : ℝ) ^ 2 * Real.log (2 * H * n) := by
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ := Real.log (2 * H * n) with hΛ
  have hTwoLeDoubleHn : 2 ≤ 2 * H * n := by nlinarith
  have hLogTwoLeLambda : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) hTwoLeDoubleHn
  have hLambdaNonneg : 0 ≤ Λ := hLogTwoPos.le.trans hLogTwoLeLambda
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hlH : Real.log (2 * H) ≤ Λ := Real.log_le_log (by linarith) (by nlinarith)
  have hLogConstNonneg : 0 ≤ Real.log supportedSet := Real.log_nonneg hOneLeScale12
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg hd
  set a := Real.log supportedSet / Real.log 2 with ha
  set b := Real.log d / Real.log 2 with hb
  have ha0 : 0 ≤ a := div_nonneg hLogConstNonneg hLogTwoPos.le
  have hBNonneg : 0 ≤ b := div_nonneg hLogDNonneg hLogTwoPos.le
  have hca : Real.log supportedSet = a * Real.log 2 := by rw [ha]; field_simp
  have hdb : Real.log d = b * Real.log 2 := by rw [hb]; field_simp
  have hLogCLeALambda : Real.log supportedSet ≤ a * Λ := by rw [hca]; exact mul_le_mul_of_nonneg_left hLogTwoLeLambda ha0
  have hLogDLeBLambda : Real.log d ≤ b * Λ := by rw [hdb]; exact mul_le_mul_of_nonneg_left hLogTwoLeLambda hBNonneg
  have hsplit : (80 + 20 * (Real.log supportedSet + Real.log d) / Real.log 2) = 80 + 20 * (a + b) := by
    rw [ha, hb]; field_simp
  rw [hsplit]
  have hLogMulPowEq : Real.log (supportedSet * (2 * H) ^ (e - 1)) = Real.log supportedSet + ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have hPredELeTwiceN : ((e - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : e - 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have hLogMulPowLe : Real.log (supportedSet * (2 * H) ^ (e - 1)) ≤ a * Λ + 2 * n * Λ := by
    rw [hLogMulPowEq]
    have : ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) ≤ 2 * n * Λ :=
      mul_le_mul hPredELeTwiceN hlH hLogTwoHNonneg (by positivity)
    linarith
  have hCastSumLeSixN : ((e + 2 * (2 * n) : ℕ) : ℝ) ≤ 6 * n := by
    have : e + 2 * (2 * n) ≤ 6 * n := by omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ ((e + 2 * (2 * n) : ℕ) : ℝ) := by
    have : 1 ≤ e + 2 * (2 * n) := by omega
    exact_mod_cast this
  have hLogSixLeThreeLogTwo : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlm : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ 4 * Λ := by
    have h12 : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ Real.log (6 * (2 * H * n)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by nlinarith), ← hΛ] at h12
    linarith
  have hCardTermLe : sizeLogCost (e + 2 * (2 * n)) ≤ 6 * n * (4 * Λ) := by
    unfold sizeLogCost
    exact mul_le_mul hCastSumLeSixN hlm (Real.log_nonneg (by linarith)) (by positivity)
  have hSumCastsLeSixN : ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) ≤ 6 * n := by
    have : (e : ℝ) ≤ 2 * n := by exact_mod_cast he
    push_cast; linarith
  have hTripleSumLogDLe : 3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤ 18 * n * (b * Λ) := by
    have := mul_le_mul hSumCastsLeSixN hLogDLeBLambda hLogDNonneg (by positivity)
    linarith
  have hTwiceNLogMulPowLe : ((2 * n : ℕ) : ℝ) * Real.log (supportedSet * (2 * H) ^ (e - 1)) ≤ 2 * n * (a * Λ + 2 * n * Λ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hLogMulPowLe (by positivity)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hALambdaNonneg : 0 ≤ a * Λ := mul_nonneg ha0 hLambdaNonneg
  have hBLambdaNonneg : 0 ≤ b * Λ := mul_nonneg hBNonneg hLambdaNonneg
  have hNALambdaLeSq : (n : ℝ) * (a * Λ) ≤ (n : ℝ) ^ 2 * (a * Λ) := mul_le_mul_of_nonneg_right hnn hALambdaNonneg
  have hNBLambdaLeSq : (n : ℝ) * (b * Λ) ≤ (n : ℝ) ^ 2 * (b * Λ) := mul_le_mul_of_nonneg_right hnn hBLambdaNonneg
  have hNLambdaLeSq : (n : ℝ) * Λ ≤ (n : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right hnn hLambdaNonneg
  have hNSqALambdaNonneg : 0 ≤ (n : ℝ) ^ 2 * (a * Λ) := by positivity
  have hNSqBLambdaNonneg : 0 ≤ (n : ℝ) ^ 2 * (b * Λ) := by positivity
  have hNSqLambdaNonneg : 0 ≤ (n : ℝ) ^ 2 * Λ := by positivity
  have x1 : 2 * (n : ℝ) * (a * Λ + 2 * n * Λ) = 2 * ((n : ℝ) * (a * Λ)) + 4 * ((n : ℝ) ^ 2 * Λ) := by ring
  have hLambdaProductEq : 3 * (6 * (n : ℝ) * (4 * Λ)) = 72 * ((n : ℝ) * Λ) := by ring
  have hBLambdaAssoc : 18 * (n : ℝ) * (b * Λ) = 18 * ((n : ℝ) * (b * Λ)) := by ring
  have hQuadraticExpand : (80 + 20 * (a + b)) * (n : ℝ) ^ 2 * Λ =
      80 * ((n : ℝ) ^ 2 * Λ) + 20 * ((n : ℝ) ^ 2 * (a * Λ)) + 20 * ((n : ℝ) ^ 2 * (b * Λ)) := by ring
  rw [x1] at hTwiceNLogMulPowLe
  rw [hBLambdaAssoc] at hTripleSumLogDLe
  rw [hQuadraticExpand]
  have hTripleTermLe : 3 * sizeLogCost (e + 2 * (2 * n)) ≤ 72 * ((n : ℝ) * Λ) := by rw [← hLambdaProductEq]; linarith
  linarith

theorem exists_weighted_dim_jump_bound : ∃ c : ℝ, ∀ {k : ℕ} (E : h.ExpansionData k) (s : Finset (Place2 L)) (x : Place2 L → ℝ),
    (∀ p ∈ s, ∃ E' : LocalModels.Data2 (h.A.res p.1.P).M k, E.IsReduction p E' ∧
      x p = ∑ e ∈ Finset.Icc 1 (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e))) →
    ∑ p ∈ s, x p * h.logPrimeWeight p ≤
      2 * E.degree2 * (∑ v, h.negativeDegreeIntegral (E.z v) + c * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) := by
  classical
  obtain ⟨supportedSet, hOneLeScale12, hN⟩ := TraceBounds2.exists_coord_matrix_entry_bound h
  have hOneLeCardD : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have h1 : 0 < Module.finrank ℚ L := Module.finrank_pos
    rw [Module.finrank_eq_card_basis h.b] at h1
    exact_mod_cast h1
  refine ⟨80 + 20 * (Real.log supportedSet + Real.log (Fintype.card h.D)) / Real.log 2, ?_⟩
  intro k E s x hx
  obtain ⟨hW, hD⟩ := SupportReductionHeight.generated_and_neg_le_sum_heights h E
  set c := 80 + 20 * (Real.log supportedSet + Real.log (Fintype.card h.D)) / Real.log 2 with hc
  have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have key : ∀ e ∈ Finset.Icc 1 (2 * E.degree2), ∀ g : Place2 L → ℝ,
      (∀ p ∈ s, ∃ E' : LocalModels.Data2 (h.A.res p.1.P).M k, E.IsReduction p E' ∧
        g p = FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)) →
      ∑ p ∈ s, g p * h.logPrimeWeight p ≤ ∑ v, h.negativeDegreeIntegral (E.z v) + c * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by
    intro e he g hg
    obtain ⟨he1, heLeTotalRadius⟩ := Finset.mem_Icc.1 he
    have hMatrixBound := hN (jetSymPowMatrix E.mappedLift E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (house_jetSymPowMatrix_le E.mappedLift E.bound E.R e)
    have hN1 : (1 : ℝ) ≤ supportedSet * (2 * (E.H : ℝ)) ^ (e - 1) :=
      one_le_mul_of_one_le_of_one_le hOneLeScale12 (one_le_pow₀ (by linarith))
    have hm := h.weighted_prime_defect_sum_le (SupportReduction.lam E.z E.R) hW (jetSymPowMatrix E.mappedLift E.R e) hN1 hMatrixBound
      (s.image fun p => p.1.P)
    rw [card_jetIndex_eq, Fintype.card_fin] at hm
    have hExponentBound := tower_error_le (d := (Fintype.card h.D : ℝ)) hOneLeScale12 hOneLeCardD hH (n := E.degree2) he1 heLeTotalRadius
    set T := s.image fun p : Place2 L => p.1.P with hT
    have hSumByPrime : ∑ p ∈ s, g p * h.logPrimeWeight p =
        ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) * ∑ p ∈ s with p.1.P = P, g p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Place2 L => p.1.P) (t := T)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.1 hp).2
      simp only [Ext.logPrimeWeight, hpP]
      ring
    have hle := Finset.sum_le_sum fun P (hP : P ∈ T) =>
      mul_le_mul_of_nonneg_left
        (RowFactorDimension.local_dimension_gain_sum_le h P E hW (s.filter fun p => p.1.P = P)
          (fun p hp => (Finset.mem_filter.1 hp).2) e g (fun p hp => hg p (Finset.mem_filter.1 hp).1))
        (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) (by positivity) :
          0 ≤ Real.log (P : ℕ) / (Fintype.card h.D : ℝ))
    have heq : ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) *
          h.A.localDefect P (SupportReduction.binomialRowFactor (reg2 h.ω (jetSymPowMatrix E.mappedLift E.R e)))
            (SubmoduleModel.Sub.blockSum ⊤ (h.e (SupportReduction.JetIndex E.R) (SupportReduction.lam E.z E.R))) =
        (∑ P ∈ T, Real.log (P : ℕ) * h.A.localDefect P (SupportReduction.binomialRowFactor (reg2 h.ω (jetSymPowMatrix E.mappedLift E.R e)))
            (SubmoduleModel.Sub.blockSum ⊤ (h.e (SupportReduction.JetIndex E.R) (SupportReduction.lam E.z E.R)))) /
          (Fintype.card h.D : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hTotalRadiusEq : E.degree2 = ∑ v, E.R v := rfl
    rw [← hTotalRadiusEq] at hm
    rw [hSumByPrime]
    linarith
  set g : ℕ → Place2 L → ℝ := fun e p =>
    if hp : p ∈ s then FiniteRankModel.size2 ((hx p hp).choose.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) else 0 with hgDef2
  have hgs : ∀ e, ∀ p (hp : p ∈ s), g e p = FiniteRankModel.size2 ((hx p hp).choose.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) := by
    intro e p hp
    simp [hgDef2, hp]
  calc ∑ p ∈ s, x p * h.logPrimeWeight p = ∑ e ∈ Finset.Icc 1 (2 * E.degree2), ∑ p ∈ s, g e p * h.logPrimeWeight p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hx p hp).choose_spec.2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [hgs e p hp]
    _ ≤ ∑ e ∈ Finset.Icc 1 (2 * E.degree2),
          (∑ v, h.negativeDegreeIntegral (E.z v) + c * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) :=
        Finset.sum_le_sum fun e he => key e he (g e)
          (fun p hp => ⟨(hx p hp).choose, (hx p hp).choose_spec.1, hgs e p hp⟩)
    _ = 2 * E.degree2 * (∑ v, h.negativeDegreeIntegral (E.z v) + c * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

end LocalEvaluationBound

end ZeroEstimates.Field
