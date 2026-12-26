/- Reading edition
Identifies the cone Gram integral with a log-weighted overlap, bounds it by n·log Y, and
estimates norms, pairings and distances of vanishing-weight lifts under small disagreement
probability.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.F.FieldConeGramAndScales
public import P.AuxiliaryBounds.G.GaloisTwistedEncodingToleranceShift
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L}


private theorem cone_pairing_eq_of_support_lt_prime {p : ℕ} [Fact p.Prime] (hW : StandardWindowConventions) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.blockMinGram p n a b = crossEnergy n a b := by
  unfold Cone.blockMinGram crossEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cutOutInWeight_eq_self hW hlo (ha m), cutOutInWeight_eq_self hW hlo (hb m)]
  unfold AuxiliaryTheory.CoordinateModels.weightInner
  refine integral_logMeasure_eq fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

private theorem self_pairing_le_mul_log {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : crossEnergy n a a ≤ n * Real.log Y := by
  unfold crossEnergy
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ Real.log Y := by
    intro m
    have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo (1 : ℝ) Y).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a m μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have hALeOne : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
              rw [div_eq_mul_inv]
              calc (a m μ : ℝ) * a m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log Y := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo]
          rw [show max (0 : ℝ) 1 = 1 by norm_num, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hY, integral_inv_of_pos one_pos (by linarith), div_one]
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ _m ∈ Finset.range n, Real.log Y := Finset.sum_le_sum fun m _ => key m
    _ = n * Real.log Y := by simp

theorem Setup2.VanishingWeights.normSq_sub_crossEnergy_le {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) : |norm2 (J.Y X) ^ 2 - crossEnergy sc.n a a| ≤ 100 * sc.e * sc.T := by
  obtain ⟨P, hPMem5, hP⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω (J.names X hX) sc.e_lt_one
  obtain ⟨E, hE⟩ := J.exists_nondegenerate_approx2 w hX P hPMem5
  have hd := hP E (hE.mono (by linarith [sc.eps_pos]))
  have h7 := sc.ω.primeGe P hPMem5
  have hlo : sc.lo ≤ (P : ℝ) := (sc.bounded2 P hPMem5).1
  have hc : norm2 (w.toBase5.cone2 P sc.n a E) ^ 2 = crossEnergy sc.n a a := by
    rw [← inner_self, w.gram_cone_eq_blockMinGram P h7 J.toBoundedStep J.toBoundedStep hE.1, cone_pairing_eq_of_support_lt_prime w.uniform_zilber_pink_of_reduction hlo J.supp J.supp]
  have hOneLeY4 : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith [(sc.bounded2 P hPMem5).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2, (sc.bounded2 P hPMem5).1, (sc.bounded2 P hPMem5).2]⟩
  have hEnergyLe : crossEnergy sc.n a a ≤ sc.T := (self_pairing_le_mul_log J.toBoundedStep.1 J.le_one hOneLeY4 hs).trans sc.depthBound2
  have hxc : |norm2 (J.Y X) - norm2 (w.toBase5.cone2 P sc.n a E)| ≤ sc.e := by
    rw [← (w.reduceAt_firstMoment_and_norm (J.supported4 hPMem5) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans hd
  have hConeNormLe : norm2 (w.toBase5.cone2 P sc.n a E) ≤ √sc.T := by
    rw [← Real.sqrt_sq (normOf_nonneg _)]
    exact Real.sqrt_le_sqrt (hc ▸ hEnergyLe)
  have he1 : sc.e ≤ 1 := sc.e_lt_one.le
  rw [← hc]
  exact abs_sq_sub_sq_le (normOf_nonneg _) (normOf_nonneg _) hxc hConeNormLe sc.tPowInvPos he1 sc.hundred_le_T

theorem Setup2.VanishingWeights.norm_le_of_boundedBy {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a) {X : SampleDomain → ResidueVector w.D q}
    (hX : Uniform2 X) : norm2 (J.Y X) ≤ 2 * √sc.T := by
  have h := J.normSq_sub_crossEnergy_le w hX
  obtain ⟨P, hPMem5, -⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω (J.names X hX) sc.e_lt_one
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.primeGe P hPMem5
  have hOneLeY4 : 1 ≤ sc.Y := by linarith [(sc.bounded2 P hPMem5).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.bounded2 P hPMem5).1, (sc.bounded2 P hPMem5).2]⟩
  have hEnergyLe : crossEnergy sc.n a a ≤ sc.T := (self_pairing_le_mul_log J.toBoundedStep.1 J.le_one hOneLeY4 hs).trans sc.depthBound2
  have hTPos : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hsq : norm2 (J.Y X) ^ 2 ≤ (2 * √sc.T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hTPos.le]
    have hETLeOne2 : sc.e * sc.T ≤ 1 := by
      have := mul_le_mul_of_nonneg_right sc.power_bound hTPos.le
      rwa [div_mul_cancel₀ 1 hTPos.ne'] at this
    linarith [le_abs_self (norm2 (J.Y X) ^ 2 - crossEnergy sc.n a a), sc.hundred_le_T]
  exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) (by norm_num)).1 hsq

theorem Setup2.VanishingWeights.abs_inner_sub_le_norm_mul_dist {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a)
    (hc : w.supportedSet ≤ sc.T) (J' : w.VanishingWeights sc β q a') {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    |pairing2 (J.Y X) (J'.Y X) - crossEnergy sc.n a a'| ≤ 100 * sc.e * sc.T := by
  have he := sc.tPowInvPos
  have he1 := sc.e_le_one_hundredth
  have hT := sc.hundred_le_T
  have hτ := sc.eps_pos
  have good : ∀ P ∈ sc.ω.S, ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n (sc.τ / 10) E (w.galoisIntegerLift β X) →
      norm2 (w.toBase5.cone2 P sc.n a E) ^ 2 = crossEnergy sc.n a a ∧
        norm2 (w.toBase5.cone2 P sc.n a' E) ^ 2 = crossEnergy sc.n a' a' ∧
        dist (w.toBase5.cone2 P sc.n a E) (w.toBase5.cone2 P sc.n a' E) ^ 2 =
          crossEnergy sc.n a a + crossEnergy sc.n a' a' - 2 * crossEnergy sc.n a a' := by
    intro P hP E hE
    have h7 := sc.ω.primeGe P hP
    have hlo : sc.lo ≤ (P : ℝ) := (sc.bounded2 P hP).1
    have hu := hE.1
    have e1 : norm2 (w.toBase5.cone2 P sc.n a E) ^ 2 = crossEnergy sc.n a a := by
      rw [← inner_self, w.gram_cone_eq_blockMinGram P h7 J.toBoundedStep J.toBoundedStep hu, cone_pairing_eq_of_support_lt_prime w.uniform_zilber_pink_of_reduction hlo J.supp J.supp]
    have e2 : norm2 (w.toBase5.cone2 P sc.n a' E) ^ 2 = crossEnergy sc.n a' a' := by
      rw [← inner_self, w.gram_cone_eq_blockMinGram P h7 J'.toBoundedStep J'.toBoundedStep hu, cone_pairing_eq_of_support_lt_prime w.uniform_zilber_pink_of_reduction hlo J'.supp J'.supp]
    have hConeGramEq : pairing2 (w.toBase5.cone2 P sc.n a E) (w.toBase5.cone2 P sc.n a' E) = crossEnergy sc.n a a' := by
      rw [w.gram_cone_eq_blockMinGram P h7 J.toBoundedStep J'.toBoundedStep hu, cone_pairing_eq_of_support_lt_prime w.uniform_zilber_pink_of_reduction hlo J.supp J'.supp]
    refine ⟨e1, e2, ?_⟩
    rw [dist_sq_eq_norm_sq_sub_inner, e1, e2, hConeGramEq]
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (J.names X hX) (J'.names X hX)
  obtain ⟨P0, hP0, hPredP⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω hM (by linarith)
  obtain ⟨baseE, hBaseE⟩ := J.exists_nondegenerate_approx2 w hX P0 hP0
  obtain ⟨g1, g2, hGoodG⟩ := good P0 hP0 baseE hBaseE
  have hQ : sc.ω.ForMostGoodPrimes (sc.e + sc.e) fun P => dist (w.reduce2 P (J.Y X)) (w.reduce2 P (J'.Y X)) ≤
      dist (w.toBase5.cone2 P0 sc.n a baseE) (w.toBase5.cone2 P0 sc.n a' baseE) + 2 * sc.e := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.exists_nondegenerate_approx2 w hX P hP
    obtain ⟨-, -, hGoodDist⟩ := good P hP E hE
    have hConeDistEq : dist (w.toBase5.cone2 P sc.n a E) (w.toBase5.cone2 P sc.n a' E) =
        dist (w.toBase5.cone2 P0 sc.n a baseE) (w.toBase5.cone2 P0 sc.n a' baseE) := by
      rw [← Real.sqrt_sq dist_nonneg, hGoodDist, ← hGoodG, Real.sqrt_sq dist_nonneg]
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E (hE.mono (by linarith))
    have t1 := dist_triangle_right (w.reduce2 P (J.Y X)) (w.reduce2 P (J'.Y X)) (w.toBase5.cone2 P sc.n a' E)
    have t2 := dist_triangle (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) (w.toBase5.cone2 P sc.n a' E)
    calc dist (w.reduce2 P (J.Y X)) (w.reduce2 P (J'.Y X))
        ≤ dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a' E) + dist (w.reduce2 P (J'.Y X)) (w.toBase5.cone2 P sc.n a' E) := t1
      _ ≤ (dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) +
            dist (w.toBase5.cone2 P sc.n a E) (w.toBase5.cone2 P sc.n a' E)) +
            dist (w.reduce2 P (J'.Y X)) (w.toBase5.cone2 P sc.n a' E) := add_le_add_left t2 _
      _ ≤ (sc.e + dist (w.toBase5.cone2 P0 sc.n a baseE) (w.toBase5.cone2 P0 sc.n a' baseE)) + sc.e :=
          add_le_add (add_le_add d1 hConeDistEq.le) d2
      _ = dist (w.toBase5.cone2 P0 sc.n a baseE) (w.toBase5.cone2 P0 sc.n a' baseE) + 2 * sc.e := by ring
  have hApproxComparison := w.dist_le_of_mostPrimes_close sc (J.approx X hX) (J'.approx X hX) J.supported4 hc (by linarith) hQ
  have d1 := hPredP.1 baseE (hBaseE.mono (by linarith))
  have d2 := hPredP.2 baseE (hBaseE.mono (by linarith))
  have hDistComparison := w.local_map_dist_le P0 (J.Y X) (J'.Y X)
  have affine_height_le_projection_add_const : dist (w.toBase5.cone2 P0 sc.n a baseE) (w.toBase5.cone2 P0 sc.n a' baseE) - 2 * sc.e ≤ dist (J.Y X) (J'.Y X) := by
    have hConeDistUpper : dist (w.toBase5.cone2 P0 sc.n a baseE) (w.toBase5.cone2 P0 sc.n a' baseE) ≤
        dist (w.reduce2 P0 (J.Y X)) (w.toBase5.cone2 P0 sc.n a baseE) + dist (w.reduce2 P0 (J.Y X)) (w.reduce2 P0 (J'.Y X)) +
          dist (w.reduce2 P0 (J'.Y X)) (w.toBase5.cone2 P0 sc.n a' baseE) := by
      have := dist_triangle4 (w.toBase5.cone2 P0 sc.n a baseE) (w.reduce2 P0 (J.Y X)) (w.reduce2 P0 (J'.Y X))
        (w.toBase5.cone2 P0 sc.n a' baseE)
      rwa [dist_comm (w.toBase5.cone2 P0 sc.n a baseE) (w.reduce2 P0 (J.Y X))] at this
    linarith
  have hx : |norm2 (J.Y X) - norm2 (w.toBase5.cone2 P0 sc.n a baseE)| ≤ sc.e := by
    rw [← (w.reduceAt_firstMoment_and_norm (J.supported4 hP0) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d1
  have hy : |norm2 (J'.Y X) - norm2 (w.toBase5.cone2 P0 sc.n a' baseE)| ≤ sc.e := by
    rw [← (w.reduceAt_firstMoment_and_norm (J.supported4 hP0) (J'.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d2
  have h7 : (7 : ℝ) ≤ P0 := by exact_mod_cast sc.ω.primeGe P0 hP0
  have hOneLeY4 : 1 ≤ sc.Y := by linarith [(sc.bounded2 P0 hP0).2]
  have hEnergyLe : ∀ {b : ℕ → ℝ → ℝ≥0}, w.VanishingWeights sc β q b → crossEnergy sc.n b b ≤ sc.T := fun {b} K =>
    (self_pairing_le_mul_log K.toBoundedStep.1 K.le_one hOneLeY4 fun m μ h' =>
      ⟨(K.supp m μ h').1, by linarith [(K.supp m μ h').2, (sc.bounded2 P0 hP0).1, (sc.bounded2 P0 hP0).2]⟩).trans
      sc.depthBound2
  have hTenLeSqrtT : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hSqrtTLeTDivTen : √sc.T ≤ sc.T / 10 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ sc.T by linarith)]
  have hcs : ∀ {c : ℝ}, 0 ≤ c → c ^ 2 ≤ sc.T → c ≤ √sc.T := fun {c} hc h => by
    rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h
  have hcx := hcs (normOf_nonneg _) (g1 ▸ hEnergyLe J)
  have hCauchySchwarz := hcs (normOf_nonneg _) (g2 ▸ hEnergyLe J')
  have hD : dist (w.toBase5.cone2 P0 sc.n a baseE) (w.toBase5.cone2 P0 sc.n a' baseE) ≤ 2 * √sc.T := by
    have := dist_triangle (w.toBase5.cone2 P0 sc.n a baseE) 0 (w.toBase5.cone2 P0 sc.n a' baseE)
    rw [dist_comm 0] at this
    exact this.trans (by unfold norm2 at hcx hCauchySchwarz; linarith)
  have hd : |dist (J.Y X) (J'.Y X) - dist (w.toBase5.cone2 P0 sc.n a baseE) (w.toBase5.cone2 P0 sc.n a' baseE)| ≤ 15 * sc.e :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hDiffX := abs_sq_sub_sq_le_general (normOf_nonneg _) (normOf_nonneg _) hx hcx (by linarith)
  have hDiffY := abs_sq_sub_sq_le_general (normOf_nonneg _) (normOf_nonneg _) hy hCauchySchwarz (by linarith)
  have hDiffDist := abs_sq_sub_sq_le_general dist_nonneg dist_nonneg hd hD (by linarith)
  have hip : pairing2 (J.Y X) (J'.Y X) = (norm2 (J.Y X) ^ 2 + norm2 (J'.Y X) ^ 2 - dist (J.Y X) (J'.Y X) ^ 2) / 2 := rfl
  have hGramFormula : crossEnergy sc.n a a' = (norm2 (w.toBase5.cone2 P0 sc.n a baseE) ^ 2 + norm2 (w.toBase5.cone2 P0 sc.n a' baseE) ^ 2 -
      dist (w.toBase5.cone2 P0 sc.n a baseE) (w.toBase5.cone2 P0 sc.n a' baseE) ^ 2) / 2 := by rw [g1, g2, hGoodG]; ring
  rw [hip, hGramFormula]
  have hESqrtTBound : sc.e * √sc.T ≤ sc.e * (sc.T / 10) := mul_le_mul_of_nonneg_left hSqrtTLeTDivTen he.le
  have hETLeOne2 : 100 * sc.e ≤ sc.e * sc.T := by nlinarith
  rw [abs_le] at hDiffX hDiffY hDiffDist ⊢
  constructor <;> linarith [hDiffX.1, hDiffX.2, hDiffY.1, hDiffY.2, hDiffDist.1, hDiffDist.2]

theorem Setup2.VanishingWeights.dist_le_of_small_disagreement {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a)
    (hc : w.supportedSet ≤ sc.T) (J' : w.VanishingWeights sc β q' a) {X : SampleDomain → ResidueVector w.D q} {X' : SampleDomain → ResidueVector w.D q'} (hX : Uniform2 X)
    (hX' : Uniform2 X') (h : prob (fun o => w.galoisIntegerLift β X o ≠ w.galoisIntegerLift β X' o) ≤ sc.τ / 2) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e := by
  have hτ := sc.eps_pos
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.ForMostGoodPrimes (sc.e + sc.e) fun P => dist (w.reduce2 P (J.Y X)) (w.reduce2 P (J'.Y X')) ≤ 2 * sc.e := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.exists_nondegenerate_approx2 w hX P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E ((hE.mono_of_prob_ne h).mono (by linarith))
    calc dist (w.reduce2 P (J.Y X)) (w.reduce2 P (J'.Y X'))
        ≤ dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) + dist (w.reduce2 P (J'.Y X')) (w.toBase5.cone2 P sc.n a E) :=
          dist_triangle_right _ _ _
      _ ≤ sc.e + sc.e := add_le_add d1 d2
      _ = 2 * sc.e := by ring
  have := w.dist_le_of_mostPrimes_close sc (J.approx X hX) (J'.approx X' hX') J.supported4 hc
    (by linarith [sc.e_le_one_hundredth]) hQ
  linarith [sc.tPowInvPos]

theorem Setup2.VanishingWeights.dist_le_of_disagreement {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q a) (hc : w.supportedSet ≤ sc.T) (J' : w.VanishingWeights sc β q' a) {X : SampleDomain → ResidueVector w.D q}
    {X' : SampleDomain → ResidueVector w.D q'} (hX : Uniform2 X) (hX' : Uniform2 X') {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4)
    (h : prob (fun o => w.galoisIntegerLift β X o ≠ w.galoisIntegerLift β X' o) ≤ τ₀) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ := sc.eps_pos
  have he := sc.tPowInvPos
  have he1 := sc.e_le_one_hundredth
  have hT := sc.hundred_le_T
  have hTauZeroNonneg : 0 ≤ τ₀ := le_trans (by unfold prob; exact measureReal_nonneg) h
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tLe
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have hSqrtTermNonneg : 0 ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n (sc.τ / 10) E (w.galoisIntegerLift β X) →
      w.nearResidues P sc.n (sc.τ / 10) E' (w.galoisIntegerLift β X') →
        dist (w.toBase5.cone2 P sc.n a E) (w.toBase5.cone2 P sc.n a E') ≤ 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    intro P hP E E' hE hRenamed
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hLogBound : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.bounded2 P hP).2) (Nat.cast_nonneg _)).trans sc.depthBound2
    have hpr : prob (fun o => E o ≠ E' o) ≤ sc.τ / 10 + τ₀ + sc.τ / 10 := Setup2.nearResidues.disagreement_le_add2 (hE.mono_of_prob_ne h) hRenamed
    by_cases hx : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
    · have := w.toBase5.dist_cone_le_of_prob_ne P J.toBoundedStep J.le_one hE.1 hRenamed.1 (hpr.trans (by linarith)) hx hLogBound
      linarith
    · have hd := w.toBase5.dist_cone_le_of_prob_ne P J.toBoundedStep J.le_one hE.1 hRenamed.1 (τ₀ := 1 / 2)
        (hpr.trans (by linarith)) le_rfl hLogBound
      have hBoundLeSqrtT : entropyScale (1 / 2) sc.T ≤ √sc.T := by
        unfold entropyScale
        refine Real.sqrt_le_sqrt ?_
        have := Real.binEntropy_le_log_two (p := 1 / 2)
        linarith [Real.log_two_lt_d9]
      have hSqrtTLeFiveSqrtHalf : √sc.T ≤ 5 * √(sc.T / 2) := by
        have h1 : √sc.T ≤ √(25 * (sc.T / 2)) := Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_mul (by norm_num), show √(25 : ℝ) = 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      have affine_height_le_projection_add_const : √(sc.T / 2) ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
        unfold entropyScale
        refine Real.sqrt_le_sqrt ?_
        have hb := Real.binEntropy_nonneg (p := 2 * τ₀ + 2 * sc.τ) (by linarith) (by linarith)
        nlinarith
      linarith
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.ForMostGoodPrimes (sc.e + sc.e) fun P => dist (w.reduce2 P (J.Y X)) (w.reduce2 P (J'.Y X')) ≤
      2 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.exists_nondegenerate_approx2 w hX P hP
    obtain ⟨E', hRenamed⟩ := J'.exists_nondegenerate_approx2 w hX' P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E' (hRenamed.mono (by linarith))
    have t1 := dist_triangle_right (w.reduce2 P (J.Y X)) (w.reduce2 P (J'.Y X')) (w.toBase5.cone2 P sc.n a E')
    have t2 := dist_triangle (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) (w.toBase5.cone2 P sc.n a E')
    calc dist (w.reduce2 P (J.Y X)) (w.reduce2 P (J'.Y X'))
        ≤ dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E') + dist (w.reduce2 P (J'.Y X')) (w.toBase5.cone2 P sc.n a E') := t1
      _ ≤ (dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) +
            dist (w.toBase5.cone2 P sc.n a E) (w.toBase5.cone2 P sc.n a E')) +
            dist (w.reduce2 P (J'.Y X')) (w.toBase5.cone2 P sc.n a E') := add_le_add_left t2 _
      _ ≤ (sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) + sc.e :=
          add_le_add (add_le_add d1 (hcone P hP E E' hE hRenamed)) d2
      _ = 2 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have := w.dist_le_of_mostPrimes_close sc (J.approx X hX) (J'.approx X' hX') J.supported4 hc (by linarith) hQ
  linarith

end ZeroEstimates.Field.Quantitative2
