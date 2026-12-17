/- Reading edition
Combines uniform good-prime length bounds for auxiliary rule systems with scale and size
estimates to derive an explicit coordinate vanishing criterion.
-/

import P.PrimeSelection.U.UniformPrimeSelectionConsequencesPart2
import P.PrimeSelection.A.AuxiliaryHeightEstimateAssemblyPart2
import P.Arithmetic.L.LiftFamilyFromPreliminaryEstimates

namespace ArithmeticCore.EffectiveMordell2
def auxiliarySize (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def ruleSystemSize (c n E k : ℕ) : ℕ := (k + 1) * PrimeBounds.auxiliaryHeight c n E ^ 2
def amplifiedRuleSystemSize (a s n k : ℕ) : ℕ :=
  ruleSystemSize ((2 * s + 3) * a) n (PrimeBounds.inputScale s k) (AbcCriteria.amplificationFactor a s n k)
def combinedScale (a s n k : ℕ) : ℕ := (auxiliarySize (amplifiedRuleSystemSize a s n k) + 1) * AbcCriteria.amplificationFactor a s n k
end ArithmeticCore.EffectiveMordell2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial PrimeBounds ArithmeticCore.E ArithmeticCore.E.PositivelyHomogeneous

variable [Size2] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem vanishing_of_good_prime_length (span : hTwoLeC) {J₀ Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : ScaleBounds3 ι κ φ n s k) (he : 0 ≤ e)
    (hErrThreshold : (2 * s + 8) * e ≤ errorThreshold2 k s) (hSizeBound : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / errorThreshold2 k s) ≤ Size2.sz k)
    (hF : ∀ x : RuleParameters ι φ s k, (ruleSystem ι κ φ n s k x).WellFormed → (∀ l, (ruleSystem ι κ φ n s k x).τ l ≤ 1) →
      rulesWeightAdmissible (ruleSystem ι κ φ n s k x) (vertexError e) e → goodPrimeLength (ruleSystem ι κ φ n s k x) (vertexError e) e J₀ Q) :
    coordinateVanishingCriterion ι κ φ n s k (max J₀ ((Q + 1) * Size2.sz k)) ((Q + 1) * Size2.sz k) := by
  intro J pl w g τ γ M hJ' hτ hGamma hM hLeJ
  have hJZeroLe : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 (le_max_left _ _)).trans hJ'
  have hIndexJ : (((Q + 1) * Size2.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (le_max_right _ _)).trans hJ'
  have hs := hL.le
  have hOneLeK : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := tuple_rule_systems_well_formed ι κ φ n s k hι hκ hφ hn hnk hL
  have hOneLeSize : 1 ≤ Size2.sz k := le_trans hOneLeK hk.le
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hOneLeSize) hIndexJ
  obtain ⟨x, hA, hG, -⟩ := weight_selection_statement_holds ι φ s k hι hφ hOneLeK hs g τ γ (fun j f => integerLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hGamma j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le, by
      rw [div_le_iff₀ hJPos]; linarith [((hGamma j hj).1 f).2.2.2]⟩, (hGamma j hj).2.2.1, (hGamma j hj).2.2.2⟩)
  have hM' : integerLogHeight M ≤ ((ruleSystem ι κ φ n s k x).k : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  obtain ⟨q, hq, hqBound12, hTwoLeQ2, hqRel⟩ := hF x (hwf x) (tuple_weights_at_most_one ι κ φ n s k x hOneLeK) (tuple_vertex_weights_admissible hOneLeK he hErrThreshold x) J hJZeroLe M hM hM'
  refine ⟨q, hq, hqBound12, hTwoLeQ2, ?_⟩
  intro y ex ρ hy2 hρ hRhoSpec
  obtain ⟨p, hp, N, hNotDvdProduct, hkp, hkLe, hNSpec, hPrimeSpec⟩ := hqRel _ _
    (combined_height_bound2 integer_polynomial_eval_height_bound ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x hIndexJ hτ
      (fun j hj => ⟨(hGamma j hj).1, (hGamma j hj).2.1⟩) hqBound12 hy2 (fun i => (hρ i).1) hRhoSpec hA)
  refine ⟨p, hp, hNotDvdProduct, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hNotDvdProduct (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hzRel⟩ := relations_pow_dvd_eval ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) hRhoSpec hz
  obtain ⟨len, additionLawsExistIff, rules⟩ := hPrimeSpec _ hrep
  exact stage_length_bound_of_grid_span2 span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, hzRel c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact hOneLeK) hkp hkLe hNSpec (fun _ _ => Int.ModEq.refl _) he hErrThreshold hSizeBound additionLawsExistIff
    (dq := fun i f => integerLogHeight (w i f) / J) (fun _ _ => rfl) hG rules hA

end ArithmeticCore.ConstantTuple2.CoordinateVanishing

namespace ArithmeticCore.EffectiveMordell2
open PrimeBounds

section
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels E E.InfiniteDepthScaling E.PrimeLifting

theorem good_prime_lift_of_explicit_growth (T : RuleSystem) (grading_rep : T.V → ℝ) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ) (J : ℝ) (hyp : LiftedConstraints.satisfiesStageHypotheses T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ grading_rep r.z ∧ grading_rep r.z ≤ T.k) (hIndexJ : explicitGrowth T.n m ≤ J) :
    goodPrimeLift T grading_rep s m (auxiliarySize m) J := by
  obtain ⟨witness⟩ := G.bounded_plane_model_exists2
  obtain ⟨A⟩ := nonempty_arithmeticModel_of_imported witness
  obtain ⟨d⟩ := degreeTheory_nonempty A
  obtain ⟨-, n0, hQ, hSpec⟩ := stageHypotheses_bounds hyp
  have hConstLe : 10 ^ 6 * (hWMeasurable 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ hSpec
    have h₁ : hWMeasurable 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold hWMeasurable; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (hWMeasurable 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, ht, hK, depth⟩ := choose_scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [explicitGrowth, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) hIndexJ)
  have hT : 10 ^ 6 * ((hWMeasurable 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ ht
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 hConstLe)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := scaling_reduction_steps.chartSize infinite_depth_scaling_laws T.n _ _ _ _ J t (containsSpecialLinear_of_bounds hT hK (log_le_of_sqrt_bound n0 hT hK depth)) hQ hSpec ht
  obtain ⟨S, num, hS, sizes⟩ :=
    realize_sizes_of_lifts @provide_lifts d (DegreeConstants.degree_estimates_two_thousand d) T.n J t _ n0 hT hK depth s₁ s₂
  exact goodPrimeLift_of_frameReduction ⟨num, hS, hQ, n0, hSpec, ht, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans hIndexJ) le_rfl
end

section
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels E

theorem explicit_good_prime_length (T : RuleSystem) (grading_rep : T.V → ℝ) (c E : ℕ) (wf : T.WellFormed) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : rulesWeightAdmissible T grading_rep (1 / E)) :
    goodPrimeLength T grading_rep (1 / E) (explicitGrowth T.n (ruleSystemSize c T.n E T.k)) (auxiliarySize (ruleSystemSize c T.n E T.k)) := by
  intro J hIndexJ M hM hLeJ
  obtain ⟨s, hLocalBound, hSupport, hBoxAverage, sF, additionLawsExistIff⟩ := local_estimate T.dep T.n c E wf.ne wf.dep hc hE
  have hFourLeAuxHeight : 4 ≤ auxiliaryHeight c T.n E := by
    have pos : 0 < auxiliaryHeight c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold ruleSystemSize at hIndexJ ⊢
  generalize auxiliaryHeight c T.n E = F at *
  have hFourLeE : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have hInvELeQuarter : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hFourLeE
  generalize (1 : ℝ) / E = e at *
  have hCastKPos : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have hFourLeF : (4 : ℝ) ≤ F := by exact_mod_cast hFourLeAuxHeight
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have hFourMulSuccLe : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have hFLeSuccMulSq : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have hJNonneg2 : 0 ≤ J := (Nat.cast_nonneg _).trans hIndexJ
  obtain ⟨q, hq, hqBound12, hTwoLeQ2, hy⟩ :=
    good_prime_lift_of_explicit_growth (shiftRuleSystem e T) (fun v => (1 - e) * grading_rep v - e) s ((T.k + 1) * F ^ 2) J
    ⟨shift_rule_system_valid wf he hInvELeQuarter sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), hLocalBound.trans hFLeSuccMulSq, hSupport, hBoxAverage,
      sF.trans (mul_le_mul_of_nonneg_right hFLeSuccMulSq s.N_pos.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact shifted_threshold_bounds he hInvELeQuarter (sp r hr).1 (sp r hr).2.1)
    hIndexJ M hM (hLeJ.trans (mul_le_mul_of_nonneg_right (by linarith) hJNonneg2))
  refine ⟨q, hq, hqBound12, hTwoLeQ2, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, hNotDvdProduct2, ex, un, hSigmaMem, hReduction, rules⟩ := hy y a (admissible_data_shift hV)
  have σ1 : 1 ≤ σ := by linarith
  have hNBound := s.N_pos
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ hSigmaMem) hNBound.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) hBoxAverage
  refine ⟨p, hp, (1 - e) * (s.N * σ), hNotDvdProduct2, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans hSigmaMem).trans ((le_self_pow₀ σ1 (by norm_num)).trans hReduction)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans hReduction
  · have law := additionLawsExistIff p W ζ σ X y' T.k wf.card.2.2 ex un hSigmaMem hReduction
    refine ⟨_, law, rule_inequality_of_shift he hInvELeQuarter (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hCastKPos, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

open ConstantTuple2 ConstantTuple2.CoordinateVanishing in
theorem explicit_coordinate_vanishing (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ) (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hs : s ≤ k) : E.coordinateVanishingCriterion ι κ φ n s k (max (explicitGrowth n (amplifiedRuleSystemSize a s n k)) (combinedScale a s n k))
      (combinedScale a s n k) := by
  letI := AbcCriteria.amplifiedSize2 a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have hConfig : ScaleBounds3 ι κ φ n s k :=
    AbcCriteria.scale_bounds_of_power_size hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (PolynomialElimination.gridBound (Fintype.card ι) n (depthScaleCeiling k s)) (dimensionDepthBound (Fintype.card ι) n (depthScaleCeiling k s)))
  have four : 4 ≤ inputScale s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine vanishing_of_good_prime_length (AbcCriteria.amplified_grid_extension a s n PolynomialElimination.extend_from_bounded_grid) (hι.trans hak)
    (hκ.trans hak) (hφ.trans hak) hn hnk hConfig
    (by positivity) (mul_inv_le_of_le hk hs) (combined_error_le_geometric hk a s n)
    fun x wf hτ sp => explicit_good_prime_length _ _ ((2 * s + 3) * a) (inputScale s k) wf hτ ?_ four sp
  show Fintype.card (AuxiliaryBounds ι κ φ s) ≤ _
  exact AbcCriteria.card_field_construction_le hι hκ hφ ha

end ArithmeticCore.EffectiveMordell2
