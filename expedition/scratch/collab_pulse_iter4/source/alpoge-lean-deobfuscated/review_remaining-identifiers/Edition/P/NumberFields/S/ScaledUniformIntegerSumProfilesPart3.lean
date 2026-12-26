/- Reading edition
Bounds total variation between a scaled sum of independent uniform integers and a target
uniform law by 8e⁻ˣ, then extends the construction to product measures.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart3
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart3

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (extendedGroupLaw)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace ScaledSumProfileEstimates

private theorem exp_div_exp_le_exp_neg {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem uniform_interval_tail_zero (z₁ : ℝ) :
    (uniformExpIntervalMeasure z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [uniformExpIntervalMeasure, uniformOn_real_eq_ncard_div (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem mul_abs_int_div_le (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have hModNonneg := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have hModCastNonneg : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast hModNonneg
  have hModCastLtU : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg hModCastNonneg]; linarith

theorem tv_scaled_sum_uniform_le (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    totalVariationDistance (((uniformExpIntervalMeasure z₁).prod (uniformExpIntervalMeasure (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (uniformExpIntervalMeasure z) ≤
      8 * Real.exp (-x) := by
  set p := uniformExpIntervalMeasure (z - Real.log u)
  set q := uniformExpIntervalMeasure z₁ with hq
  have hu1 : 1 ≤ u := hu
  have hUCastPos : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := isProbabilityMeasure_uniformMod (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with hShiftLift2
  set reduceSecond : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set combineCoords : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = combineCoords ∘ reduceSecond ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, hShiftLift2]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (reduceSecond ∘ sh)).map combineCoords := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log hUCastPos]
    exact Real.exp_le_exp.2 (by linarith)
  have hExpRatioLe : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_div_exp_le_exp_neg h₂
  have hUDivExpFirstLe : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log hUCastPos]
    exact exp_div_exp_le_exp_neg h₁
  have hUDivExpLe : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans hExpRatioLe
  have hExpSubLog : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log hUCastPos]
  have hA : totalVariationDistance ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := tvDist_skew_prod_le p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v hV => ?_
    · rw [hq, uniform_interval_tail_zero, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at hV
      refine (tvDist_box_translate_le _ _).trans ?_
      rw [hExpSubLog, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := mul_abs_int_div_le v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have hMapProdMod : (p.prod q).map reduceSecond = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      totalVariationDistance ((p.prod q).map (reduceSecond ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← hMapProdMod]
    exact (total_variation_map_le _ _ reduceSecond).trans hA
  have := isProbabilityMeasure_quotRemModel z hu1
  have hC : totalVariationDistance (p.prod (q.map fun y => y % (u : ℤ))) (quotRemModel z u) ≤ 2 * Real.exp (-x) := by
    refine (total_variation_prod_le _ _ _ _).trans ?_
    rw [total_variation_self, zero_add]
    refine (tvDist_box_mod_le z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : totalVariationDistance ((quotRemModel z u).map combineCoords) (uniformExpIntervalMeasure z) ≤ 2 * Real.exp (-x) := by
    refine (tvDist_quotRemModel_reconstruct_le z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (total_variation_map_le _ _ combineCoords).trans ((total_variation_triangle _ _ _).trans (add_le_add hB hC))
  have := total_variation_triangle (((p.prod q).map (reduceSecond ∘ sh)).map combineCoords) ((quotRemModel z u).map combineCoords) (uniformExpIntervalMeasure z)
  linarith

theorem map_scaled_sum_pi_eq_pi_map {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => uniformExpIntervalMeasure (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((uniformExpIntervalMeasure (z₁ α)).prod (uniformExpIntervalMeasure (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => uniformExpIntervalMeasure (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => uniformExpIntervalMeasure (z₁ α)).prod
        (Measure.pi fun α => uniformExpIntervalMeasure (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [PiMeasureBox.map_sum_elim_pi]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => uniformExpIntervalMeasure (z₁ α))
    (fun α => uniformExpIntervalMeasure (z α - Real.log u))).map_eq
  have hPiMap := Measure.pi_map_pi (μ := fun α => (uniformExpIntervalMeasure (z₁ α)).prod (uniformExpIntervalMeasure (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← hPiMap]
  rfl

end ScaledSumProfileEstimates

open ScaledSumProfileEstimates in
theorem scaled_sum_profile_estimates : ScaledSumProfileReduction := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (extendedGroupLaw Z) := by
    unfold extendedGroupLaw
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).pair2 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have hCombinedMapEq : extendedGroupLaw (map_mem2 (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (extendedGroupLaw Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold extendedGroupLaw
    rw [Measure.map_map Measurable.of_discrete (measurable_local_family hc.1)]
    rfl
  have h0 := (total_variation_map_le _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (total_variation_pi_le_sum _ (fun α => uniformExpIntervalMeasure (z α))).trans
    (Finset.sum_le_sum fun α _ => tv_scaled_sum_uniform_le (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← map_scaled_sum_pi_eq_pi_map] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [hCombinedMapEq]
  have h2 := total_variation_triangle ((extendedGroupLaw Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => uniformExpIntervalMeasure (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => uniformExpIntervalMeasure (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates
