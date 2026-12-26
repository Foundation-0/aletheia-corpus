/- Reading edition
Uses the cusp growth budget and an upper bound on the potential to obtain global
boundedness and hence constancy of each coefficient.
-/

import P.GeometricBounds.C.CuspGrowthAndMarkedMassInterfaces

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.Size2

open Set Filter Topology Metric
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)

namespace coefficient_constancy_of_cusp_budget

open Polynomial
open Hyperbolic2 (normSq2)

theorem exists_pos_radius_of_eventually_ne_zero {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ ε > (0 : ℝ), ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → P s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun s hs hlt => h (by simpa [dist_zero_right] using hlt) hs⟩

theorem eventually_mem_punctured_disk {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedRootDisc e r := by
  have h1 : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 0) := by
    have := (show Continuous fun s : ℂ => ‖s‖ ^ e by fun_prop).tendsto (0 : ℂ)
    simpa [zero_pow he.ne'] using this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.eventually_lt_const hr)]
    with s hs hlt
  exact ⟨hs, hlt⟩

theorem nonpos_of_bounded_above_neg_log_order {X : Type} {σ : ℂ → X} {ψ : X → ℝ} {b K : ℝ}
    (hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ψ (σ s) ≤ K) (hb : HasLogGrowth σ ψ (-b)) : b ≤ 0 := by
  obtain ⟨c, hc⟩ := hb
  by_contra hpos
  push_neg at hpos
  have ht : Tendsto (fun s : ℂ => (2 * b) * Real.log ‖s‖) (𝓝[≠] (0 : ℂ)) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by linarith)
  obtain ⟨s, h1, h2, h3⟩ := (hc.and (hK.and (ht.eventually_lt_atBot (-c - K)))).exists
  have hl : Real.log (‖s‖ ^ 2) = 2 * Real.log ‖s‖ := by rw [Real.log_pow]; norm_num
  rw [hl] at h1
  have := (abs_le.mp h1).1
  nlinarith

theorem eq_of_bounded_holomorphic (additionLawsExistIff : BoxEstimates) {n : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n}
    (hU : U.IsConnectedFiniteCover) {f : X → ℂ} (hf : U.IsRegularAlong f) {M : ℝ} (hM : ∀ x ∈ U.Ω, ‖f x‖ ≤ M) :
    ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, f x = f x' := by
  classical
  set d := U.indexWeight
  let g : Fin (d + 1) → X → ℂ := fun m x => if x ∈ U.Ω then f x ^ (m : ℕ) else 0
  have hg : ∀ m, g m ∈ U.boundedStepPoints (((0 : ℕ) : ℝ) • U.α) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · intro O σ hσ
      refine ((hf O σ hσ).pow (m : ℕ)).congr fun ξ hξ => ?_
      simp [g, (hσ.2.2 ξ hξ).1]
    · intro x hx
      simp [g, hx]
    · refine ⟨max M 1 ^ (2 * d), fun x hx => ?_⟩
      simp only [g, if_pos hx, Nat.cast_zero, zero_smul, Pi.zero_apply, Real.exp_zero, mul_one]
      rw [norm_pow, ← pow_mul]
      calc ‖f x‖ ^ ((m : ℕ) * 2) ≤ max M 1 ^ ((m : ℕ) * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) ((hM x hx).trans (le_max_left _ _)) _
        _ ≤ max M 1 ^ (2 * d) :=
            pow_le_pow_right₀ (le_max_right _ _) (by have := m.is_lt; omega)
  have hfin := additionLawsExistIff.chartAux n X U hU.1
  have hZeroMem : U.IsAdmissibleFunction (((0 : ℕ) : ℝ) • U.α) := by
    rw [Nat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨-, hFinite56, -⟩ := hfin.2 _ hZeroMem
  have := hFinite56
  have hdim : Module.finrank ℂ (Submodule.span ℂ (U.boundedStepPoints (((0 : ℕ) : ℝ) • U.α))) ≤ d := by
    have := hfin.1 0
    simpa [dim] using this
  let v : Fin (d + 1) → Submodule.span ℂ (U.boundedStepPoints (((0 : ℕ) : ℝ) • U.α)) :=
    fun m => ⟨g m, Submodule.subset_span (hg m)⟩
  have hnot : ¬ LinearIndependent ℂ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hPolyVanish : ∀ x ∈ U.Ω, ∑ m, a m * f x ^ (m : ℕ) = 0 := by
    intro x hx
    have := congrArg (fun w : Submodule.span ℂ (U.boundedStepPoints (((0 : ℕ) : ℝ) • U.α)) =>
      (w : X → ℂ) x) ha
    simpa [v, g, hx, Finset.sum_apply] using this
  set P : ℂ[X] := ∑ m : Fin (d + 1), Polynomial.monomial (m : ℕ) (a m) with hPEq
  have hP : P ≠ 0 := by
    intro h
    apply hi
    have := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h
    simpa [hPEq, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  have hRootMem : ∀ x ∈ U.Ω, f x ∈ {z : ℂ | P.IsRoot z} := by
    intro x hx
    simpa [hPEq, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using hPolyVanish x hx
  intro x hx x' hx'
  exact hU.2.isPreconnected.constant_of_mapsTo (Polynomial.finite_setOfPred_isRoot hP).isDiscrete
    ((additionLawsExistIff.hAddition3 n X U hU.1).2.2.2.2.2.1 f hf) (fun y hy => hRootMem y hy) hx hx'

theorem bounded_of_bounded_at_ends {X : Type} [TopologicalSpace X] {U : BranchedDomain X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (hE : U.HasCuspCharts β e σ r) {f : X → ℂ} (hf : U.IsRegularFunction f)
    (hb : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖f (σ i s)‖ ≤ M) :
    ∃ M, ∀ x ∈ U.Ω, ‖f x‖ ≤ M := by
  obtain ⟨hr, hroots, hRootUnique, huniq⟩ := hE
  choose M hM using hb
  choose ε hε hLocalBound37 using fun i => exists_pos_radius_of_eventually_ne_zero (hM i)
  set S : Finset ℝ := insert r (Finset.univ.image fun i => ε i ^ e i) with hS
  have hNonempty : S.Nonempty := Finset.insert_nonempty _ _
  set t := S.min' hNonempty with ht
  have htS : t ∈ S := Finset.min'_mem _ _
  have hTPos : 0 < t := by
    rw [hS, Finset.mem_insert, Finset.mem_image] at htS
    rcases htS with h | ⟨i, -, h⟩
    · rw [h]; exact hr
    · rw [← h]; exact pow_pos (hε i) _
  have hTLeR : t ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hTLeEps : ∀ i, t ≤ ε i ^ e i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hDichotomy : ∀ x ∈ U.Ω, (t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t) → ‖f x‖ ≤ ∑ i, |M i| := by
    intro x hx hA
    have hA' : r⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
        ‖U.p x 0 - b‖ < r := by
      rcases hA with h | ⟨b, hbMem31, hb⟩
      · exact Or.inl (lt_of_le_of_lt (inv_anti₀ hTPos hTLeR) h)
      · exact Or.inr ⟨b, hbMem31, lt_of_lt_of_le hb hTLeR⟩
    obtain ⟨⟨i, s⟩, ⟨hsMem, hsx⟩, -⟩ := huniq x hx hA'
    obtain ⟨hOpen45, hβ, -, hσ⟩ := hRootUnique i
    have hpx : U.p x 0 = puiseuxCoord (β i) (e i) s := by rw [← hsx]; exact (hσ s hsMem).2
    have hs0 : s ≠ 0 := hsMem.1
    have hsr : ‖s‖ ^ e i < r := hsMem.2
    have hPowPos : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.mpr hs0) _
    have hst : ‖s‖ ^ e i < t := by
      rcases hBeta23 : β i with _ | root5
      · rw [hBeta23] at hpx
        simp only [puiseuxCoord, Option.elim] at hpx
        have hn : ‖U.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hpx, norm_inv, norm_pow]
        rcases hA with h | ⟨b, hbMem31, hb⟩
        · rw [hn] at h
          exact (inv_lt_inv₀ hTPos hPowPos).mp h
        · exfalso
          have h1 := (hroots b hbMem31).1
          have h2 := norm_sub_norm_le (U.p x 0) b
          have h3 : r⁻¹ < ‖U.p x 0‖ := by rw [hn]; exact (inv_lt_inv₀ hr hPowPos).mpr hsr
          linarith
      · rw [hBeta23] at hpx
        simp only [puiseuxCoord, Option.elim] at hpx
        have hBeta := hβ root5 hBeta23
        have hn : ‖U.p x 0 - root5‖ = ‖s‖ ^ e i := by rw [hpx, add_sub_cancel_left, norm_pow]
        rcases hA with h | ⟨b, hbMem31, hb⟩
        · exfalso
          have h1 := (hroots root5 hBeta).1
          have h2 := norm_sub_norm_le (U.p x 0) root5
          have h3 : r⁻¹ ≤ t⁻¹ := inv_anti₀ hTPos hTLeR
          linarith
        · by_cases hbEq10 : b = root5
          · rw [← hn, ← hbEq10]; exact hb
          · exfalso
            have h1 := (hroots root5 hBeta).2 b hbMem31 hbEq10
            have h2 := norm_sub_le_norm_sub_add_norm_sub b (U.p x 0) root5
            rw [norm_sub_rev b (U.p x 0)] at h2
            linarith
    have hNormLt : ‖s‖ < ε i :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (hε i).le hOpen45.ne').mp (lt_of_lt_of_le hst (hTLeEps i))
    have := hLocalBound37 i s hs0 hNormLt
    rw [hsx] at this
    exact this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))
  obtain ⟨-, a, hAMem, hAProp⟩ := hf
  let F : ℂ → ℝ := fun z => ‖MvPolynomial.eval (fun _ : Fin 1 => z) U.Δ‖
  have hFc : Continuous F :=
    ((MvPolynomial.continuous_eval U.Δ).comp (continuous_pi fun _ => continuous_id)).norm
  let K' : Set ℂ := closedBall 0 t⁻¹ ∩
    ⋂ b ∈ {b : ℂ | MvPolynomial.eval (fun _ : Fin 1 => b) U.Δ = 0}, {z : ℂ | t ≤ ‖z - b‖}
  have hKc : IsCompact K' := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun b _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨δ, hδ, hDeltaLe2⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ K', δ ≤ F z := by
    rcases K'.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      rw [h] at hz
      simp at hz
    · obtain ⟨z0, hz0Mem, hz0Min⟩ := hKc.exists_isMinOn h hFc.continuousOn
      refine ⟨F z0, norm_pos_iff.mpr fun h0 => ?_, fun z hz => isMinOn_iff.mp hz0Min z hz⟩
      have := (mem_iInter₂.mp hz0Mem.2) z0 h0
      simp only [Set.mem_setOf_eq, sub_self, norm_zero] at this
      linarith
  refine ⟨max (∑ i, |M i|) (|hAMem| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) / δ ^ a),
    fun x hx => ?_⟩
  by_cases hA : t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t
  · exact (hDichotomy x hx hA).trans (le_max_left _ _)
  · push_neg at hA
    obtain ⟨h1, h2⟩ := hA
    have hpx : U.p x = fun _ => U.p x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hmem : U.p x 0 ∈ K' :=
      ⟨mem_closedBall_zero_iff.mpr h1, mem_iInter₂.mpr fun b hb => h2 b hb⟩
    have hDeltaLeNorm : δ ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ := by rw [hpx]; exact hDeltaLe2 _ hmem
    have hNormSqNonneg : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    have hNormSqLe : normSq2 (U.p x) ≤ t⁻¹ ^ 2 := by
      simp only [normSq2, Fin.sum_univ_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (pow_pos hδ a)]
    calc ‖f x‖ * δ ^ a ≤ ‖f x‖ * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hDeltaLeNorm a) (norm_nonneg _)
      _ = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ := mul_comm _ _
      _ ≤ hAMem * (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := hAProp x hx
      _ ≤ |hAMem| * (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
      _ ≤ |hAMem| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
            (abs_nonneg _)

end coefficient_constancy_of_cusp_budget

theorem coefficient_constancy_of_cusp_budget : CuspConstancyFromBoxEstimates := by
  unfold CuspConstancyFromBoxEstimates ConstancyFromCuspGrowthBudget
  intro additionLawsExistIff E X ι _ U ψ c wt hV hFinite56 hC hCover p x hx x' hx'
  obtain ⟨k, β, e, σ, r, hE⟩ := additionLawsExistIff.top_and_neg_decomposition X U hV.1
  obtain ⟨b, v, hsum, hi⟩ := hC k β e σ r hE
  obtain ⟨K, hK⟩ := hCover
  have hb : ∀ i, b i ≤ 0 := by
    intro i
    refine coefficient_constancy_of_cusp_budget.nonpos_of_bounded_above_neg_log_order (K := K) ?_ (hi i).2.1
    obtain ⟨hOpen45, -, -, hσ⟩ := hE.2.2.1 i
    filter_upwards [coefficient_constancy_of_cusp_budget.eventually_mem_punctured_disk hOpen45 hE.1] with s hs
    simpa using hK _ (hσ s hs).1
  have hVZero : ∀ i, v i = 0 := by
    have h1 : ∑ i, v i ≤ 0 := hsum.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Finset.sum_nonpos fun i _ => hb i))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hi i).1)).mp
      (le_antisymm h1 (Finset.sum_nonneg fun i _ => (hi i).1))
    exact fun i => h2 i (Finset.mem_univ i)
  have hBounded : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ i s)‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (hi i).2.2 p
    refine ⟨M, ?_⟩
    filter_upwards [hM, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs0 hs1
    rw [hVZero i, add_zero] at hs
    have h1 : 1 ≤ ‖s‖ ^ ((wt p : ℝ) * b i) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hs0)
        (mem_ball_zero_iff.mp hs1).le
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hb i))
    exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans hs
  obtain ⟨M, hM⟩ := coefficient_constancy_of_cusp_budget.bounded_of_bounded_at_ends hE (hFinite56 p) hBounded
  exact coefficient_constancy_of_cusp_budget.eq_of_bounded_holomorphic additionLawsExistIff hV (hFinite56 p).1 hM x hx x' hx'

end ArithmeticCore.MilnorWood2.StepBounds.Size2
