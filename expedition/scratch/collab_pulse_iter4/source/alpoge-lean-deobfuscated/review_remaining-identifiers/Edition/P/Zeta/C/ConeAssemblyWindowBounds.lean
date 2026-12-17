/- Reading edition
Defines the subgrid cut out by a window, bounds cross energies of window indicators by
n/ε, and combines these to bound norms of window families and their weighted sums.
-/

module

public import P.Zeta.W.WindowLiftAndScaleCoarsening
public import P.Zeta.G.GridLiftAndFamilyNormLemmas
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.I.IndependentSumGram
public import P.ZeroEstimates.W.WeightPairingNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ConeAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem integral_sq_div_le2 {g : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0}
    (hz : ∀ m μ, μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) → a m μ = 0) (h1 : ∀ m μ, a m μ ≤ 1)
    (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.betaPos
  have hBetaLeB : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.etaPos; positivity))
  set f : ℝ → ℝ := fun μ => (a m μ : ℝ) * a m μ / μ
  set u : ℝ → ℝ := (Set.Ioc g.β B).indicator fun μ => μ⁻¹
  have hfu : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ ≤ u μ := by
    intro μ hμ
    by_cases hI : μ ∈ Set.Ioc g.β B
    · simp only [f, u, Set.indicator_of_mem hI]
      have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
      have hALeOne : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
      rw [div_eq_mul_inv]
      have : (a m μ : ℝ) * a m μ ≤ 1 := by nlinarith
      have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr (le_of_lt hμ)
      nlinarith
    · simp only [f, u, Set.indicator_of_notMem hI, hz m μ hI]
      simp
  have hf_meas : Measurable f := by
    have := hm m
    fun_prop
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hFNonneg : 0 ≤ f μ := by
      simp only [f]
      have : (0 : ℝ) ≤ μ := le_of_lt hμ
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hFNonneg]
    exact hfu μ hμ
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ ∫ μ in Set.Ioi (0 : ℝ), u μ :=
        setIntegral_mono_on hf_int hu_int measurableSet_Ioi hfu
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le hBetaLeB, integral_inv_of_pos hβ (lt_of_lt_of_le hβ hBetaLeB)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]


def windowSubgrid (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) : ExtendedGridPoint where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + logTwoSteps
  betaPos := mul_pos g.betaPos (Real.exp_pos _)
  etaPos := g.etaPos
  etaLe := g.etaLe

theorem windowSubgrid_interval_eq {g : ExtendedGridPoint} {i₀ kl logTwoSteps : ℕ} (hkLeLam : kl ≤ i₀) :
    Set.Ioc (windowSubgrid g i₀ kl logTwoSteps).β ((windowSubgrid g i₀ kl logTwoSteps).β *
      Real.exp ((windowSubgrid g i₀ kl logTwoSteps).K * (windowSubgrid g i₀ kl logTwoSteps).η)) = scaleWindow g i₀ kl logTwoSteps := by
  unfold scaleWindow windowSubgrid
  dsimp only
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast [Nat.cast_sub hkLeLam]
  ring

theorem crossEnergy_window_le {g : ExtendedGridPoint} {n i₀ kl logTwoSteps : ℕ} {ε : ℝ} (hkLeLam : kl ≤ i₀) (hε : 0 < ε) (hEpsLe7 : ε ≤ 1 / 10)
    (hKTwoEq2 : logTwoSteps = ⌈Real.log 2 / g.η⌉₊) (hKlEq2 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    crossEnergy n (Cone.prefixProfile n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))) (Cone.prefixProfile n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))) ≤ n * ε⁻¹ := by
  have hz : ∀ j μ, μ ∉ Set.Ioc (windowSubgrid g i₀ kl logTwoSteps).β ((windowSubgrid g i₀ kl logTwoSteps).β *
      Real.exp ((windowSubgrid g i₀ kl logTwoSteps).K * (windowSubgrid g i₀ kl logTwoSteps).η)) → Cone.prefixProfile n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0)) j μ = 0 := by
    intro j μ hμ
    rw [windowSubgrid_interval_eq hkLeLam] at hμ
    simp only [Cone.prefixProfile]
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  have h1 : ∀ j μ, Cone.prefixProfile n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
    intro j μ
    simp only [Cone.prefixProfile]
    split_ifs
    · by_cases h : μ ∈ scaleWindow g i₀ kl logTwoSteps <;> simp [Set.indicator, h]
    · exact zero_le_one
  have hm : ∀ j, Measurable (Cone.prefixProfile n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0)) j) := by
    intro j
    simp only [Cone.prefixProfile]
    split_ifs
    · exact measurable_const.indicator (by unfold scaleWindow; exact measurableSet_Ioc)
    · exact measurable_const
  have hK : ((windowSubgrid g i₀ kl logTwoSteps).K : ℝ) * (windowSubgrid g i₀ kl logTwoSteps).η ≤ ε⁻¹ := by
    have hη := g.etaPos
    have hEpsSpec := g.etaLe
    have hTenLeInvEps : (10 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      linarith
    have hLogInvEpsNonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
    have hLogInvEpsLe : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hLogTwoUpper : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [hKlEq2]
      exact Nat.ceil_lt_add_one (div_nonneg hLogInvEpsNonneg hη.le)
    have hCountLt : (logTwoSteps : ℝ) < Real.log 2 / g.η + 1 := by
      rw [hKTwoEq2]
      exact Nat.ceil_lt_add_one (div_nonneg hLogTwoNonneg hη.le)
    show ((kl + logTwoSteps : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  unfold crossEnergy
  calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (Cone.prefixProfile n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0)) j μ : ℝ) * Cone.prefixProfile n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0)) j μ / μ
      ≤ ∑ _j ∈ Finset.range n, ε⁻¹ :=
        Finset.sum_le_sum fun j _ => (integral_sq_div_le2 hz h1 hm j).trans hK
    _ = n * ε⁻¹ := by simp

theorem window_family_norm_le {w : ZeroEstimates.Setup2} {sc sc' : InfiniteDepthScaling} {g : ExtendedGridPoint} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl logTwoSteps : ℕ} (hS : FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps) (hT : PrimePowerApproximation.isAdmissible2 sc')
    (hn : sc'.n = m) {q : ℕ} [NeZero q] (J : w.VanishingWeights sc' q (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))))
    {Z : SampleDomain → ZMod q} (hDataZ : Uniform2 Z) : norm2 (J.Y Z) ≤ 2 * Θ := by
  obtain ⟨hTSpec, -, hEOverT⟩ := hT
  have hSmall := (PrimePowerApproximation.IndependentSums.small sc'.T sc'.e hTSpec hEOverT).1
  have h1 := (abs_le.1 (J.normSq_sub_crossEnergy_le w hDataZ)).2
  have h2 := crossEnergy_window_le (n := sc'.n) hS.kl_le_start hS.ε_pos hS.epsBound hS.hKTwoEq hS.kl_eq
  have hΘ := hS.theta_ge_hundred
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have h3 : (sc'.n : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
    rw [hn, sq]
    exact mul_le_mul hm hS.epsInvLe (inv_nonneg.2 hS.ε_pos.le) (by linarith)
  have h4 : norm2 (J.Y Z) ^ 2 ≤ (2 * Θ) ^ 2 := by nlinarith
  have h0 := normOf_nonneg (J.Y Z)
  nlinarith

theorem weighted_window_sum_norm_le {w : ZeroEstimates.Setup2} {sc sc' : InfiniteDepthScaling} {g : ExtendedGridPoint} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl logTwoSteps : ℕ} (hS : FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps) (hT : PrimePowerApproximation.isAdmissible2 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.VanishingWeights sc' (Q' i) (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))))
    (j : CoordIndex2 κ m → Fin (m + 1)) (Z : SampleDomain → ∀ α : CoordIndex2 κ m, ZMod (Q' (j α))) (hDataZ : ∀ α, Uniform2 fun o => Z o α) :
    norm2 (coneSum Finset.univ fun α : CoordIndex2 κ m => ((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ ^ 5 := by
  refine (ZetaTheory.GridFamilyBounds.norm_finset_box_sum_le_sum_norm _ _).trans ?_
  have hΘ := hS.theta_ge_hundred
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have hκ := hS.kappaLe
  have hNormBound : ∀ α : CoordIndex2 κ m, norm2 (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ * (2 * Θ) := by
    intro α
    rw [normOf_smul]
    have hc : (((m : ℝ≥0) - (α.2 : ℕ) : ℝ≥0) : ℝ) ≤ Θ :=
      le_trans (by exact_mod_cast (tsub_le_self : (m : ℝ≥0) - (α.2 : ℕ) ≤ m)) hm
    exact mul_le_mul hc (window_family_norm_le hS hT hn (K (j α)) (hDataZ α)) (normOf_nonneg _) (by linarith)
  have hKappaMLe : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hThetaFive : Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ ^ 5 := by
    have hThetaSuccLe : Θ + 1 ≤ 2 * Θ := by linarith
    have hThetaNonneg : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ * (2 * Θ) * (Θ * (2 * Θ)) := by gcongr
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr; linarith
      _ = Θ ^ 5 := by ring
  calc ∑ α : CoordIndex2 κ m, norm2 (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α)
      ≤ ∑ _α : CoordIndex2 κ m, Θ * (2 * Θ) := Finset.sum_le_sum fun α _ => hNormBound α
    _ = (κ * (m + 1) : ℝ) * (Θ * (2 * Θ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Θ * (Θ + 1) * (Θ * (2 * Θ)) := mul_le_mul_of_nonneg_right hKappaMLe (by positivity)
    _ ≤ Θ ^ 5 := hThetaFive

theorem window_stack_bound {w : ZeroEstimates.Setup2} {sc sc' : InfiniteDepthScaling} {g : ExtendedGridPoint} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl logTwoSteps : ℕ} (hS : FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps) (hT : PrimePowerApproximation.isAdmissible2 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.VanishingWeights sc' (Q' i) (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))))
    (v : IntegralProjectivePoint) (X : SampleDomain → ResidueBox (κ := κ) Q') (hX : Uniform2 X) :
    norm2 ((placeModFamily (κ := κ) K v).Y X) ≤ Θ ^ 5 := by
  cases v with
  | some b =>
    exact weighted_window_sum_norm_le hS hT hn K (fun α => α.2) (fun o => binomialShift b (X o))
      ((nondegenerate_family_iff (E := fun α o => binomialShift (κ := κ) b (X o) α)).1
        (TransferCertificate.nondegenerate_comp_balanced (is_balanced_map_of_bijective (binomial_shear_bijective b)) X hX)).1
  | none =>
    exact weighted_window_sum_norm_le hS hT hn K (fun α => Fin.rev α.2) (fun o => revModVector (X o))
      ((nondegenerate_family_iff (E := fun α o => revModVector (X o) α)).1
        (TransferCertificate.nondegenerate_comp_balanced (is_balanced_map_of_bijective revModVector_bijective) X hX)).1

end ZetaTheory.Filter.ConeAssembly
