/- Reading edition
Proves integrability of bounded measurable profiles under the grid hypothesis, establishes
total weight scaling and evaluates the empty weighted sum below the lower endpoint.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SmallDigitFold.WeightSums

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold

theorem integrable_on_div_of_band_constant {g : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (ht : g.IsBandConstant a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (a m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ := g.betaPos
  set u : ℝ → ℝ := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ => μ⁻¹ with hu
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β (g.β * Real.exp (g.K * g.η))) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_meas : Measurable fun μ : ℝ => (a m μ : ℝ) / μ := by
    have := hm m
    fun_prop
  refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hμ0.le)]
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [hu, Set.indicator_of_mem hI]
    have hALeOne : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    rw [div_eq_mul_inv]
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
    nlinarith
  · rw [hu, Set.indicator_of_notMem hI, g.eq_zero_off_window ht m hI]
    simp

theorem weight_mass_const_mul (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ → ℝ≥0) :
    totalWeight5 n (fun m μ => A.toNNReal * a m μ) = A * totalWeight5 n a := by
  unfold totalWeight5
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C]
  {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

theorem product_le_sections_empty (t : ℝ) (hScalarCondition : 0 ≤ t) (ht : t ≤ D.lo) : D.transfer16.truncatedProfileSum t ∅ = t * D.transfer16.betaScale2 * D.baseWeightMass := by
  have hScaleNonneg : 0 ≤ D.transfer16.betaScale2 := le_trans g.betaPos.le D.transfer16.betaLower
  have hint : ∀ i m, IntegrableOn (fun μ : ℝ => (D.transfer16.a i m μ : ℝ) / μ) (Set.Ioi 0) := fun i m =>
    integrable_on_div_of_band_constant (D.transfer16.nonneg6 i) (D.transfer16.le_one i) (D.transfer16.toBoundedStep i).1 m
  have hDiffIntegralEq : ∀ m, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.transfer16.b (none, D.transfer16.τ) m μ : ℝ) - D.transfer16.b (some (.inr D.transfer16.j), D.transfer16.τ) m μ) * min t μ / μ) =
      t * D.transfer16.betaScale2 * ((∫ μ in Set.Ioi (0 : ℝ), (D.transfer16.a (none, D.transfer16.τ) m μ : ℝ) / μ) -
        ∫ μ in Set.Ioi (0 : ℝ), (D.transfer16.a (some (.inr D.transfer16.j), D.transfer16.τ) m μ : ℝ) / μ) := by
    intro m
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    simp only [ProfilePerturbationData.b, NNReal.coe_mul, Real.coe_toNNReal _ hScaleNonneg]
    by_cases hd : (D.transfer16.a (none, D.transfer16.τ) m μ : ℝ) - D.transfer16.a (some (.inr D.transfer16.j), D.transfer16.τ) m μ = 0
    · rw [sub_eq_zero.mp hd]
      ring
    · rw [min_eq_left (le_trans ht (D.joinShiftedUnit m μ hd).1)]
      ring
  have hsum : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
      ((D.transfer16.b (none, D.transfer16.τ) m μ : ℝ) - D.transfer16.b (some (.inr D.transfer16.j), D.transfer16.τ) m μ) * min t μ / μ) =
      t * D.transfer16.betaScale2 * (totalWeight5 sc.n (D.transfer16.a (none, D.transfer16.τ)) -
        totalWeight5 sc.n (D.transfer16.a (some (.inr D.transfer16.j), D.transfer16.τ))) := by
    rw [Finset.sum_congr rfl fun m _ => hDiffIntegralEq m, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hdiff : ∑ τ', (totalWeight5 sc.n (D.transfer16.a (some (.inr D.transfer16.j), τ')) - totalWeight5 sc.n (D.transfer16.a (none, τ'))) =
      totalWeight5 sc.n (D.transfer16.a (some (.inr D.transfer16.j), D.transfer16.τ)) - totalWeight5 sc.n (D.transfer16.a (none, D.transfer16.τ)) :=
    Finset.sum_eq_single D.transfer16.τ (fun τ' _ h => by simp [D.transfer16.eq τ' h])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at hdiff
  have hBScaledEq : ∀ i, totalWeight5 sc.n (D.transfer16.b i) = D.transfer16.betaScale2 * totalWeight5 sc.n (D.transfer16.a i) := fun i =>
    weight_mass_const_mul sc.n hScaleNonneg (D.transfer16.a i)
  unfold ProfilePerturbationData.truncatedProfileSum SphereCapData.baseWeightMass
  rw [hsum, Finset.sum_empty, mul_zero, add_zero]
  simp only [hBScaledEq]
  rw [← Finset.mul_sum]
  linear_combination t * D.transfer16.betaScale2 * hdiff

end ZetaTheory.SmallDigitFold.WeightSums
