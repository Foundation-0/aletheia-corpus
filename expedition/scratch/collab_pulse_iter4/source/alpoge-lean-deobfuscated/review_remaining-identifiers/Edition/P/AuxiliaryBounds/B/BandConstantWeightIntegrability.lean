/- Reading edition
Shows that a measurable band-constant profile bounded by one is integrable against dμ/μ on
the positive reals. It also shows that the total weight scales linearly under
multiplication by a nonnegative constant.
-/

module
public import P.AuxiliaryBounds.S.SphereCapLocalPairingEstimates
public import P.AuxiliaryBounds.B.BandConstantProfileIntegrals

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.WeightIntegrability

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.LowerBound

theorem integrableOn_div_of_bandConstant {g : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (ht : g.IsBandConstant a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (a m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ := g.beta_pos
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

theorem totalWeight_const_mul (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ → ℝ≥0) :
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
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : Place2 L} (D : CapData w sc g c σ₀ Nodes Grid N AlgNumbers C p)

theorem weighted_sum_empty_eq_base_moment (t : ℝ) (hScalarCondition : 0 ≤ t) (ht : t ≤ D.lo) : D.frame4.profileTransferCost t ∅ = t * D.frame4.betaScale2 * D.baseMoment := by
  have hScaleNonneg : 0 ≤ D.frame4.betaScale2 := le_trans g.beta_pos.le D.frame4.base_le
  have hint : ∀ i m, IntegrableOn (fun μ : ℝ => (D.frame4.a i m μ : ℝ) / μ) (Set.Ioi 0) := fun i m =>
    integrableOn_div_of_bandConstant (D.frame4.nonneg9 i) (D.frame4.le_one i) (D.frame4.toBoundedStep i).1 m
  have hDiffIntegralEq : ∀ m, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.frame4.b (none, D.frame4.τ) m μ : ℝ) - D.frame4.b (some (.inr D.frame4.j), D.frame4.τ) m μ) * min t μ / μ) =
      t * D.frame4.betaScale2 * ((∫ μ in Set.Ioi (0 : ℝ), (D.frame4.a (none, D.frame4.τ) m μ : ℝ) / μ) -
        ∫ μ in Set.Ioi (0 : ℝ), (D.frame4.a (some (.inr D.frame4.j), D.frame4.τ) m μ : ℝ) / μ) := by
    intro m
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    simp only [ProfilePerturbationData.b, NNReal.coe_mul, Real.coe_toNNReal _ hScaleNonneg]
    by_cases hd : (D.frame4.a (none, D.frame4.τ) m μ : ℝ) - D.frame4.a (some (.inr D.frame4.j), D.frame4.τ) m μ = 0
    · rw [sub_eq_zero.mp hd]
      ring
    · rw [min_eq_left (le_trans ht (D.joinShiftedUnit m μ hd).1)]
      ring
  have hsum : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
      ((D.frame4.b (none, D.frame4.τ) m μ : ℝ) - D.frame4.b (some (.inr D.frame4.j), D.frame4.τ) m μ) * min t μ / μ) =
      t * D.frame4.betaScale2 * (totalWeight5 sc.n (D.frame4.a (none, D.frame4.τ)) -
        totalWeight5 sc.n (D.frame4.a (some (.inr D.frame4.j), D.frame4.τ))) := by
    rw [Finset.sum_congr rfl fun m _ => hDiffIntegralEq m, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hdiff : ∑ τ', (totalWeight5 sc.n (D.frame4.a (some (.inr D.frame4.j), τ')) - totalWeight5 sc.n (D.frame4.a (none, τ'))) =
      totalWeight5 sc.n (D.frame4.a (some (.inr D.frame4.j), D.frame4.τ)) - totalWeight5 sc.n (D.frame4.a (none, D.frame4.τ)) :=
    Finset.sum_eq_single D.frame4.τ (fun τ' _ h => by simp [D.frame4.eq τ' h])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at hdiff
  have hBScaledEq : ∀ i, totalWeight5 sc.n (D.frame4.b i) = D.frame4.betaScale2 * totalWeight5 sc.n (D.frame4.a i) := fun i =>
    totalWeight_const_mul sc.n hScaleNonneg (D.frame4.a i)
  unfold ProfilePerturbationData.profileTransferCost CapData.baseMoment
  rw [hsum, Finset.sum_empty, mul_zero, add_zero]
  simp only [hBScaledEq]
  rw [← Finset.mul_sum]
  linear_combination t * D.frame4.betaScale2 * hdiff

end ZeroEstimates.Field.Quantitative2.LowerBound.WeightIntegrability
