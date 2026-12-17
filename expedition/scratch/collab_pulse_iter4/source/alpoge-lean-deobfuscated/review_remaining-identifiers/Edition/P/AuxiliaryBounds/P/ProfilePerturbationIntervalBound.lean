/- Reading edition
For profile perturbation data with positive activity, bounds the total profile mass scaled
by an upper window endpoint by section products at both interval endpoints, minus a
correction term.
-/

module
public import P.AuxiliaryBounds.I.IntegerShiftWitnessForHeightBounds
public import P.ZeroEstimates.L.LocalDefectAveragingBounds
public import P.AuxiliaryBounds.B.BandConstantProfileIntegrals

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.ProfilePerturbation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IntervalBounds

theorem integrable_on_weight_div_self {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
    {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (frame4.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.beta_pos
  set C : ℝ := (frame4.betaScale2.toNNReal : ℝ) with hC
  have hCNonneg : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (frame4.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((frame4.toBoundedStep i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hBEqCMulA : (frame4.b i m μ : ℝ) = C * frame4.a i m μ := by simp [ProfilePerturbationData.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hBEqCMulA]
    have hALeOne : (frame4.a i m μ : ℝ) ≤ 1 := by exact_mod_cast frame4.le_one i m μ
    have ha0 : (0 : ℝ) ≤ frame4.a i m μ := NNReal.coe_nonneg _
    have h1 : (frame4.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul hALeOne hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hCNonneg]
  · have h0 : frame4.a i m μ = 0 := g.eq_zero_off_window (frame4.nonneg9 i) m hμ
    rw [hBEqCMulA, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hCNonneg hβ.le) _

end IntervalBounds

theorem mass_sum_le_interval_products {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
    {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers)
    (hActivityPos2 : 0 < frame4.betaScale2) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hSubset36 : frame4.IntervalBounds2 lo hi) :
    hi * profileMassSum sc.n frame4.b ≤
      frame4.profileTransferCost hi ((Finset.univ.erase frame4.j).map Function.Embedding.inr) - frame4.D₁ +
        hi / lo * frame4.profileTransferCost lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have hBScale : ∀ i m μ, (frame4.b i m μ : ℝ) = (frame4.betaScale2.toNNReal : ℝ) * frame4.a i m μ := fun i m μ => by
    simp [ProfilePerturbationData.b]
  have hd : ∀ m μ, ((frame4.b (none, frame4.τ) m μ : ℝ) - frame4.b (some (.inr frame4.j), frame4.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine hSubset36 m μ fun h' => h ?_
    rw [hBScale, hBScale, ← mul_sub, h', mul_zero]
  have hint := fun i m => IntervalBounds.integrable_on_weight_div_self frame4 i m
  have hSumInt2 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((frame4.b (none, frame4.τ) m μ : ℝ) - frame4.b (some (.inr frame4.j), frame4.τ) m μ) * min hi μ / μ) = frame4.D₁ := by
    unfold ProfilePerturbationData.D₁ positiveProfileGap
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((frame4.b (none, frame4.τ) m μ : ℝ) - frame4.b (some (.inr frame4.j), frame4.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have hSumInt : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((frame4.b (none, frame4.τ) m μ : ℝ) - frame4.b (some (.inr frame4.j), frame4.τ) m μ) * min lo μ / μ) =
      lo * (totalWeight5 sc.n (frame4.b (none, frame4.τ)) - totalWeight5 sc.n (frame4.b (some (.inr frame4.j), frame4.τ))) := by
    unfold totalWeight5
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((frame4.b (none, frame4.τ) m μ : ℝ) - frame4.b (some (.inr frame4.j), frame4.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have hHiRightSubEq : frame4.profileTransferCost hi ((Finset.univ.erase frame4.j).map Function.Embedding.inr) - frame4.D₁ =
      hi * ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase frame4.j, ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr b'), τ')) := by
    unfold ProfilePerturbationData.profileTransferCost
    rw [hSumInt2, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have hScaledLoLeftEq : hi / lo * frame4.profileTransferCost lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) +
        hi * (totalWeight5 sc.n (frame4.b (none, frame4.τ)) - totalWeight5 sc.n (frame4.b (some (.inr frame4.j), frame4.τ))) +
        hi * ∑ a', ∑ τ', totalWeight5 sc.n (frame4.b (some (.inl a'), τ')) := by
    unfold ProfilePerturbationData.profileTransferCost
    rw [hSumInt, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) +
        (totalWeight5 sc.n (frame4.b (none, frame4.τ)) - totalWeight5 sc.n (frame4.b (some (.inr frame4.j), frame4.τ))) +
        ∑ a', ∑ τ', totalWeight5 sc.n (frame4.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr b'), τ')) =
      ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) +
        ∑ b' ∈ Finset.univ.erase frame4.j, ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr b'), τ')))
      (Finset.mem_univ frame4.j)).symm
  have hSumSplit : profileMassSum sc.n frame4.b =
      ∑ τ', totalWeight5 sc.n (frame4.b (none, τ')) + ∑ a', ∑ τ', totalWeight5 sc.n (frame4.b (some (.inl a'), τ')) +
        (∑ τ', totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) +
          ∑ b' ∈ Finset.univ.erase frame4.j, ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr b'), τ'))) := by
    unfold profileMassSum
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have hNoneSumSplit : ∑ τ', totalWeight5 sc.n (frame4.b (none, τ')) = totalWeight5 sc.n (frame4.b (none, frame4.τ)) +
      ∑ τ' ∈ Finset.univ.erase frame4.τ, totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => totalWeight5 sc.n (frame4.b (none, τ')))
      (Finset.mem_univ frame4.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := frame4.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : frame4.b (none, τ') = frame4.b (some (.inr frame4.j), τ') := by
      funext m μ
      show frame4.betaScale2.toNNReal * frame4.a (none, τ') m μ = frame4.betaScale2.toNNReal * frame4.a (some (.inr frame4.j), τ') m μ
      rw [h]
    exact congrArg (totalWeight5 sc.n) hb
  have hRightJSumSplit : ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) =
      totalWeight5 sc.n (frame4.b (some (.inr frame4.j), frame4.τ)) +
        ∑ τ' ∈ Finset.univ.erase frame4.τ, totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')))
      (Finset.mem_univ frame4.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * hSumSplit - hHiRightSubEq - hScaledLoLeftEq + hi * hNoneSumSplit - hi * hRightJSumSplit

end ZeroEstimates.Field.Quantitative2.ProfilePerturbation
