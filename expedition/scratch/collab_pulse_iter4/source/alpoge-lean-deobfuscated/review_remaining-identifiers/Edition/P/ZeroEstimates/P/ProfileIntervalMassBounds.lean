/- Reading edition
Shows each perturbed profile divided by μ is integrable on (0,∞) and bounds the interval
mass sum by products of section values over the two index families minus a correction
term.
-/

module
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.L.LocalDefectAveragingBounds
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.PairEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IntegralBounds2

theorem integrable_on_weight_div_self {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
    {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (transfer16.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.betaPos
  set C : ℝ := (transfer16.betaScale2.toNNReal : ℝ) with hC
  have hCNonneg : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (transfer16.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((transfer16.toBoundedStep i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hBEqCMulA : (transfer16.b i m μ : ℝ) = C * transfer16.a i m μ := by simp [ProfilePerturbationData.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hBEqCMulA]
    have hALeOne : (transfer16.a i m μ : ℝ) ≤ 1 := by exact_mod_cast transfer16.le_one i m μ
    have ha0 : (0 : ℝ) ≤ transfer16.a i m μ := NNReal.coe_nonneg _
    have h1 : (transfer16.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul hALeOne hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hCNonneg]
  · have h0 : transfer16.a i m μ = 0 := g.eq_zero_off_window (transfer16.nonneg6 i) m hμ
    rw [hBEqCMulA, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hCNonneg hβ.le) _

end IntegralBounds2

theorem mass_sum_le_interval_products {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
    {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers)
    (hActivityPos2 : 0 < transfer16.betaScale2) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hAdmissible22 : transfer16.UnitIntervalModel lo hi) :
    hi * profileMassSum sc.n transfer16.b ≤
      transfer16.truncatedProfileSum hi ((Finset.univ.erase transfer16.j).map Function.Embedding.inr) - transfer16.D₁ +
        hi / lo * transfer16.truncatedProfileSum lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have hBScale : ∀ i m μ, (transfer16.b i m μ : ℝ) = (transfer16.betaScale2.toNNReal : ℝ) * transfer16.a i m μ := fun i m μ => by
    simp [ProfilePerturbationData.b]
  have hd : ∀ m μ, ((transfer16.b (none, transfer16.τ) m μ : ℝ) - transfer16.b (some (.inr transfer16.j), transfer16.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine hAdmissible22 m μ fun h' => h ?_
    rw [hBScale, hBScale, ← mul_sub, h', mul_zero]
  have hint := fun i m => IntegralBounds2.integrable_on_weight_div_self transfer16 i m
  have hSumInt2 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((transfer16.b (none, transfer16.τ) m μ : ℝ) - transfer16.b (some (.inr transfer16.j), transfer16.τ) m μ) * min hi μ / μ) = transfer16.D₁ := by
    unfold ProfilePerturbationData.D₁ positiveProfileGap
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((transfer16.b (none, transfer16.τ) m μ : ℝ) - transfer16.b (some (.inr transfer16.j), transfer16.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have hSumInt : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((transfer16.b (none, transfer16.τ) m μ : ℝ) - transfer16.b (some (.inr transfer16.j), transfer16.τ) m μ) * min lo μ / μ) =
      lo * (totalWeight5 sc.n (transfer16.b (none, transfer16.τ)) - totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), transfer16.τ))) := by
    unfold totalWeight5
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((transfer16.b (none, transfer16.τ) m μ : ℝ) - transfer16.b (some (.inr transfer16.j), transfer16.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have hHiRightSubEq : transfer16.truncatedProfileSum hi ((Finset.univ.erase transfer16.j).map Function.Embedding.inr) - transfer16.D₁ =
      hi * ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase transfer16.j, ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr b'), τ')) := by
    unfold ProfilePerturbationData.truncatedProfileSum
    rw [hSumInt2, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have hScaledLoLeftEq : hi / lo * transfer16.truncatedProfileSum lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), τ')) +
        hi * (totalWeight5 sc.n (transfer16.b (none, transfer16.τ)) - totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), transfer16.τ))) +
        hi * ∑ a', ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inl a'), τ')) := by
    unfold ProfilePerturbationData.truncatedProfileSum
    rw [hSumInt, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), τ')) +
        (totalWeight5 sc.n (transfer16.b (none, transfer16.τ)) - totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), transfer16.τ))) +
        ∑ a', ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr b'), τ')) =
      ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), τ')) +
        ∑ b' ∈ Finset.univ.erase transfer16.j, ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr b'), τ')))
      (Finset.mem_univ transfer16.j)).symm
  have hSumSplit : profileMassSum sc.n transfer16.b =
      ∑ τ', totalWeight5 sc.n (transfer16.b (none, τ')) + ∑ a', ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inl a'), τ')) +
        (∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), τ')) +
          ∑ b' ∈ Finset.univ.erase transfer16.j, ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr b'), τ'))) := by
    unfold profileMassSum
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have hNoneSumSplit : ∑ τ', totalWeight5 sc.n (transfer16.b (none, τ')) = totalWeight5 sc.n (transfer16.b (none, transfer16.τ)) +
      ∑ τ' ∈ Finset.univ.erase transfer16.τ, totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => totalWeight5 sc.n (transfer16.b (none, τ')))
      (Finset.mem_univ transfer16.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := transfer16.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : transfer16.b (none, τ') = transfer16.b (some (.inr transfer16.j), τ') := by
      funext m μ
      show transfer16.betaScale2.toNNReal * transfer16.a (none, τ') m μ = transfer16.betaScale2.toNNReal * transfer16.a (some (.inr transfer16.j), τ') m μ
      rw [h]
    exact congrArg (totalWeight5 sc.n) hb
  have hRightJSumSplit : ∑ τ', totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), τ')) =
      totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), transfer16.τ)) +
        ∑ τ' ∈ Finset.univ.erase transfer16.τ, totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => totalWeight5 sc.n (transfer16.b (some (.inr transfer16.j), τ')))
      (Finset.mem_univ transfer16.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * hSumSplit - hHiRightSubEq - hScaledLoLeftEq + hi * hNoneSumSplit - hi * hRightJSumSplit

end ZeroEstimates.Field.Quantitative2.PairEstimates
