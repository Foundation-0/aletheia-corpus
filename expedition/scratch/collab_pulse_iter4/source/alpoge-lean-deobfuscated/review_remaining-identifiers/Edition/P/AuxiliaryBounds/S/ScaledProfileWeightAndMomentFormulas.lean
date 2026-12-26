/- Reading edition
Proves logarithmic integrability and total weight scaling for modified profiles, then
evaluates weighted sums for empty and full selections of the left coordinates.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSetupData
public import P.AuxiliaryBounds.B.BandConstantProfileIntegrals

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.CapSetup.ScaledProfileMoments

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.CapSetup

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (D : Data2 w sc g c σ₀ Nodes Grid N AlgNumbers C p)

theorem integrableOn_scaled_profile_div (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (D.frame4.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.beta_pos
  set K : ℝ := (D.frame4.betaScale2.toNNReal : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => K / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (D.frame4.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((D.frame4.toBoundedStep i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hbEqKMulA : (D.frame4.b i m μ : ℝ) = K * D.frame4.a i m μ := by simp [ProfilePerturbationData.b, hK]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hbEqKMulA]
    have haLeOne : (D.frame4.a i m μ : ℝ) ≤ 1 := by exact_mod_cast D.frame4.le_one i m μ
    have ha0 : (0 : ℝ) ≤ D.frame4.a i m μ := NNReal.coe_nonneg _
    have h1 : (D.frame4.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul haLeOne hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  · have h0 : D.frame4.a i m μ = 0 := g.eq_zero_off_window (D.frame4.nonneg9 i) m hμ
    rw [hbEqKMulA, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hβ.le) _

theorem totalWeight_scaled_profile (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    totalWeight5 sc.n (D.frame4.b i) = D.frame4.betaScale2 * totalWeight5 sc.n (D.frame4.a i) := by
  have hScaleNonneg : 0 ≤ D.frame4.betaScale2 := le_trans g.beta_pos.le D.frame4.base_le
  unfold totalWeight5
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [ProfilePerturbationData.b, NNReal.coe_mul, Real.coe_toNNReal _ hScaleNonneg]
  ring

theorem weighted_sum_eq_totalWeight_sums (A : Finset (σ₀ ⊕ Unit)) :
    D.frame4.profileTransferCost D.lo A = D.lo * ∑ τ', totalWeight5 sc.n (D.frame4.b (none, τ')) +
      D.lo * ∑ γ ∈ A, ∑ τ', totalWeight5 sc.n (D.frame4.b (some γ, τ')) := by
  classical
  have hd : ∀ m μ, ((D.frame4.b (none, D.frame4.τ) m μ : ℝ) - D.frame4.b (some (.inr D.frame4.j), D.frame4.τ) m μ) ≠ 0 →
      D.lo ≤ μ := by
    intro m μ h
    refine (D.joinShiftedUnit m μ fun h' => h ?_).1
    simp only [ProfilePerturbationData.b, NNReal.coe_mul]
    rw [← mul_sub, h', mul_zero]
  have hSumInt : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.frame4.b (none, D.frame4.τ) m μ : ℝ) - D.frame4.b (some (.inr D.frame4.j), D.frame4.τ) m μ) * min D.lo μ / μ) =
      D.lo * (totalWeight5 sc.n (D.frame4.b (none, D.frame4.τ)) - totalWeight5 sc.n (D.frame4.b (some (.inr D.frame4.j), D.frame4.τ))) := by
    unfold totalWeight5
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (integrableOn_scaled_profile_div D _ m) (integrableOn_scaled_profile_div D _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    rw [← sub_div]
    by_cases h : ((D.frame4.b (none, D.frame4.τ) m μ : ℝ) - D.frame4.b (some (.inr D.frame4.j), D.frame4.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h)]
      ring
  have hb : ∀ τ', τ' ≠ D.frame4.τ → D.frame4.b (none, τ') = D.frame4.b (some (.inr D.frame4.j), τ') := fun τ' h => by
    funext m μ
    show D.frame4.betaScale2.toNNReal * D.frame4.a (none, τ') m μ = D.frame4.betaScale2.toNNReal * D.frame4.a (some (.inr D.frame4.j), τ') m μ
    rw [D.frame4.eq τ' h]
  have hSumNoneEq : ∑ τ', totalWeight5 sc.n (D.frame4.b (none, τ')) = totalWeight5 sc.n (D.frame4.b (none, D.frame4.τ)) +
      ∑ τ' ∈ Finset.univ.erase D.frame4.τ, totalWeight5 sc.n (D.frame4.b (some (.inr D.frame4.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => totalWeight5 sc.n (D.frame4.b (none, τ')))
      (Finset.mem_univ D.frame4.τ)]
    congr 1
    exact Finset.sum_congr rfl fun τ' hτ' => by rw [hb τ' (Finset.ne_of_mem_erase hτ')]
  have hSumSomeEq : ∑ τ', totalWeight5 sc.n (D.frame4.b (some (.inr D.frame4.j), τ')) =
      totalWeight5 sc.n (D.frame4.b (some (.inr D.frame4.j), D.frame4.τ)) +
        ∑ τ' ∈ Finset.univ.erase D.frame4.τ, totalWeight5 sc.n (D.frame4.b (some (.inr D.frame4.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => totalWeight5 sc.n (D.frame4.b (some (.inr D.frame4.j), τ')))
      (Finset.mem_univ D.frame4.τ)).symm
  unfold ProfilePerturbationData.profileTransferCost
  rw [hSumInt]
  linear_combination D.lo * hSumSomeEq - D.lo * hSumNoneEq

theorem weighted_sum_inl_eq_scaled_moment : D.frame4.profileTransferCost D.lo (Finset.univ.map Function.Embedding.inl) = D.lo * D.frame4.betaScale2 * D.baseAndLeftWeightMass := by
  rw [weighted_sum_eq_totalWeight_sums, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, totalWeight_scaled_profile, ← Finset.mul_sum]
  unfold Data2.baseAndLeftWeightMass Data2.baseMoment
  ring

theorem weighted_sum_empty_eq_base_moment : D.frame4.profileTransferCost D.lo ∅ = D.lo * D.frame4.betaScale2 * D.baseMoment := by
  rw [weighted_sum_eq_totalWeight_sums]
  simp only [Finset.sum_empty, mul_zero, add_zero, totalWeight_scaled_profile, ← Finset.mul_sum]
  unfold Data2.baseMoment
  ring

end ZeroEstimates.Field.Quantitative2.LowerBound.CapSetup.ScaledProfileMoments
