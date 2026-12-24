/- Reading edition
Establishes integrability and scaling of profile weights and evaluates weighted sums at
the lower endpoint for the left indices and the empty set.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SmallDigitFold.LowerEndpointWeights

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

theorem integrable_on_divisor_weight_div (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (D.transfer16.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.betaPos
  set K : ℝ := (D.transfer16.betaScale2.toNNReal : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => K / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (D.transfer16.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((D.transfer16.toBoundedStep i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hbEqKMulA : (D.transfer16.b i m μ : ℝ) = K * D.transfer16.a i m μ := by simp [ProfilePerturbationData.b, hK]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hbEqKMulA]
    have haLeOne : (D.transfer16.a i m μ : ℝ) ≤ 1 := by exact_mod_cast D.transfer16.le_one i m μ
    have ha0 : (0 : ℝ) ≤ D.transfer16.a i m μ := NNReal.coe_nonneg _
    have h1 : (D.transfer16.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul haLeOne hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  · have h0 : D.transfer16.a i m μ = 0 := g.eq_zero_off_window (D.transfer16.nonneg6 i) m hμ
    rw [hbEqKMulA, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hβ.le) _

theorem weight_mass_b_eq_activity_mul_mass_a (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    totalWeight5 sc.n (D.transfer16.b i) = D.transfer16.betaScale2 * totalWeight5 sc.n (D.transfer16.a i) := by
  have hScaleNonneg : 0 ≤ D.transfer16.betaScale2 := le_trans g.betaPos.le D.transfer16.betaLower
  unfold totalWeight5
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [ProfilePerturbationData.b, NNReal.coe_mul, Real.coe_toNNReal _ hScaleNonneg]
  ring

theorem product_le_sections_lo_eq_sum (A : Finset (σ₀ ⊕ Unit)) :
    D.transfer16.truncatedProfileSum D.lo A = D.lo * ∑ τ', totalWeight5 sc.n (D.transfer16.b (none, τ')) +
      D.lo * ∑ γ ∈ A, ∑ τ', totalWeight5 sc.n (D.transfer16.b (some γ, τ')) := by
  classical
  have hd : ∀ m μ, ((D.transfer16.b (none, D.transfer16.τ) m μ : ℝ) - D.transfer16.b (some (.inr D.transfer16.j), D.transfer16.τ) m μ) ≠ 0 →
      D.lo ≤ μ := by
    intro m μ h
    refine (D.joinShiftedUnit m μ fun h' => h ?_).1
    simp only [ProfilePerturbationData.b, NNReal.coe_mul]
    rw [← mul_sub, h', mul_zero]
  have hSumInt : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.transfer16.b (none, D.transfer16.τ) m μ : ℝ) - D.transfer16.b (some (.inr D.transfer16.j), D.transfer16.τ) m μ) * min D.lo μ / μ) =
      D.lo * (totalWeight5 sc.n (D.transfer16.b (none, D.transfer16.τ)) - totalWeight5 sc.n (D.transfer16.b (some (.inr D.transfer16.j), D.transfer16.τ))) := by
    unfold totalWeight5
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (integrable_on_divisor_weight_div D _ m) (integrable_on_divisor_weight_div D _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    rw [← sub_div]
    by_cases h : ((D.transfer16.b (none, D.transfer16.τ) m μ : ℝ) - D.transfer16.b (some (.inr D.transfer16.j), D.transfer16.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h)]
      ring
  have hb : ∀ τ', τ' ≠ D.transfer16.τ → D.transfer16.b (none, τ') = D.transfer16.b (some (.inr D.transfer16.j), τ') := fun τ' h => by
    funext m μ
    show D.transfer16.betaScale2.toNNReal * D.transfer16.a (none, τ') m μ = D.transfer16.betaScale2.toNNReal * D.transfer16.a (some (.inr D.transfer16.j), τ') m μ
    rw [D.transfer16.eq τ' h]
  have hSumNoneEq : ∑ τ', totalWeight5 sc.n (D.transfer16.b (none, τ')) = totalWeight5 sc.n (D.transfer16.b (none, D.transfer16.τ)) +
      ∑ τ' ∈ Finset.univ.erase D.transfer16.τ, totalWeight5 sc.n (D.transfer16.b (some (.inr D.transfer16.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => totalWeight5 sc.n (D.transfer16.b (none, τ')))
      (Finset.mem_univ D.transfer16.τ)]
    congr 1
    exact Finset.sum_congr rfl fun τ' hτ' => by rw [hb τ' (Finset.ne_of_mem_erase hτ')]
  have hSumSomeEq : ∑ τ', totalWeight5 sc.n (D.transfer16.b (some (.inr D.transfer16.j), τ')) =
      totalWeight5 sc.n (D.transfer16.b (some (.inr D.transfer16.j), D.transfer16.τ)) +
        ∑ τ' ∈ Finset.univ.erase D.transfer16.τ, totalWeight5 sc.n (D.transfer16.b (some (.inr D.transfer16.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => totalWeight5 sc.n (D.transfer16.b (some (.inr D.transfer16.j), τ')))
      (Finset.mem_univ D.transfer16.τ)).symm
  unfold ProfilePerturbationData.truncatedProfileSum
  rw [hSumInt]
  linear_combination D.lo * hSumSomeEq - D.lo * hSumNoneEq

theorem product_le_sections_lo_univ_inl : D.transfer16.truncatedProfileSum D.lo (Finset.univ.map Function.Embedding.inl) = D.lo * D.transfer16.betaScale2 * D.baseAndLeftWeightMass := by
  rw [product_le_sections_lo_eq_sum, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, weight_mass_b_eq_activity_mul_mass_a, ← Finset.mul_sum]
  unfold SphereCapData.baseAndLeftWeightMass SphereCapData.baseWeightMass
  ring

theorem product_le_sections_lo_empty : D.transfer16.truncatedProfileSum D.lo ∅ = D.lo * D.transfer16.betaScale2 * D.baseWeightMass := by
  rw [product_le_sections_lo_eq_sum]
  simp only [Finset.sum_empty, mul_zero, add_zero, weight_mass_b_eq_activity_mul_mass_a, ← Finset.mul_sum]
  unfold SphereCapData.baseWeightMass
  ring

end ZetaTheory.SmallDigitFold.LowerEndpointWeights
