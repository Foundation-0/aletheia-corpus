/- Reading edition
Derives the perturbation distance bound from an auxiliary hypothesis and hence from the
band approximant hypothesis for Galois number fields.
-/

module
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.AuxiliaryBounds.L.LoweringExponentInShiftWitnessData
public import P.AuxiliaryBounds.R.RectangleStepProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

theorem perturbation_bound_of_aux_hypothesis (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : ProfilePerturbationBound L) :
    PerturbationDistanceBound L := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR p hp σ₀ σ₁ _ _ _ _ j hcard τ S hφ hf l Lw hBounds hout hL hLAux N _ scaleBound indexType _ _ _ _ X T₀ T₁ hHundred hFirstLower
    hJoint3 AlgNumbers _ U hU hU₀ hU₁ hQb hE hN hN' u u' hu hu' huBound5 huPrimeBound2 V₀ V₀' hVLeft hVPrime3 hq hq' x x' hx hx'
  have hβ := g.beta_pos
  have hη := g.eta_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeTSq : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have hFComparison : ∀ i, (S (some (.inr j), τ)).f i ≤ (S (none, τ)).f i ∧
      (S (none, τ)).f i ≤ (S (some (.inr j), τ)).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + Lw
    · rw [hBounds i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have hBetaExpMono : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) :=
    ZeroEstimates.grid_point_mono g (by omega)
  have hhi : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := ZeroEstimates.grid_point_mono g (show min (l + Lw) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have hExpEqPow2 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have hBetaExpRatioBound : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      ((p.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + Lw) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + Lw := by
      exact_mod_cast (show min (l + Lw) g.K ≤ min l g.K + Lw by omega)
    linarith
  have hStepComparison : ∀ m μ, (S (some (.inr j), τ)).toBoundedStep m μ ≤ (S (none, τ)).toBoundedStep m μ ∧
      (S (none, τ)).toBoundedStep (m + 1) μ ≤ (S (some (.inr j), τ)).toBoundedStep m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.windowBand i
    · obtain ⟨i, hi, hLt5⟩ := hμ
      have key : ∀ (s : RectangleRepresentation g) (m : ℕ), s.toBoundedStep m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => ZeroEstimates.step_eq_on_cell s hi hLt5 m
      simp only [key, hφ]
      exact ⟨ZeroEstimates.indicator_lt_mono (hFComparison i).1, ZeroEstimates.indicator_succ_lt_le (hFComparison i).2⟩
    · push_neg at hμ
      simp only [ZeroEstimates.step_eq_zero_off_cells _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S (none, τ)).toBoundedStep m μ : ℝ) - (S (some (.inr j), τ)).toBoundedStep m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S (none, τ)).toBoundedStep m μ : ℝ) - (S (some (.inr j), τ)).toBoundedStep m μ) ∧
        g.β * (((S (none, τ)).toBoundedStep m μ : ℝ) - (S (some (.inr j), τ)).toBoundedStep m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.windowBand i
    · obtain ⟨i, hi, hLt5⟩ := hμ
      have key : ∀ (s : RectangleRepresentation g) (m : ℕ), s.toBoundedStep m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => ZeroEstimates.step_eq_on_cell s hi hLt5 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + Lw
      · have hfi := hBounds i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j), τ)).f i := by
          by_contra hNonzero
          rcases Nat.lt_or_gt_of_ne hNonzero with h1 | h1
          · simp [h1, show m < (S (some (.inr j), τ)).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j), τ)).f i + 1 by omega,
              show ¬ m < (S (some (.inr j), τ)).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j), τ)).f i)), if_neg (lt_irrefl ((S (some (.inr j), τ)).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := hLt5.1
        have hMuLeBetaExp : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hLt5.2
        have e1 := ZeroEstimates.grid_point_mono g (show min l g.K ≤ i by omega)
        have e2 := ZeroEstimates.grid_point_mono g (show i + 1 ≤ min (l + Lw) g.K by omega)
        rw [Nat.cast_succ] at e2
        have hExpEqPow2 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le hOneLeTSq, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [ZeroEstimates.step_eq_zero_off_cells _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  have heq : ∀ τ', τ' ≠ τ → (S (none, τ')).toBoundedStep = (S (some (.inr j), τ')).toBoundedStep := by
    intro τ' hτ'
    funext m μ
    unfold RectangleRepresentation.toBoundedStep
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ (none, τ') i, hφ (some (.inr j), τ') i, hLAux τ' hτ' i]
  let scaleData : ProfilePerturbationData w sc g c σ₀ σ₁ scaleBound indexType N AlgNumbers :=
    { j := j, τ := τ, card := hcard, a := fun α => (S α).toBoundedStep,
      toBoundedStep := fun α => ZeroEstimates.step_isBounded (S α) (hf α), nonneg9 := fun α => ZeroEstimates.step_adapted (S α),
      le_one := fun α => ZeroEstimates.step_le_one (S α), betaScale2 := g.β, base_le := le_rfl,
      betaUpper := le_mul_of_one_le_right hβ.le hOneLeTSq, int := hStepComparison, scaledGapBounds := fun m μ hd => (hdiff m μ hd).2,
      eq := heq, X := X, T₀ := T₀, T₁ := T₁, firstBound := hHundred, auxBound8 := hFirstLower, exists_uniform_multiplier_of_lifts := hJoint3, U := U, cont2 := hU,
      baseCondition2 := hU₀, mono36 := hU₁, pow_bounds2 := hQb, exists_encoding := hE, scale_bounds2 := ⟨hN, hN'⟩ }
  exact hc w sc g hR σ₀ σ₁ scaleBound indexType N AlgNumbers scaleData p hp _ _ hlo hBetaExpMono hhi hBetaExpRatioBound (fun m μ hd => (hdiff m μ hd).1)
    u u' hu hu' huBound5 huPrimeBound2 V₀ V₀' hVLeft hVPrime3 hq hq' x x' hx hx'

theorem derived_from_shear (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : BandApproximantExists L) : PerturbationDistanceBound L :=
  perturbation_bound_of_aux_hypothesis L (profile_perturbation_bound_of_band_approximant hH)

end ZeroEstimates.Field.Quantitative2
