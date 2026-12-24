/- Reading edition
Studies the homogenized profile μ·f(γ(μ)/μ) for zero-preserving Lipschitz f, proving
continuity, admissibility, additivity on disjoint supports, and Lipschitz bounds for base
and peak profiles on finite sets.
-/

module

public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)

structure ZeroPreservingLipschitz (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  distBound2 : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}

theorem coe_hom_of_nonneg (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  simp [hom, Real.coe_toNNReal _ hμ]

theorem coe_div_toNNReal (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal _ hμ]

theorem hom_smul_indicator (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I <;> rcases eq_or_ne μ.toNNReal 0 with h | h <;>
    simp [hom, hI, h, h0, mul_div_cancel_right₀, mul_comm]

namespace ZeroPreservingLipschitz

variable (h : ZeroPreservingLipschitz k f)

include h

theorem continuous2 : Continuous f := (LipschitzWith.of_dist_le_mul fun ω ω' => by
    simpa only [NNReal.dist_eq] using h.distBound2 ω ω').continuous

theorem hom_eq_zero (h0 : γ μ = 0) : hom f γ μ = 0 := by
  simp [hom, h0, h.zero]

theorem hom_lipschitz_of_pos (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [coe_hom_of_nonneg hμ.le, coe_hom_of_nonneg hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  have := h.distBound2 (γ μ / μ.toNNReal) (γ' μ / μ.toNNReal)
  rw [coe_div_toNNReal hμ.le, coe_div_toNNReal hμ.le, ← sub_div, abs_div, abs_of_pos hμ] at this
  exact (mul_le_mul_of_nonneg_left this hμ.le).trans_eq (by field_simp)

private theorem hom_le_const_mul (γ : ℝ → ℝ≥0) (μ : ℝ) : hom f γ μ ≤ k * γ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hom, Real.toNNReal_of_nonpos hμ]
  simpa [h.hom_eq_zero (γ := 0) rfl, ← NNReal.coe_le_coe] using h.hom_lipschitz_of_pos (γ' := 0) hμ

omit [Fact p.Prime] in
theorem admissible_hom (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (hom f γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨measurable_real_toNNReal.mul
    (h.continuous2.measurable.comp (hγ.1.div measurable_real_toNNReal)), k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hom_le_const_mul h γ μ).trans (by gcongr; exact hC ⟨μ, hμ, rfl⟩)

theorem hom_add_of_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.mp (h0 μ) with h0 | h0 <;> simp [hom, h0, h.zero]

theorem hom_indicator (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]

end ZeroPreservingLipschitz

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))

def base_proof (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - uniformLimitDensity N ω) / 2

open Classical in
def fiberDensity (ω : ℝ≥0) : ℝ≥0 := if squareInterp N ω s = t then uniformLimitDensity N ω else 0

theorem uniformLimitDensity_le_card_mul (ω : ℝ≥0) : uniformLimitDensity N ω ≤ N.card * ω := by
  simpa using limitDensity_le_sum N (fun _ => ω)

theorem uniformLimitDensity_zero : uniformLimitDensity N 0 = 0 := nonpos_iff_eq_zero.mp (by simpa using uniformLimitDensity_le_card_mul N 0)

theorem uniformLimitDensity_lipschitz (ω ω' : ℝ≥0) : |(uniformLimitDensity N ω : ℝ) - uniformLimitDensity N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using limitDensity_lipschitz N (fun _ => ω) (fun _ => ω')

theorem coe_baseCoeff (ω : ℝ≥0) : (base_proof N ω : ℝ) = (N.card * ω - uniformLimitDensity N ω) / 2 := by
  rw [base_proof, NNReal.coe_div, NNReal.coe_sub (uniformLimitDensity_le_card_mul N ω)]; push_cast; ring

theorem zeroPreservingLipschitz_baseProof : ZeroPreservingLipschitz N.card (base_proof N) := by
  refine ⟨by rw [← NNReal.coe_eq_zero, coe_baseCoeff, uniformLimitDensity_zero]; simp, fun ω ω' => ?_⟩
  rw [coe_baseCoeff, coe_baseCoeff, NNReal.coe_natCast, abs_le]
  have hl := abs_le.mp (uniformLimitDensity_lipschitz N ω ω')
  have hc : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  constructor <;> nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_left (le_abs_self ((ω : ℝ) - ω')) hc,
    mul_le_mul_of_nonneg_left (neg_abs_le ((ω : ℝ) - ω')) hc]

theorem density_le_of_target_ne {ω ω' : ℝ≥0} (h : squareInterp N ω s ≠ squareInterp N ω' s) :
    (uniformLimitDensity N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have hl := abs_le.mp (uniformLimitDensity_lipschitz N ω ω')
  rcases limitDensity_of_slope_ne N _ _ (fun e => h (congrFun e s)) with h0 | h0
  · rcases min_eq_iff.mp h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [show uniformLimitDensity N ω = 0 from h0, NNReal.coe_zero]; positivity
    · rw [show uniformLimitDensity N ω' = 0 from h0, NNReal.coe_zero] at hl; linarith [hl.2]
  · simp only [Finset.sum_const, nsmul_eq_mul] at h0
    change (uniformLimitDensity N ω : ℝ) + uniformLimitDensity N ω' ≤ _ at h0
    linarith [(uniformLimitDensity N ω').coe_nonneg]

theorem zeroPreservingLipschitz_importedGapProof : ZeroPreservingLipschitz N.card (fiberDensity N s t) := by
  refine ⟨by simp [fiberDensity, uniformLimitDensity_zero], fun ω ω' => ?_⟩
  rw [NNReal.coe_natCast]
  unfold fiberDensity
  split_ifs with h h' h'
  · exact uniformLimitDensity_lipschitz N ω ω'
  · simpa using density_le_of_target_ne N s (h ▸ Ne.symm h')
  · simpa [abs_sub_comm] using density_le_of_target_ne N s (ω := ω') (ω' := ω) (h' ▸ Ne.symm h)
  · simp; positivity

theorem target_eq_of_hom_pointCoeff_ne_zero (h : hom (fiberDensity N s t) γ μ ≠ 0) :
    γ μ ≠ 0 ∧ squareInterp N (γ μ / μ.toNNReal) s = t := by
  unfold hom fiberDensity at h
  exact ⟨fun h0 => h (by simp [h0, uniformLimitDensity_zero]), by_contra fun ht => h (by simp [ht])⟩

theorem pointCoeff_eq_of_target {ω : ℝ≥0} (h : 0 < uniformLimitDensity N ω → squareInterp N ω s = t) :
    fiberDensity N s t ω = uniformLimitDensity N ω ∧ ∀ u, u ≠ t → fiberDensity N s u ω = 0 := by
  rcases eq_zero_or_pos (uniformLimitDensity N ω) with h0 | hpos
  · simp [fiberDensity, h0]
  · exact ⟨by simp [fiberDensity, h hpos], fun u hu => by simp [fiberDensity, h hpos, hu.symm]⟩

theorem hom_coeffs_of_large_weight (hμ : 1 ≤ μ)
    (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (base_proof N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (fiberDensity N s u) γ μ = 0) ∧
      hom (base_proof N) γ μ + hom (fiberDensity N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  rcases h with h0 | ⟨h1, h2⟩
  · simp [h0, hom, base_proof, fiberDensity, uniformLimitDensity_zero]
  set ω := γ μ / μ.toNNReal with hω
  have hOmegaEqRatio : (ω : ℝ) = γ μ / μ := coe_div_toNNReal hμ0 _
  have hμp : (0 : ℝ) < μ := by linarith
  obtain ⟨hd, hφ⟩ := constant_weight_formula_le_one N ω
    (by rw [hOmegaEqRatio, mul_div_assoc', le_div_iff₀ hμp]; linarith)
    (by rw [← NNReal.coe_le_coe, hOmegaEqRatio, NNReal.coe_one, div_le_one hμp]; exact h2)
  obtain ⟨hgs, hgu⟩ := pointCoeff_eq_of_target N s s (ω := ω) fun hp => congrFun (hφ hp) s
  have hγ : γ μ ≠ 0 := fun h0 => by rw [h0, NNReal.coe_zero, mul_zero] at h1; linarith
  have hB : (hom (base_proof N) γ μ : ℝ) = μ := by rw [coe_hom_of_nonneg hμ0, ← hω, coe_baseCoeff, hd]; ring
  refine ⟨NNReal.coe_injective (by simp [hγ, hB, Real.coe_toNNReal _ hμ0]),
    fun u hu => by simp [hom, ← hω, hgu u hu], ?_⟩
  have hle : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hμ0]; push_cast; linarith
  apply NNReal.coe_injective
  rw [NNReal.coe_add, hB, coe_hom_of_nonneg hμ0, ← hω, hgs, hd, NNReal.coe_sub hle,
    Real.coe_toNNReal _ hμ0, hOmegaEqRatio]
  push_cast
  field_simp
  ring

section Three

variable (hp : 7 ≤ p)

include hp

theorem natCast_ne_of_lt_seven {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem card_zeroTwoThree : (zeroTwoThreePoints p).card = 3 := by
  have h (a b : ℕ) (hab : a ≠ b := by decide) (ha : a < 7 := by decide) (hb : b < 7 := by decide) :
      (a : ZMod p) ≠ b := natCast_ne_of_lt_seven hp hab ha hb
  rw [zeroTwoThreePoints, Finset.card_map]
  exact Finset.card_eq_three.mpr
    ⟨0, 2, 3, by simpa using h 0 2, by simpa using h 0 3, by simpa using h 2 3, rfl⟩

theorem projective_six_ne_two : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun h =>
  natCast_ne_of_lt_seven hp (a := 6) (b := 2) (by decide) (by decide) (by decide)
    (by exact_mod_cast OnePoint.coe_injective h)

theorem triple_six_coeffs_supported_six_two (ω : ℝ≥0) :
    fiberDensity (zeroTwoThreePoints p) (6 : ZMod p) (6 : ZMod p) ω + fiberDensity (zeroTwoThreePoints p) (6 : ZMod p) (2 : ZMod p) ω =
            uniformLimitDensity (zeroTwoThreePoints p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) →
        fiberDensity (zeroTwoThreePoints p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (uniformLimitDensity (zeroTwoThreePoints p) ω) with h0 | hpos
  · simp [fiberDensity, h0]
  rcases three_point_map_six_eq_six_or_two ω hp hpos with hFirstCase | h2
  · obtain ⟨ht, hu⟩ := pointCoeff_eq_of_target _ _ _ fun _ => hFirstCase
    exact ⟨by rw [ht, hu _ (Ne.symm (projective_six_ne_two hp)), add_zero], fun u huNe _ => hu u huNe⟩
  · obtain ⟨ht, hu⟩ := pointCoeff_eq_of_target _ _ _ fun _ => h2
    exact ⟨by rw [ht, hu _ (projective_six_ne_two hp), zero_add], fun u _ hu2 => hu u hu2⟩

theorem parameter_bounds {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ squareInterp (zeroTwoThreePoints p) ω s = s := by
  have hc := card_zeroTwoThree hp
  rcases le_total ω 1 with hω | hω
  · obtain ⟨hd, hφ⟩ := constant_weight_formula_le_one (zeroTwoThreePoints p) ω (by rw [hc]; push_cast; linarith) hω
    norm_num [hc] at hd
    have hEq15 : (ω : ℝ) ≤ 1 := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_left (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩
  · obtain ⟨hd, hφ⟩ := three_point_weight_formula_ge_one (zeroTwoThreePoints p) ω hc hω
      (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    have hEq15 : (1 : ℝ) ≤ ω := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_right (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩

theorem triple_density_bound_outside_middle {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p)
    (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) : 5 * (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) ≤ 3 * ω := by
  have hOneLeP : (1 : ℝ) ≤ p := by norm_cast; omega
  have key := three_point_weight_bound_outside_gaps (zeroTwoThreePoints p) ω (card_zeroTwoThree hp) fun i ⟨hi1, hIntegrable20⟩ => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hle : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hOneLeP (by omega)
      rw [zpow_neg_one] at hle
      have : (p : ℝ)⁻¹ * (p * ω) = ω := by field_simp
      nlinarith [inv_pos.mpr (zero_lt_one.trans_le hOneLeP)]
    · exact h (by simpa using And.intro hi1 hIntegrable20)
    · have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hOneLeP (by omega)
      rw [zpow_one] at hle
      linarith
  exact_mod_cast key

end Three

end AuxiliaryTheory.PrimeCoordinates.ImportedGap
