/- Reading edition
Proves the local pairing inequality at a fixed origin. It averages a monotone truncated
pairing profile over e equally spaced shifts and rescales the unit interval integral into
e pieces.
-/

module
public import P.Zeta.G.GradedPullbackByPolynomialPair
public import P.Zeta.P.PullbackSaturatedFamilyProperties
public import P.Zeta.L.LocalRamificationJetBound
public import P.Auxiliary.L.LocalPairingDiscretizationAndLimits

@[expose] public section

open Polynomial MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2.OriginPairingAverage
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedSupport2

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem truncate_step_eq (A : ℝ≥0) (x : M.F) {a : ℝ} (h₁ : -(A : ℝ) < a) (h₂ : a ≤ A) :
    (x.truncate2 A).step a = x.step a := by
  show (if a ≤ -(A : ℝ) then ⊤ else if a ≤ (A : ℝ) then x.step a else ⊥) = x.step a
  rw [if_neg (not_le.2 h₁), if_pos h₂]

theorem chartMatrix_zero_det_ne_zero : (chartMatrix ((0 : K) : OnePoint K)).det ≠ 0 := by
  have h : chartMatrix ((0 : K) : OnePoint K) = !![1, -0; 0, 1] := rfl
  rw [h, Matrix.det_fin_two_of]
  simp

theorem one_le_target_order_of_fixed_zero (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G)
    (hψ : projectivePairEval F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) :
    1 ≤ projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree F G) (targetPolynomial (projectivePairEval F G ((0 : K) : OnePoint K)) F G) := by
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    have hu : IsUnit F := isCoprime_zero_right.1 hFG
    have h0 : pairDegree F 0 = 0 := by simp [pairDegree, natDegree_eq_zero_of_isUnit hu]
    omega
  have hEvalZero : G.eval 0 = 0 := by
    have h := hψ
    change projectiveRatio (F.eval 0) (G.eval 0) = ((0 : K) : OnePoint K) at h
    unfold projectiveRatio at h
    split_ifs at h with h0
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · rcases div_eq_zero_iff.1 (OnePoint.coe_injective h) with h1 | h1
      · exact h1
      · exact absurd h1 h0
  rw [hψ]
  change 1 ≤ rootMultiplicity (0 : K) (G - C 0 * F)
  rw [map_zero, zero_mul, sub_zero]
  exact Polynomial.rootMultiplicity_pos'.2 ⟨hGNeZero, hEvalZero⟩

def originPairingProfile (𝔟 : SaturatedFamily M) (z : M.F) (n : ℕ) (φ : ℝ) : ℝ :=
  𝔟.localPairing (chartMatrix ((0 : K) : OnePoint K)) ((shiftDiscretize z φ).truncate2 (n : ℝ≥0))

theorem originPairingProfile_monotone (𝔟 : SaturatedFamily M) (z : M.F) (n : ℕ) : Monotone (originPairingProfile 𝔟 z n) := by
  intro φ φ' hφ
  refine SaturatedFamily.localPairing_mono 𝔟 chartMatrix_zero_det_ne_zero fun a => truncate_step_mono (fun b => ?_) _ a
  rw [shiftDiscretize_step, shiftDiscretize_step]
  exact z.anti (by linarith)

theorem sum_originPairingProfile_le (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hFamily14 : 𝔟.HasFiniteDegree)
    (hψ : projectivePairEval F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) {e : ℕ}
    (he : projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree F G) (targetPolynomial (projectivePairEval F G ((0 : K) : OnePoint K)) F G) = e)
    (he1 : 1 ≤ e) (z : M.F) (n : ℕ) (θ : ℝ) :
    ∑ r : Fin e, originPairingProfile 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) ≤
      originPairingProfile (pullbackSaturated F G (pairDegree F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ := by
  have hg := (chartMatrix_zero_det_ne_zero : (chartMatrix ((0 : K) : OnePoint K)).det ≠ 0)
  have heR : (0 : ℝ) < e := by exact_mod_cast he1
  have he0 : (e : ℝ≥0) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hL := LocalRamificationJets.sum_dim_le_pullback_ramified (𝔟 := 𝔟) hFG hδ hψ he n
    (fun r : Fin e => (shiftDiscretize z ((((r : ℕ) : ℝ) + θ) / e)).truncate2 (n : ℝ≥0))
    ((shiftDiscretize ((e : ℝ≥0) • z) θ).truncate2 ((e * n : ℕ) : ℝ≥0)) (by
      intro j hj r k hk hjk
      beta_reduce
      have hj' : (j : ℝ) < 2 * n := by exact_mod_cast hj
      have hk' : (k : ℝ) < 2 * ((e * n : ℕ) : ℝ) := by exact_mod_cast hk
      have hEJLe : (e : ℝ) * j + ((r : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
      have h1 : ((shiftDiscretize z ((((r : ℕ) : ℝ) + θ) / e)).truncate2 (n : ℝ≥0)).step ((n : ℝ) - j) ≤
          z.step ((n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e) := by
        rw [truncate_step_eq (n : ℝ≥0) (shiftDiscretize z ((((r : ℕ) : ℝ) + θ) / e))
          (by push_cast; linarith) (by push_cast; linarith), shiftDiscretize_step]
        exact z.anti (by linarith [Int.le_ceil ((n : ℝ) - j)])
      have h2 : z.step ((((e * n : ℕ) : ℝ) - k - θ) / e) ≤
          ((shiftDiscretize ((e : ℝ≥0) • z) θ).truncate2 ((e * n : ℕ) : ℝ≥0)).step (((e * n : ℕ) : ℝ) - k) := by
        rw [truncate_step_eq ((e * n : ℕ) : ℝ≥0) (shiftDiscretize ((e : ℝ≥0) • z) θ)
          (by push_cast at hk' ⊢; linarith) (by push_cast; linarith), shiftDiscretize_step]
        have hc : ⌈((e * n : ℕ) : ℝ) - (k : ℝ)⌉ = ((e * n : ℕ) : ℤ) - k := by
          rw [show ((e * n : ℕ) : ℝ) - (k : ℝ) = ((((e * n : ℕ) : ℤ) - k : ℤ) : ℝ) by push_cast <;> ring,
            Int.ceil_intCast]
        rw [hc, Filtration2.smul_step_of_ne_zero he0]
        apply le_of_eq
        congr 1
        push_cast <;> ring
      have h3 : (((e * n : ℕ) : ℝ) - k - θ) / e ≤ (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e := by
        have hd : (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e - (((e * n : ℕ) : ℝ) - k - θ) / e =
            ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := by
          push_cast
          field_simp
          ring
        have h0 : 0 ≤ ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := div_nonneg (by linarith) heR.le
        linarith
      exact h1.trans ((z.anti h3).trans h2))
  unfold originPairingProfile
  rw [SaturatedFamily.localPairing_eq_truncated_of_integer _ hg (truncate_discretize_isIntegerStep _ θ (e * n)),
    Finset.sum_congr rfl fun r _ => SaturatedFamily.localPairing_eq_truncated_of_integer 𝔟 hg (truncate_discretize_isIntegerStep z _ n)]
  simp only [SaturatedFamily.truncatedLocalPairing]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    growthRate_pullbackSaturated hFG hδ hFamily14]
  have h4 : (e : ℝ) * ((n : ℝ) * 𝔟.growthRate) = ((e * n : ℕ) : ℝ) * 𝔟.growthRate := by push_cast; ring
  linarith

theorem mul_intervalIntegral_eq_sum_rescaled {f : ℝ → ℝ} (hf : Monotone f) {e : ℕ} (he1 : 1 ≤ e) :
    (e : ℝ) * ∫ φ in (0 : ℝ)..1, f φ = ∑ r : Fin e, ∫ θ in (0 : ℝ)..1, f ((((r : ℕ) : ℝ) + θ) / e) := by
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hr : ∀ r : ℕ, ∫ θ in (0 : ℝ)..1, f (((r : ℝ) + θ) / e) =
      (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ := by
    intro r
    simp_rw [add_div]
    rw [intervalIntegral.integral_comp_add_div f heR, smul_eq_mul, zero_div, add_zero,
      show ((r : ℝ) / e + 1 / e) = ((r + 1 : ℕ) : ℝ) / e by push_cast; ring]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / e) (n := e) (fun k _ => hf.intervalIntegrable)
  simp only [Nat.cast_zero, zero_div, div_self heR] at hsum
  rw [← hsum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ)]
  exact Finset.sum_congr rfl fun r _ => (hr r).symm

theorem localPairing_bound_at_origin (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hFamily14 : 𝔟.HasFiniteDegree)
    (hψ : projectivePairEval F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) (z : M.F) :
    (projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree F G) (targetPolynomial (projectivePairEval F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.localPairing (chartMatrix (projectivePairEval F G ((0 : K) : OnePoint K))) z ≤
      (pullbackSaturated F G (pairDegree F G) 𝔟).localPairing (chartMatrix ((0 : K) : OnePoint K)) ((projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree F G) (targetPolynomial (projectivePairEval F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z) := by
  have he1 := one_le_target_order_of_fixed_zero hFG hδ hψ
  obtain ⟨e, he⟩ : ∃ e, projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree F G)
      (targetPolynomial (projectivePairEval F G ((0 : K) : OnePoint K)) F G) = e := ⟨_, rfl⟩
  rw [he] at he1 ⊢
  rw [hψ]
  have hg := (chartMatrix_zero_det_ne_zero : (chartMatrix ((0 : K) : OnePoint K)).det ≠ 0)
  have hint : ∀ n : ℕ, (e : ℝ) * 𝔟.localPairing (chartMatrix ((0 : K) : OnePoint K)) (z.truncate2 (n : ℝ≥0)) ≤
      (pullbackSaturated F G (pairDegree F G) 𝔟).localPairing (chartMatrix ((0 : K) : OnePoint K))
        (((e : ℝ≥0) • z).truncate2 ((e * n : ℕ) : ℝ≥0)) := by
    intro n
    rw [SaturatedFamily.localPairing_truncate_eq_average 𝔟 hg z n, SaturatedFamily.localPairing_truncate_eq_average _ hg _ (e * n)]
    have hmono : ∀ r : Fin e, Monotone fun θ : ℝ => originPairingProfile 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) := by
      intro r a b hab
      apply originPairingProfile_monotone
      gcongr
    show (e : ℝ) * ∫ θ in (0 : ℝ)..1, originPairingProfile 𝔟 z n θ ≤
      ∫ θ in (0 : ℝ)..1, originPairingProfile (pullbackSaturated F G (pairDegree F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ
    rw [mul_intervalIntegral_eq_sum_rescaled (originPairingProfile_monotone 𝔟 z n) he1,
      ← intervalIntegral.integral_finset_sum fun r _ => (hmono r).intervalIntegrable]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Monotone.intervalIntegrable fun a b hab => Finset.sum_le_sum fun r _ => hmono r hab)
      (originPairingProfile_monotone _ _ _).intervalIntegrable fun θ _ => ?_
    exact sum_originPairingProfile_le hFG hδ hFamily14 hψ he he1 z n θ
  have hTendsto := (SaturatedFamily.tendsto_localPairing_truncate 𝔟 hg z).const_mul (e : ℝ)
  have hTendstoComp := (SaturatedFamily.tendsto_localPairing_truncate (pullbackSaturated F G (pairDegree F G) 𝔟) hg ((e : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n he1) tendsto_id)
  exact le_of_tendsto_of_tendsto' hTendsto hTendstoComp hint

end ZetaTheory.WeightedSupport2.OriginPairingAverage
