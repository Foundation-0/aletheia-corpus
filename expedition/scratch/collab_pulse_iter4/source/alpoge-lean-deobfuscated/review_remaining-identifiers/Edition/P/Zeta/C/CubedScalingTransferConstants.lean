/- Reading edition
Builds a scaling datum with the threshold cubed, checks that induced graded families agree
when their evaluations do, matches the corresponding digit bounds, and derives transfer
constants.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.G.GridLiftWindowEstimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowIndicatorFamilies

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private def cubedScaling (sc : InfiniteDepthScaling) (hTCubedLeG : sc.T ^ 3 ≤ sc.G) (he : sc.e ≤ (sc.T ^ 5)⁻¹) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := sc.e * sc.T ^ 2
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := by
    have h1 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
    have h3 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ h1 (by norm_num)
    linarith [sc.depthBound2]
  hundred_le_T := by
    have h1 : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
    exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
  threshold_le_half := hTCubedLeG
  tPowInvPos := mul_pos sc.tPowInvPos (by have := sc.hundred_le_T; positivity)
  power_bound := by
    have hTPos4 : 0 < sc.T := by linarith [sc.hundred_le_T]
    rw [show sc.T ^ 5 = sc.T ^ 3 * sc.T ^ 2 by ring, mul_inv] at he
    have h2 : 0 < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ 3)⁻¹ * (sc.T ^ 2)⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right he h2.le
      _ = 1 / sc.T ^ 3 := by field_simp
  tauPos := sc.tauPos
  tauBound2 := by
    have hTPos4 : 0 < sc.T := by linarith [sc.hundred_le_T]
    have e1 : sc.e * sc.T ^ 2 / sc.T ^ 3 = sc.e / sc.T := by field_simp
    rw [e1]
    exact sc.tauBound2
  lambdaLe := by
    have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
    have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half, sc.hundred_le_T]
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ hOneLeT5
    have hd : sc.G / (sc.e * sc.T ^ 2) ≤ sc.G / sc.e := by
      apply div_le_div_of_nonneg_left hGNonneg sc.tPowInvPos
      nlinarith [sc.tPowInvPos]
    exact le_trans (pow_le_pow_left₀ (div_nonneg hGNonneg (mul_pos sc.tPowInvPos (by positivity)).le) hd 20) sc.lambdaLe

private theorem gradedFamily_eq_of_eval_eq {w : ZeroEstimates.Setup2} {sc sc' : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) (J' : w.VanishingWeights sc' q a) (h : J'.Y = J.Y) :
    J'.toRationalApproximantFamily.toStructuralData = J.toRationalApproximantFamily.toStructuralData := by
  unfold ZeroEstimates.Setup2.RationalApproximantFamily.toStructuralData
  congr 1

private theorem lowDigitSum_cubed_eq (sc sc' : InfiniteDepthScaling) (h : sc'.T = sc.T ^ 3) : PrimePowerApproximation.lowDigitSum sc' 5 = PrimePowerApproximation.lowDigitSum sc 4 := by
  have hTPos4 : 0 ≤ sc.T := by linarith [sc.hundred_le_T]
  unfold PrimePowerApproximation.lowDigitSum
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4]
  norm_num

theorem exists_constants_cubed_transfer (hH : BandApproximantExists) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (B : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N), Uniform2 (pair2 B X) →
      dist ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B o) (X o)) ⊞₂
          partitionValue w.A.toEquivariantModel B)
        ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
  obtain ⟨C₁, c₁, hS⟩ := exists_grid_lift_window_estimate hH
  refine ⟨C₁, 3 * c₁ + 62, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hSizeAux 𝓔 hinj radius9 hAbsBound hLogBound Q _ hQ hLogQ J B X hBX
  obtain ⟨⟨he, hInvBetaLeTau⟩, hK, hKEta, hTPowLeBeta, hBetaLeLo, hLoBound, hlo, hThin, hY⟩ := hE.width_params_exist
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT5).trans hTPowLeBeta
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hTPowMono : ∀ k, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ hOneLeT5 hk
  have hEInvPow : ∀ k, k ≤ c → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk =>
    he.trans (inv_anti₀ (by positivity) (hTPowMono k hk))
  have hCubePowLe : ∀ x : ℝ, 1 ≤ x → ∀ k, 3 * k ≤ c → (x ^ 3) ^ k ≤ x ^ c := by
    intro x hx k hk
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have hBetaTCubePowLe : (g.β * sc.T ^ 3) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 := by
      rw [mul_pow]
      have : g.β ≤ g.β ^ 3 := le_self_pow₀ hOneLeBeta (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h1 c₁).trans (hCubePowLe _ hOneLeBetaT c₁ (by omega))
  have hTCubedLeG : sc.T ^ 3 ≤ sc.G := by
    have h1 : sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 :=
      pow_le_pow_left₀ hTPos4.le (by nlinarith) 3
    exact h1.trans ((pow_le_pow_right₀ hOneLeBetaT (by omega : 3 ≤ c)).trans hE.hundred_le_lam)
  have hELeInvT5 : sc.e ≤ (sc.T ^ 5)⁻¹ := hEInvPow 5 (by omega)
  set sc' := cubedScaling sc hTCubedLeG hELeInvT5 with hSwapAux
  have hT' : sc'.T = sc.T ^ 3 := rfl
  have hENewEq : sc'.e = sc.e * sc.T ^ 2 := rfl
  have hENewLe : ∀ k, 3 * k + 2 ≤ c → sc.e * sc.T ^ 2 ≤ ((sc.T ^ 3) ^ k)⁻¹ := by
    intro k hk
    have h1 := hEInvPow (3 * k + 2) (by omega)
    have h2 : (0 : ℝ) < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ (3 * k + 2))⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ((sc.T ^ 3) ^ k)⁻¹ := by
        rw [pow_add, ← pow_mul, mul_inv]
        field_simp
  have hNewParams : ScaleBounds7 c₁ sc' g := by
    refine ⟨⟨⟨?_, hInvBetaLeTau⟩, ?_, ?_, ?_, ?_, ?_, hlo, ?_, hY⟩, ?_, ?_, ?_⟩
    · exact hENewLe c₁ (by omega)
    · show (g.K : ℝ) ≤ sc.T ^ 3
      exact hK.trans (le_self_pow₀ hOneLeT5 (by norm_num))
    · show Real.exp (g.K * g.η) ≤ sc.T ^ 3
      exact hKEta.trans (le_self_pow₀ hOneLeT5 (by norm_num))
    · show (sc.T ^ 3) ^ c₁ ≤ g.β
      exact (hCubePowLe _ hOneLeT5 c₁ (by omega)).trans hTPowLeBeta
    · exact hBetaTCubePowLe.trans hBetaLeLo
    · exact hBetaTCubePowLe.trans hLoBound
    · show sc.ω.InDyadicRange ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ c₁)⁻¹
      intro P hP
      obtain ⟨h1, h2⟩ := hThin P hP
      refine ⟨h1, h2.trans ?_⟩
      have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
      have hi : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ 3) ^ c₁)⁻¹ :=
        inv_anti₀ (by positivity) (hCubePowLe _ hOneLeT5 c₁ (by omega))
      nlinarith
    · exact hBetaTCubePowLe.trans hE.hundred_le_lam
    · show sc.G ^ c₁ ≤ sc.ω.Λ
      have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith [sc.threshold_le_half]
      exact (pow_le_pow_right₀ hOneLeG (by omega : c₁ ≤ c)).trans hE.lambdaLe
    · obtain ⟨h1, h2, h3⟩ := hE.prime_power_scale_of_bounds
      refine ⟨?_, ?_, ?_⟩
      · show (10 : ℝ) ^ 5000 ≤ sc.T ^ 3
        exact h1.trans (le_self_pow₀ hOneLeT5 (by norm_num))
      · show (sc.n : ℝ) * Real.log sc.Y ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ)
        exact h2.trans (Real.rpow_le_rpow hTPos4.le (le_self_pow₀ hOneLeT5 (by norm_num)) (by norm_num))
      · show sc.e * sc.T ^ 2 ≤ (sc.T ^ 3) ^ (-20 : ℝ)
        rw [Real.rpow_neg (by positivity), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hENewLe 20 (by omega)
  have hNewSetup : FilterParameterBounds C₁ c₁ sc' g ε Θ r κ m N ϖ i₀ kl logTwoSteps := by
    refine { hSizeAux with cBound := ?_, baseLe2 := ?_, alphaSizeBound := ?_ }
    · exact le_trans (by exact_mod_cast hC) hSizeAux.cBound
    · show Θ ^ c₁ ≤ sc.T ^ 3
      have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hSizeAux.theta_ge_hundred]
      exact ((pow_le_pow_right₀ hOneLeTheta (by omega : c₁ ≤ c)).trans hSizeAux.baseLe2).trans (le_self_pow₀ hOneLeT5 (by norm_num))
    · show ((C₁ : ℝ) / ε) ^ r * (sc.T ^ 3) ^ c₁ ≤ N
      have hε := hSizeAux.ε_pos
      have h1 : ((C₁ : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le) r
      have h2 := hCubePowLe _ hOneLeT5 c₁ (by omega)
      exact le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) hSizeAux.alphaSizeBound
  have hQ' : ∀ i, radius9 * sc'.T ^ c₁ ≤ Q i := by
    intro i
    show radius9 * (sc.T ^ 3) ^ c₁ ≤ Q i
    rcases le_or_gt 0 radius9 with h0 | h0
    · exact (mul_le_mul_of_nonneg_left (hCubePowLe _ hOneLeT5 c₁ (by omega)) h0).trans (hQ i)
    · have : radius9 * (sc.T ^ 3) ^ c₁ < 0 := mul_neg_of_neg_of_pos h0 (by positivity)
      exact this.le.trans (Nat.cast_nonneg _)
  have hLogQLe : ∀ i, Real.log (Q i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    show Real.log (Q i) ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ) / 2
    have h := Real.rpow_le_rpow hTPos4.le (le_self_pow₀ hOneLeT5 (by norm_num) : sc.T ≤ sc.T ^ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith [hLogQ i]
  have hExistsLift : ∀ α : CoordIndex2 κ m, ∃ J' : w.VanishingWeights sc' (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α), J'.Y = (J α).Y := by
    intro α
    refine ZeroEstimates.Setup2.VanishingWeights.of_le_params w (J α) rfl rfl rfl rfl ?_ ?_ le_rfl le_rfl (J α).hat
    · show sc.T ≤ sc.T ^ 3
      exact le_self_pow₀ hOneLeT5 (by norm_num)
    · show sc.e ≤ sc.e * sc.T ^ 2
      exact le_mul_of_one_le_right sc.tPowInvPos.le (one_le_pow₀ hOneLeT5)
  choose J' hJ' using hExistsLift
  have hFamilyEq : (fun α => (J' α).toRationalApproximantFamily.toStructuralData) = (fun α => (J α).toRationalApproximantFamily.toStructuralData) :=
    funext fun α => gradedFamily_eq_of_eval_eq (J α) (J' α) (hJ' α)
  have key := hS w sc' g hNewParams ε Θ r κ m N ϖ i₀ kl logTwoSteps hNewSetup 𝓔 hinj radius9 hAbsBound hLogBound Q hQ' hLogQLe J' B X hBX
  rw [hFamilyEq, lowDigitSum_cubed_eq sc sc' hT'] at key
  rw [dist_comm]
  exact key

end ZetaTheory.Filter.WindowIndicatorFamilies
