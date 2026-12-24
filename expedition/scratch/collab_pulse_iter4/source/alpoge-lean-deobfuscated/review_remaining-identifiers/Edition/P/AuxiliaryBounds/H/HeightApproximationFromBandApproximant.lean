/- Reading edition
Assuming band approximants exist, finds a constant c′ so that reductions at good primes
lie within β·T⁻¹⁹⁰ of scaled row-sheared cone points, under weight and size hypotheses.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.I.IndependentModularCoordinateExtension
public import P.AuxiliaryBounds.S.ScaledBoxSumCombination
public import P.AuxiliaryBounds.G.GaussianIntegerStepApproximation
public import P.ZeroEstimates.P.PolynomialScaleErrorEstimates
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.AuxiliaryBounds.H.HarmonicBalanceAndApproximationTransport
public import P.AuxiliaryBounds.D.DecreasingProfileListSums
public import P.AuxiliaryBounds.S.ShearUpdatesPreserveNondegeneracy
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem exists_height_approx_of_band_approximant (hH : BandApproximantExists) : ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScalingGridBounds c' sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, IsDecreasingProfile sc.n (a α)) → (∀ α, g.IsBandConstant (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (betaScale2 : ℝ), g.β ≤ betaScale2 → betaScale2 ≤ g.β * sc.T ^ 2 →
    ∀ (N : ℕ) [NeZero N] (Nodes Grid : Type) [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
      (X : SampleDomain → ZMod N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid), Uniform2 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (AlgNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (AlgNumbers β)] (U : ∀ β, SampleDomain → ZMod (AlgNumbers β)),
      (∀ β, Uniform2 (U β)) → (∀ a, determinedBy (U (.inl a)) T₀) → (∀ b, determinedBy (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ AlgNumbers β ∧ (AlgNumbers β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω β => E β ω) ∧
        ∀ β, prob (fun ω => E β ω ≠ project2 _ (lift2 (U β)) ω) ≤ sc.τ / 4) →
      (AlgNumbers (.inr j) : ℝ) * sc.T ^ c' ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, 0 ≤ v → v ≤ k + 2 →
    ∃ z : w.A.M.F, w.A.isFiniteBasic z ∧ IsIntegerStep z (⌈2 * betaScale2 * sc.T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.ForMostGoodPrimes (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
          Bounds5 (sc.τ / 4) E (fun α => α.elim (lift2 X) fun β => lift2 (U β)) →
          dist (w.A.restrictValue P z) (w.coneSum2 P sc.n (fun α m μ => betaScale2.toNNReal * a α m μ)
            (rowShear2 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, hHeightEstimate⟩ := hH 200
  refine ⟨3 * cH + 1000, by omega, ?_⟩
  intro w sc g hBalance σ₀ σ₁ _ _ _ _ j hcard a hst htRange hle betaScale2 hBetaSpec hBetaBound N _ Nodes Grid _ _ _ _ X T₀ T₁ hNondegXPair
    AlgNumbers _ U hU hInj29 hUnitNondegenerate hQb hPrimeWitness hMulPowLe2 hExpUpper k hk v hNz2 hRepr3
  have hWideScale : GridSizeBounds cH sc g sc.T := (ScalingGridBounds.mono (by omega) hBalance).2
  obtain ⟨⟨he, -⟩, -, -, hBalanceBound, hlo, hΛ, -, -, -⟩ := hBalance
  have hT := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTPowTwoHundredLeBeta : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hBalanceBound
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowTwoHundredLeBeta
  have hHundredLeBetaT : 100 ≤ g.β * sc.T := by nlinarith
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by linarith
  have hBetaNonneg : 0 ≤ betaScale2 := by linarith
  have hBetaToNNRealCoe : ((betaScale2.toNNReal : ℝ)) = betaScale2 := Real.coe_toNNReal _ hBetaNonneg
  have hOneLeBetaTPow : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1000) := one_le_pow₀ hOneLeBetaT
  have hThousandLeExponent : 1000 ≤ 3 * cH + 1000 := by omega
  have hN1 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
  have hOneLeOptionCardReal : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast hN1
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by norm_num))
  have hTauLeInvTPow : sc.τ ≤ (sc.T ^ 1000)⁻¹ := tau_le_inv_pow_1000 hT hThousandLeExponent sc.tPowInvPos he sc.tLe
  have hTauQuarterLeInvTPow : sc.τ / 4 ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := sc.eps_pos
    linarith
  have hPrimeLeY : ∀ P ∈ sc.ω.S, (P : ℝ) ≤ sc.Y := fun P hP => (sc.bounded2 P hP).2
  have hSevenLePrime : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.bounded2 P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1000) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hOneLeBetaT (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have hLargeXEstimate : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT (by omega : cH ≤ 3 * cH + 1000)) h.le
      linarith
  let V : SampleDomain → ℤ := fun ω => v * lift2 (U (.inr j)) ω
  let X' : SampleDomain → ZMod N := shift2 X V
  let q : Option (σ₀ ⊕ σ₁) → ℕ := fun α => α.elim N AlgNumbers
  have hq : ∀ α, NeZero (q α) := fun α => by
    cases α with
    | none => exact (inferInstance : NeZero N)
    | some β => exact (inferInstance : NeZero (AlgNumbers β))
  let Z : ∀ α, SampleDomain → ZMod (q α) := fun α =>
    Option.rec (motive := fun α => SampleDomain → ZMod (q α)) X' (fun β => U β) α
  obtain ⟨hNondegX, hNondegTPair, hXIndepTPair⟩ := (nondegenerate_pair_iff (E := X) (E' := pair2 T₀ T₁)).mp hNondegXPair
  have hVDetPair : determinedBy V (pair2 T₀ T₁) := fun ω ω' h => by
    have := hUnitNondegenerate j ω ω' (congrArg Prod.snd h)
    simp only [V, lift2, this]
  have hXIndepV : Indep X V := Indep.mono hXIndepTPair (fun _ _ h => h) hVDetPair
  have hX' : Uniform2 X' ∧ Indep X' (pair2 T₀ T₁) := by
    have hUDetPair : determinedBy (pair2 (pair2 T₀ T₁) (U (.inr j))) (pair2 T₀ T₁) :=
      fun ω ω' h => Prod.ext h (hUnitNondegenerate j ω ω' (congrArg Prod.snd h))
    have h1 : Indep X (pair2 (pair2 T₀ T₁) (U (.inr j))) := Indep.mono hXIndepTPair (fun _ _ h => h) hUDetPair
    have h2 := Indep.shearMatrix hNondegX h1 (fun z => Equiv.addRight (((v * ((z.2).val : ℤ) : ℤ)) : ZMod N))
    exact ⟨h2.1, Indep.mono h2.2 (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩
  have hZNondeg : ∀ α, Uniform2 (Z α) := fun α => by
    cases α with
    | none => exact hX'.1
    | some β => exact hU β
  have hCoeffLeN : (AlgNumbers (.inr j) : ℝ) ≤ N := by
    have : (AlgNumbers (.inr j) : ℝ) ≤ AlgNumbers (.inr j) * sc.T ^ (3 * cH + 1000) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)
    linarith
  have hQLower : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (q α : ℝ) := fun α => by
    cases α with
    | none => exact hLargeXEstimate _ (((hQb _).1).trans hCoeffLeN) (by positivity)
    | some β => exact hLargeXEstimate _ (hQb β).1 (by positivity)
  have hQLeExp : ∀ α, (q α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact hExpUpper
    | some β => exact (hQb β).2
  have J : ∀ α, w.RationalApproximantFamily sc.ω (q α) sc.n (a α) (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹
      (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun α =>
    Classical.choice (hHeightEstimate w sc g hWideScale (a α) (q α) (hst α) (htRange α) (hle α) (hQLower α) (hQLeExp α))
  have hGoodSpec := g.beta_pos
  obtain ⟨-, ⟨y, hyR, -, hYSpec⟩, -⟩ := w.shiftInvariant_boxSum_scaled (δ := (sc.T ^ 200)⁻¹) J hst Z hZNondeg (fun _ => 1)
    (fun _ => le_rfl) (N := Fintype.card (Option (σ₀ ⊕ σ₁))) le_rfl hN1 (one_le_pow₀ hOneLeT) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)) (by positivity) (by positivity)
    (degree_error_le_large_scale hT hOneLeBeta hOneLeOptionCardReal hcard (one_le_pow₀ hOneLeT) (beta_mul_pow_mul_cube_le_lambda hT hOneLeBeta hΛ))
  simp only [one_mul] at hYSpec
  have hSmulBound := Setup2.ConeSumApprox.smul w hst hYSpec betaScale2.toNNReal
  have hy1 := IsRat.smul w.additionLawsExistIff hyR betaScale2.toNNReal
  have hb : ∀ α, IsDecreasingProfile sc.n (fun m μ => betaScale2.toNNReal * a α m μ) := fun α => IsDecreasingProfile.smul (hst α) betaScale2.toNNReal
  have hLiftDetPair : ∀ β, determinedBy (lift2 (U β)) (pair2 T₀ T₁) := fun β ω ω' h => by
    cases β with
    | inl b =>
      have := hInj29 b ω ω' (congrArg Prod.fst h)
      simp only [lift2, this]
    | inr b =>
      have := hUnitNondegenerate b ω ω' (congrArg Prod.snd h)
      simp only [lift2, this]
  have hExistsE2 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun o α => E α o) ∧
      ∀ α, prob (fun o => E α o ≠ project2 _ (lift2 (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    intro P hP
    obtain ⟨E, hENondeg, hEApprox⟩ := hPrimeWitness P hP
    have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    have hPowLeY : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 (hPrimeLeY P hP) _
    have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hPowLeY
    have hm : (P : ℕ) ^ sc.n ≤ N := by
      have h1 : sc.Y ^ sc.n ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) := le_mul_of_one_le_right hYPowNonneg hOneLeBetaTPow
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ N := by linarith [(hQb (.inr j)).1]
      exact_mod_cast this
    obtain ⟨E', hShiftNondeg, hTailEval, hNormLeOne⟩ := exists_modular_extension_of_indep (Z := pair2 T₀ T₁) hNondegTPair.1 hm hX'.1 hX'.2
      (V := fun β => lift2 (U β)) hLiftDetPair hENondeg
    refine ⟨E', hShiftNondeg, fun α => ?_⟩
    cases α with
    | none =>
      exact hNormLeOne.trans ((prime_ratio_le_inv_pow_1000 hT hThousandLeExponent (by positivity) hPowLeY hOneLeBetaTPow (hQb (.inr j)).1 hMulPowLe2).trans hinv)
    | some β => exact (hTailEval β).trans ((hEApprox β).trans hTauQuarterLeInvTPow)
  have hAllE : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun o α => E α o) →
      norm2 (w.coneSum2 P sc.n (fun α m μ => betaScale2.toNNReal * a α m μ) E) ≤ betaScale2 * sc.T := by
    intro P hP E hE
    refine (w.norm_cone_sum_le P (hSevenLePrime P hP) hb (ϱ := betaScale2.toNNReal) (fun α μ _ => ?_) hE).trans ?_
    · exact mul_le_of_le_one_right (by positivity) (hle α 0 μ)
    · rw [hBetaToNNRealCoe]
      apply mul_le_mul_of_nonneg_left _ hBetaNonneg
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := hSevenLePrime P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have hLogPLe : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (hPrimeLeY P hP)
      have hLogPNonneg : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left hLogPLe (Nat.cast_nonneg _)) sc.depthBound2
      have key := mul_le_mul hcard hnl (mul_nonneg (Nat.cast_nonneg _) hLogPNonneg) hTPos.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self hTPos.le
  obtain ⟨hFormula, hNondegE2⟩ := size_mul_inv_pow_add_inv_pow_bound hT hcard
  obtain ⟨he1, hfin⟩ := combined_error_le_beta_inv_pow_190 hT (Nat.cast_nonneg _) hcard hTPowTwoHundredLeBeta hBetaBound
  obtain ⟨z, hZSpec, hIntegerStep, hDV, -, hzy⟩ := w.exists_integer_step_approx_of_rat (ζ := sc.T) hb hy1 hSmulBound (lt_of_le_of_lt hFormula hNondegE2) hExistsE2
    hAllE (le_trans hOneLeBeta hBetaSpec) hT hTPos.le le_rfl (by positivity) (by rw [hBetaToNNRealCoe]; exact mul_le_of_le_one_right hBetaNonneg he1)
  refine ⟨z, hZSpec, hIntegerStep, ?_, ?_⟩
  · refine hDV.trans (hy1.ht.trans ?_)
    rw [hBetaToNNRealCoe]
    refine le_trans (mul_le_mul_of_nonneg_left (log_cost_le_polynomial_bound hT hOneLeBeta hOneLeOptionCardReal hcard (one_le_pow₀ hOneLeT)) hBetaNonneg) ?_
    exact weighted_cost_le_beta_mul_T_pow hT hOneLeBeta hBetaNonneg hBetaBound
  ·
    have hVBound : ∀ o, |((V o : ℤ) : ℝ)| ≤ ((k : ℝ) + 2) * AlgNumbers (.inr j) := fun o => by
      have h1 : ((U (.inr j) o).val : ℝ) ≤ AlgNumbers (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have hv' : (v : ℝ) ≤ k + 2 := by exact_mod_cast hRepr3
      have hVNonneg : (0 : ℝ) ≤ v := by exact_mod_cast hNz2
      have h0 : (0 : ℝ) ≤ v * ((U (.inr j) o).val : ℝ) := mul_nonneg hVNonneg (Nat.cast_nonneg _)
      simp only [V, lift2]
      push_cast
      rw [abs_of_nonneg h0]
      exact mul_le_mul hv' h1 (Nat.cast_nonneg _) (by positivity)
    have hw := shift_wraparound_prob_le hNondegX hXIndepV hVBound
    have hw' := scaled_ratio_le_three_inv_pow_939 hT hThousandLeExponent hk (by exact_mod_cast (NeZero.pos (AlgNumbers (.inr j)))) hMulPowLe2
    have hsum := tau_half_add_error_le_inv_pow_804 hT sc.eps_pos.le hTauLeInvTPow (le_trans hw hw')
    refine PrimeWeights2.ForMostGoodPrimes.mono _ hSmulBound hFormula (fun P _ hQ E hE => ?_)
    let E'' := rowShear2 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n))
    have hNondegE : Uniform2 (fun o α => E'' α o) := by
      have h := AuxiliaryTheory.GrowthScaleModels.SignedDigits.nondegenerate_update_unimodular hE.1 (α := none) (γ := some (.inr j)) (by simp) isUnit_one
        (v : ZMod ((P : ℕ) ^ sc.n))
      have e : E'' = Function.update E none
          (fun o => 1 * E none o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (some (.inr j)) o) := by
        simp only [E'', rowShear2, one_mul]
      rw [e]
      exact h
    have hELocal2 : ∀ α, prob (fun o => E'' α o ≠ project2 _ (lift2 (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
      intro α
      cases α with
      | none =>
        have s2 := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or
          (A := fun o => E (some (.inr j)) o ≠ project2 _ (lift2 (U (.inr j))) o ∨ lift2 X' o ≠ lift2 X o + V o)
          (B := fun o => E (some (.inr j)) o ≠ project2 _ (lift2 (U (.inr j))) o)
          (C := fun o => lift2 X' o ≠ lift2 X o + V o) (fun o h1 h2 h3 => h3.elim h1 h2)
        have s1 := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or
          (A := fun o => E'' none o ≠ project2 _ (lift2 X') o)
          (B := fun o => E none o ≠ project2 _ (lift2 X) o)
          (C := fun o => E (some (.inr j)) o ≠ project2 _ (lift2 (U (.inr j))) o ∨ lift2 X' o ≠ lift2 X o + V o)
          (fun o hB hC hA => by
            push Not at hB hC
            apply hA
            simp only [E'', rowShear2, Function.update_self, project2] at hB hC ⊢
            rw [hB, hC.1, hC.2]
            simp only [V]
            push_cast
            ring)
        have hENoneLocal : prob (fun o => E none o ≠ project2 _ (lift2 X) o) ≤ sc.τ / 4 := hE.2 none
        have hEJLocal : prob (fun o => E (some (.inr j)) o ≠ project2 _ (lift2 (U (.inr j))) o) ≤ sc.τ / 4 := hE.2 (some (.inr j))
        show prob (fun o => E'' none o ≠ project2 _ (lift2 X') o) ≤ _
        exact le_trans s1 (le_trans (add_le_add hENoneLocal (le_trans s2 (add_le_add hEJLocal le_rfl))) hsum)
      | some β =>
        have e : E'' (some β) = E (some β) := by
          simp only [E'', rowShear2]
          exact Function.update_of_ne (Option.some_ne_none β) _ _
        show prob (fun o => E'' (some β) o ≠ project2 _ (lift2 (U β)) o) ≤ _
        rw [e]
        exact (hE.2 (some β)).trans hTauQuarterLeInvTPow
    have hd := hQ E'' hNondegE hELocal2
    have hz' := hzy
    rw [hBetaToNNRealCoe] at hd hz'
    calc dist (w.A.restrictValue P z) (w.coneSum2 P sc.n (fun α m μ => betaScale2.toNNReal * a α m μ) E'')
        ≤ dist (w.A.restrictValue P z) (w.A.restrictValue P (betaScale2.toNNReal • y)) +
          dist (w.A.restrictValue P (betaScale2.toNNReal • y)) (w.coneSum2 P sc.n (fun α m μ => betaScale2.toNNReal * a α m μ) E'') :=
          dist_triangle _ _ _
      _ ≤ dist z (betaScale2.toNNReal • y) + betaScale2 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (sc.T ^ 200)⁻¹ +
          (sc.T ^ 200)⁻¹) := add_le_add (lipschitz_reduce P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end ZeroEstimates
