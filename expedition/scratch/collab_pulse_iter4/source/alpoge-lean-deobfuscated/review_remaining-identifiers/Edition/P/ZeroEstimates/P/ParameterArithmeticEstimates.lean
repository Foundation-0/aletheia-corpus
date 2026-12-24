/- Reading edition
Collects elementary numeric inequalities among the exponents, thresholds and error terms
used in parameter selection, and assembles them into a transfer hypothesis package with
bounded automorphism-index cardinality.
-/

module
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.P.ProfileTransferCostAndHypotheses
public import P.ZeroEstimates.G.GoodPointScalingAndResidueExistence
public import P.ZeroEstimates.G.GaloisIntegerLiftBounds
public import P.ZeroEstimates.S.ScaledProfilesAndModularApproximations
public import P.ZeroEstimates.C.CenteredGenericFiberApproximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.SupportEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

namespace LevelBounds4

theorem scaled_bound_le {c c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) : (62 + (c' + 7)) * 90 ≤ c := by
  have h1 : 62 + (c' + 7) ≤ c' + 100 := by
    rw [Nat.add_comm 62 (c' + 7), Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) c'
  have h2 : (62 + (c' + 7)) * 90 ≤ (c' + 100) * 2000 := Nat.mul_le_mul h1 (by norm_num)
  exact h2.trans (by rw [Nat.mul_comm]; exact hc)

theorem mass_le_one {T β R₀ height4 : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (hOneLeBeta3 : 1 ≤ β) (hLevelLe2 : height4 + 2 ≤ T ^ 62)
    (hCardNe2 : 0 ≤ height4) (hSizePos2 : 0 ≤ R₀) (hBaseRUpper : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((height4 + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have hCLarge : (62 + (c' + 7)) * 90 ≤ c := scaled_bound_le hc
  have hSixLeC6 : 6 ≤ c' + 6 := Nat.le_add_left 6 c'
  have hcLeC6 : c' ≤ c' + 6 := Nat.le_add_right c' 6
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hOneLeBetaT : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  have hTLeBetaT : T ≤ β * T := le_mul_of_one_le_left hTPos4.le hOneLeBeta3
  have hPowMulEq : β ^ 6 * T ^ 6 = (β * T) ^ 6 := by ring
  have hBetaLePow6 : β ≤ β ^ 6 := le_self_pow₀ hOneLeBeta3 (by norm_num)
  have hBetaSqLe : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ hOneLeBeta3 (by norm_num)
  have hT6Pos : 0 < T ^ 6 := by positivity
  have hA : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [← hPowMulEq]
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hBetaSqLe hT6Pos.le
  have hR : R₀ ≤ 3 * (β * T) ^ 6 := by
    have : 3 * β * T ^ 6 ≤ 3 * (β * T) ^ 6 := by
      rw [← hPowMulEq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBetaLePow6 hT6Pos.le) (by norm_num)
    exact hBaseRUpper.trans this
  have hOneLePow6 : (1 : ℝ) ≤ (β * T) ^ 6 := one_le_pow₀ hOneLeBetaT
  have hBTLePow6 : β * T ≤ (β * T) ^ 6 := le_self_pow₀ hOneLeBetaT (by norm_num)
  have hPow6LePowC : (β * T) ^ 6 ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ hOneLeBetaT hSixLeC6
  have hpc : (β * T) ^ c' ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ hOneLeBetaT hcLeC6
  have hPowSucc2 : (β * T) ^ (c' + 7) = (β * T) ^ (c' + 6) * (β * T) := pow_succ _ _
  have hS : ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 ≤ (β * T) ^ (c' + 7) := by
    have hEightMulLe : 8 * (β * T) ^ (c' + 6) ≤ (β * T) ^ (c' + 6) * (β * T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hPowSucc2]; linarith
  have hS0 : 0 ≤ ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 := by positivity
  have hCountLe : height4 + 2 ≤ (β * T) ^ 62 := hLevelLe2.trans (pow_le_pow_left₀ hTPos4.le hTLeBetaT 62)
  have hProductLe : (height4 + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
      (β * T) ^ (62 + (c' + 7)) := by
    rw [pow_add]; exact mul_le_mul hCountLe hS hS0 (by positivity)
  calc _ ≤ ((β * T) ^ (62 + (c' + 7))) ^ 90 := pow_le_pow_left₀ (by positivity) hProductLe 90
    _ = (β * T) ^ ((62 + (c' + 7)) * 90) := (pow_mul _ _ _).symm
    _ ≤ (β * T) ^ c := pow_le_pow_right₀ hOneLeBetaT hCLarge

theorem parameter_upper_bound {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (hETLeOne : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hInvTLeOne : 1 / T ≤ 1 := by rw [div_le_one hTPos4]; exact hOneLeT5
  have heDivTLe : e / T ≤ 1 := (div_le_self he0.le hOneLeT5).trans (hETLeOne.trans hInvTLeOne)
  have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) heDivTLe (by norm_num)
  have h2 : e / T ≤ e := div_le_self he0.le hOneLeT5
  have h3 : (T ^ c)⁻¹ ≤ (T ^ 900)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hc)
  linarith

theorem eight_mul_le_half_of_le_T {T x : ℝ} (hT : 100 ≤ T) (hx : x ≤ T) : 8 * x * (T ^ 900)⁻¹ ≤ 1 / 2 := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hSixteenTLe : 16 * T ≤ T ^ 900 :=
    calc 16 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hTPos4.le
      _ = T ^ 2 := (_root_.sq T).symm
      _ ≤ T ^ 900 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hp0 : 0 < T ^ 900 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem add_two_le_T_pow_62 {T height4 : ℝ} (hT : 100 ≤ T) (hCountLeTPow : height4 ≤ T ^ 61) : height4 + 2 ≤ T ^ 62 := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have h1 : 100 * T ^ 61 ≤ T ^ 62 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : (1 : ℝ) ≤ T ^ 61 := one_le_pow₀ (by linarith)
  linarith

theorem lower_tail_factor_le_two_div_pow {T height4 : ℝ} (hT : 100 ≤ T) (hLevelLe2 : height4 + 2 ≤ T ^ 62) : (height4 + 2) * (T ^ 190)⁻¹ ≤ 1 / 2 := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hp0 : 0 < T ^ 190 := by positivity
  have hHundredLe : 100 ≤ T ^ 128 := hT.trans (le_self_pow₀ hOneLeT5 (by norm_num))
  have hsplit : T ^ 190 = T ^ 62 * T ^ 128 := by rw [← pow_add]
  have hPowLe40 : 2 * T ^ 62 ≤ T ^ 190 := by
    rw [hsplit]
    calc 2 * T ^ 62 ≤ T ^ 128 * T ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 62 * T ^ 128 := mul_comm _ _
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem log_one_add_abs_le_T_sq {T x : ℝ} (hT : 100 ≤ T) (hx : 1 + |x| ≤ T ^ 62) : Real.log (1 + |x|) ≤ T ^ 2 := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hpos : 0 < 1 + |x| := by positivity
  calc Real.log (1 + |x|) ≤ Real.log (T ^ 62) := Real.log_le_log hpos hx
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by have := Real.log_le_sub_one_of_pos hTPos4; linarith
    _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hTPos4.le
    _ = T ^ 2 := (_root_.sq T).symm

end LevelBounds4

open Classical in
theorem good_prime_data_and_card_bound {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hBalance6 : w.HasBalancedWitness c sc g)
    (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : LocalModels.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = transfer16.R₀) (hfin : ∀ v, w.isFiniteBasic (D.z v))
    (hD : ∀ v, w.integratedScore (D.z v) ≤ (g.β * sc.T) ^ c')
    (hCover18 : ∀ v, sc.ω.ForMostGoodPrimes (sc.T ^ 190)⁻¹ fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.conjugatesNearResidues P sc.n (sc.τ / 4) E transfer16.V →
        dist (w.reduce2 P (D.z v)) (w.toBase5.coneSum2 P sc.n transfer16.b
          (rowShear2 E (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    TransferHypotheses w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + transfer16.R₀) ((g.β * sc.T) ^ c') transfer16.j transfer16.τ transfer16.b k transfer16.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, hKEta, hTPowLeBeta, hBetaLeLo, hLatticeMul, -, -, -⟩ := hBalance6.1
  have hω : w.Support2 sc.ω := hBalance6.2.2.1.supported4
  have hDepthLe : w.supportedSet ^ 10 ≤ sc.T := hBalance6.2.2.2
  have hTwoLeC : 2 ≤ c := by omega
  have hSixtyTwoLeC : 62 ≤ c := by omega
  have hTwoHundredLeC : 200 ≤ c := by omega
  have hNineHundredLeC : 900 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have hBetaPos : 0 < g.β := g.betaPos
  have hOneLeBeta3 : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hTPowLeBeta
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  have hActivityPos : 0 < transfer16.betaScale2 := lt_of_lt_of_le hBetaPos transfer16.betaLower
  have hTPowLeK : sc.T ^ 60 ≤ k := hk ▸ Nat.le_ceil _
  have hCountLeTPow : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ hOneLeT5
    rw [hk]; linarith only [h1, h2, h3]
  have hThreeLeK : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ hOneLeT5 (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, hTPowLeK, hT]
    exact_mod_cast this
  have hCardNe2 : 0 < k := by omega
  have hLevelLe2 : (k : ℝ) + 2 ≤ sc.T ^ 62 := LevelBounds4.add_two_le_T_pow_62 hT hCountLeTPow
  have hTPowLeBetaTC : sc.T ^ 62 ≤ (g.β * sc.T) ^ c :=
    (pow_le_pow_left₀ hTPos4.le (le_mul_of_one_le_left hTPos4.le hOneLeBeta3) 62).trans (pow_le_pow_right₀ hOneLeBetaT hSixtyTwoLeC)
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    have : 2 * sc.T ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) hTPos4.le
    have h := mul_le_mul_of_nonneg_left this hBetaPos.le
    rw [_root_.sq]; linarith
  obtain ⟨-, -, -, -, -, hBaseRUpper, hFieldBound, -, -⟩ := ZeroEstimates.ApproximationBounds5.integer_step_scale_bounds (c := c) (k := k) (hi := 2 * g.β * sc.T)
    hTwoHundredLeC hT hTPowLeBeta hActivityPos.le transfer16.betaUpper sc.tPowInvPos he hhi hTPowLeK
  have hBetaExpLtLo : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt hOneLeBeta3 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hKEta hBetaPos.le
      _ < (g.β * sc.T) ^ c := lt_self_pow₀ h1 hc1
      _ ≤ sc.lo := hBetaLeLo
  have hFieldEst := ZeroEstimates.scaled_profile_decreasing_bounded_supp transfer16.toBoundedStep transfer16.nonneg6 transfer16.le_one (supportUpper := sc.lo) hActivityPos.le hOneLeBeta3 hBetaExpLtLo
  have hFieldEstOne := ZeroEstimates.scaled_profile_decreasing_bounded_supp transfer16.toBoundedStep transfer16.nonneg6 transfer16.le_one (supportUpper := g.β * sc.T + 1) (betaScale2 := 1) zero_le_one hOneLeBeta3
    (by have := mul_le_mul_of_nonneg_left hKEta hBetaPos.le; linarith)
  have hSupportLt : ∀ α m μ, transfer16.a α m μ ≠ 0 → μ < g.β * sc.T + 1 := by
    intro α m μ hNonzero
    refine (hFieldEstOne.2.2 α m μ ?_).2
    show (1 : ℝ).toNNReal * transfer16.a α m μ ≠ 0
    simpa using hNonzero
  have hDiffSupportLt : ∀ m μ, (transfer16.a (none, transfer16.τ) m μ : ℝ) - transfer16.a (some (.inr transfer16.j), transfer16.τ) m μ ≠ 0 →
      (0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ transfer16.betaScale2 * ((transfer16.a (none, transfer16.τ) m μ : ℝ) - transfer16.a (some (.inr transfer16.j), transfer16.τ) m μ) ∧
        transfer16.betaScale2 * ((transfer16.a (none, transfer16.τ) m μ : ℝ) - transfer16.a (some (.inr transfer16.j), transfer16.τ) m μ) ≤ μ := by
    intro m μ hNonzero
    obtain ⟨h1, h2⟩ := transfer16.scaledGapBounds m μ hNonzero
    have hμ : μ < g.β * sc.T + 1 := by
      by_cases ha : transfer16.a (none, transfer16.τ) m μ = 0
      · have hb : transfer16.a (some (.inr transfer16.j), transfer16.τ) m μ ≠ 0 := by
          intro hb; apply hNonzero; rw [ha, hb]; simp
        exact hSupportLt _ m μ hb
      · exact hSupportLt _ m μ ha
    have : 0 < g.β / sc.T ^ 2 := by positivity
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  have hsg := ZeroEstimates.scaled_profile_gap_bounds (n := sc.n) (i := ((none : Option (σ₀ ⊕ σ₁)), transfer16.τ))
    (j := (some (Sum.inr transfer16.j), transfer16.τ)) (scaleUpper := g.β * sc.T ^ 2) (lo := 0) (hi := 2 * g.β * sc.T) hActivityPos hhi
    hCardNe2 hFieldBound transfer16.int hDiffSupportLt
  have hIndexCardLeT : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
    have hg' : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [Fintype.card_eq_nat_card]; exact IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod, Nat.cast_mul, hg', ← hd, mul_comm]
    exact transfer16.card
  have hHundredLeBT2 : (100 : ℝ) ≤ g.β * sc.T ^ 2 := by
    have h1 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
    have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hOneLeBeta3
    linarith
  have hInjective : sc.ω.ForMostGoodPrimes (sc.T ^ 190)⁻¹ fun P => Function.Injective fun v => (cN v : ZMod P) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono _ (PrimeWeights2.for_most_good_primes_of_forall_mem _ fun P hP => ?_) (by positivity) fun _ _ h => h
    intro v v' hcNEq
    have hLoLeP : sc.lo ≤ (P : ℝ) := (sc.bounded2 P hP).1
    have hKLtP2 : (k : ℝ) + 2 < ((P : ℕ) : ℝ) := by
      have h1 : sc.T ^ 62 < (g.β * sc.T) ^ c + 1 := by linarith
      have : (k : ℝ) + 2 < sc.lo + 1 := by linarith
      have hPowLe40 : (k : ℝ) + 2 < sc.T ^ 62 + 1 := by linarith
      have hlo : sc.T ^ 62 ≤ sc.lo := hTPowLeBetaTC.trans hBetaLeLo
      have hKLeLo : (k : ℝ) + 2 ≤ sc.lo := hLevelLe2.trans hlo
      have hK2LtK3 : (k : ℝ) + 2 < (k : ℝ) + 3 := by linarith
      have hKAddThreeLe : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
        have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
        have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ hOneLeT5
        linarith
      linarith
    have hKLtPInt : (k : ℤ) + 2 < ((P : ℕ) : ℤ) := by exact_mod_cast hKLtP2
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcNEq
    have h0 : cN v' - cN v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      obtain ⟨a1, a2⟩ := hrange v
      obtain ⟨hLowerRange, hUpperRange⟩ := hrange v'
      rw [abs_lt]; constructor <;> omega
    exact hinj (by omega)
  have hLogBound : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := hrange v
    have hNegKLeCN : -((k : ℝ) + 2) ≤ (cN v : ℝ) := by exact_mod_cast h1
    have h2' : (cN v : ℝ) ≤ -1 := by exact_mod_cast h2
    have habs : |(cN v : ℝ)| ≤ k + 2 := by rw [abs_le]; constructor <;> linarith
    have hKAddThreeLe : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
      have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
      have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ hOneLeT5
      linarith
    exact LevelBounds4.log_one_add_abs_le_T_sq hT (by linarith)
  have hDepthLeT : w.supportedSet ≤ sc.T := by
    by_cases h : 1 ≤ w.supportedSet
    · exact (le_self_pow₀ h (by norm_num)).trans hDepthLe
    · push Not at h; linarith
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.bounded2 P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.depthBound2
  have hV : ∀ α, Loc (transfer16.V α) := by
    intro α
    cases α with
    | none => exact w.loc_galoisIntegerLift 1 (X := transfer16.X) (transfer16.exists_uniform_multiplier_of_lifts.1.comp Prod.fst)
    | some γ => exact w.loc_galoisIntegerLift 1 (transfer16.uniformBound2 γ).1
  have heq : ∀ τ', τ' ≠ transfer16.τ → transfer16.b (none, τ') = transfer16.b (some (.inr transfer16.j), τ') := by
    intro τ' h
    show (fun m μ => transfer16.betaScale2.toNNReal * transfer16.a (none, τ') m μ) =
      fun m μ => transfer16.betaScale2.toNNReal * transfer16.a (some (.inr transfer16.j), τ') m μ
    rw [transfer16.eq τ' h]
  have hRBound2 : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + transfer16.R₀ := by
    intro v
    rw [hR v]; have : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 := by positivity
    linarith
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)).trans (one_le_pow₀ hOneLeT5)) hBetaPos.le
  have hRLeR0 : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + transfer16.R₀ := by
    have := Nat.cast_nonneg (α := ℝ) transfer16.R₀; linarith
  have hτ : 0 ≤ sc.τ / 4 := by have := sc.tauPos; linarith
  have hFieldApply := LevelBounds4.parameter_upper_bound hT sc.tPowInvPos sc.power_bound he sc.tauBound2 hNineHundredLeC
  exact ⟨{
    hT := hT
    hn := hn
    hcard := transfer16.card
    hb := hFieldEst.1
    hScaleLarge := hHundredLeBT2
    hLowerBound17 := fun i m μ => (hFieldEst.2.1 i m μ).trans transfer16.betaUpper
    he₁ := he₁
    hScaledSqLeR := hRLeR0
    hsupp := hFieldEst.2.2
    hPrimeCondition3 := fun P hP => (sc.bounded2 P hP).1
    hint := hsg.1
    hk := hThreeLeK
    hEval13 := hsg.2.2
    heq := heq
    hV := hV
    hω := hω
    hExpNonneg3 := hDepthLeT
    hExistsApproximation := Setup2.exists_residue_conjugates_of_profile hTwoLeC hBalance6 hω transfer16
    hτ := hτ
    hTauLeErr := hFieldApply
    hCardErrLeHalf := LevelBounds4.eight_mul_le_half_of_le_T hT hIndexCardLeT
    hc := hinj
    hneg := hrange
    hLogBound28 := hLogBound
    hMostPrimes3 := hInjective
    hg := hg
    hR := hRBound2
    hfin := hfin
    hD := hD
    hCover18 := hCover18
    hε := LevelBounds4.lower_tail_factor_le_two_div_pow hT hLevelLe2
    hΛ := (LevelBounds4.mass_le_one hT hOneLeBeta3 hLevelLe2 (Nat.cast_nonneg k) (Nat.cast_nonneg transfer16.R₀) hBaseRUpper hc).trans hLatticeMul }, hIndexCardLeT⟩

end ZeroEstimates.Field.Quantitative2.SupportEstimates
