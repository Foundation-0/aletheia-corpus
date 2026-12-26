/- Reading edition
Constructs rescaled chain data and rational approximant families for truncated tower
profiles under prime power bounds, with Gram lower bounds and a compatible terminal
approximant.
-/

module
public import P.AuxiliaryBounds.L.LevelDataSymmetricStability
public import P.AuxiliaryBounds.H.HarmonicBalanceRescaling
public import P.AuxiliaryBounds.B.BandApproximantExistence
public import P.ZeroEstimates.P.PrimePowerExponentSplittingBounds
public import P.ZeroEstimates.L.LevelDataExistence
public import P.AuxiliaryBounds.V.VanishingWeightGramBounds
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
public import P.AuxiliaryBounds.I.InfiniteDepthScalingBounds
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone


set_option maxHeartbeats 800000 in
theorem exists_tower_approximation_chain (hH : BandApproximantExists) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScalingGridBounds c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : TowerConstants2 g Lp), t.n ≤ sc.n → 0 < t.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) → ∀ k : ℕ,
    sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k → ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∃ (sc' : InfiniteDepthScaling) (L : LevelData) (G₀ e₀ ε₀ κ : ℝ)
      (shiftedFamily4 : ∀ r k, w.RationalApproximantFamily sc'.ω (L.stepModulus k) sc'.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc'.τ ε₀)
      (stepFamily2 : ∀ r k, w.RationalApproximantFamily sc'.ω (L.M k) sc'.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc'.τ ε₀),
      L.AdmissibleScale c₁ sc' g t G₀ e₀ ε₀ ∧ L.q₀ = q₀ ∧ L.n = t.n ∧ 2 * L.b * L.n + L.b₀ = k ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (L.N : ℝ) ∧ (L.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (L.n : ℝ) * κ * sc.T ≤ 1 ∧ 40 * sc'.e * √sc'.T ≤ 1 / (2 * sc.T) ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * sc'.Y ^ sc'.n ≤ sc'.τ * (L.M 0 : ℝ) ∧
      (∀ r k (X : SampleDomain → ZMod (L.stepModulus k)), Uniform2 X → norm2 ((shiftedFamily4 r k).Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : SampleDomain → Γ), Loc Z → H Z ≤ sc.T → ∀ r k (X : SampleDomain → ZMod (L.M k)), Uniform2 X →
        -κ ≤ pairing2 (partitionValue w.A.toEquivariantModel Z) ((stepFamily2 r k).Y X)) ∧
      ∃ J' : w.VanishingWeights sc' (L.M 0) (t.trunc L.n).toBoundedStep, J'.Y = (stepFamily2 L.n 0).Y := by
  obtain ⟨cH, hF⟩ := exists_vanishing_weights_wide hH
  obtain ⟨C, hC⟩ : ∃ C, C = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * C + 5 := ⟨_, rfl⟩
  obtain ⟨aH, haHEq⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = aH + c₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = aH + a + 25 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (C₂ + d + aH + 2 * a + C + 5) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hCLower : 200 * (C₂ + 5) ≤ c := by omega
  intro w sc g hR q₀ hq₀ Lp t htnLeN htProp htSpec k hkBound hQPowLeExp
  obtain ⟨⟨he, hInvBetaLeTau⟩, hK, hKEta, hTPowLeBeta, hlo, hΛ, hScaleBound, hThin, hYAux⟩ := hR
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  obtain ⟨hTPowFirst, hTPowAux, hTFifth, hTCube⟩ := ScalingConsequences.power_bounds_of_hundred_le hHundredLeT
  have hTPos : 0 < sc.T := by linarith
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hBetaPos : 0 < g.β := by linarith
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by nlinarith
  have hTPowLeBetaOfLe : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ hOneLeT hm).trans hTPowLeBeta
  have hBetaTPowMono : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ hOneLeBetaT hm
  have hScBounds := ScalingConsequences.lo_le_Y_and_seven_le_Y sc
  have hOneLeY : 1 ≤ sc.Y := by linarith [hScBounds.2]
  have hnLeT : (sc.n : ℝ) ≤ sc.T := ScalingConsequences.n_le_T2 sc
  have htnLeT : (t.n : ℝ) ≤ sc.T := (Nat.cast_le.2 htnLeN).trans hnLeT
  have hTLeTPowA : sc.T ≤ sc.T ^ a := le_self_pow₀ hOneLeT (by omega)
  have hTLePowTwenty : sc.T ≤ sc.T ^ 20 := le_self_pow₀ hOneLeT (by norm_num)
  have hOneLeQ : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hTSqLeTPowTwenty : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ hOneLeT (by norm_num)
  obtain ⟨b, b₀, b₁, hb1, hb₁, hb₀, hbOrder, hk, hu, hCompat, hExistsE, hTransfer, hsize⟩ :=
    exists_prime_power_exponent_split C₂ q₀ (n := t.n) (n₁ := sc.n) (k := k) (T := sc.T ^ 20) (τ := g.β⁻¹) (Y := sc.Y)
      (β := g.β) htnLeN (by linarith) (hq₀.trans hTLePowTwenty) (by positivity) (inv_le_one_of_one_le₀ hOneLeBeta) hOneLeBeta le_rfl hOneLeY
      (by
        have h1 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := ScalingConsequences.defect_eq_sum_eta hOneLeBeta hTPos.le (by norm_num)
        have h2 : 20 * (10 * (C₂ + 5) * (t.n + 1)) ≤ c * (sc.n + 1) := by
          have := Nat.mul_le_mul hCLower (Nat.succ_le_succ htnLeN)
          linarith
        refine le_trans ?_ hkBound
        gcongr sc.Y ^ sc.n * ?_
        calc (g.β * sc.T ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1))
            ≤ ((g.β * sc.T) ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1)) := by gcongr
          _ = (g.β * sc.T) ^ (20 * (10 * (C₂ + 5) * (t.n + 1))) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := pow_le_pow_right₀ hOneLeBetaT h2)
      (by
        rw [show 2 * k * (sc.n + 2) = k * (2 * (sc.n + 2)) by ring, pow_mul]
        calc (((q₀ : ℕ) : ℝ) ^ k) ^ (2 * (sc.n + 2)) ≤ (Real.exp sc.T) ^ (2 * (sc.n + 2)) := by gcongr
          _ = Real.exp (((2 * (sc.n + 2) : ℕ) : ℝ) * sc.T) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (sc.T ^ 20) := by
            refine Real.exp_le_exp.2 ?_
            push_cast
            have h3 : 2 * ((sc.n : ℝ) + 2) ≤ 3 * sc.T := by linarith
            calc 2 * ((sc.n : ℝ) + 2) * sc.T ≤ 3 * sc.T * sc.T := mul_le_mul_of_nonneg_right h3 hTPos.le
              _ = 3 * sc.T ^ 2 := by ring
              _ ≤ sc.T ^ 20 := by nlinarith [sq_nonneg sc.T])
  obtain ⟨L, hLLower, hLUpper, hLBound, hLSize, hLogN, hLSpec, -⟩ := LevelData.exists_nondegenerate_indep q₀ b b₀ b₁ t.n ⌈sc.T ^ 8⌉₊ hb1 hb₁
    hb₀ hbOrder (fun _ : SampleDomain => ()) (FiniteProbability.loc_const ())
  have hqm : ∀ m m' : ℕ, m ≤ m' → ((q₀ : ℕ) : ℝ) ^ m ≤ ((q₀ : ℕ) : ℝ) ^ m' := fun m m' h =>
    pow_le_pow_right₀ hOneLeQ h
  have hBoundLeQPow : ∀ m, b₁ ≤ m → sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((q₀ : ℕ) : ℝ) ^ m := by
    intro m hm
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ hOneLeBeta (by omega)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ C₂ := by
      have h3 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le hOneLeBeta (hOneLeT.trans hTLePowTwenty)
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, haHEq]
        _ ≤ (g.β * sc.T ^ 20) ^ C₂ := pow_le_pow_right₀ h3 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ C₂ := by gcongr
      _ ≤ ((q₀ : ℕ) : ℝ) ^ b₁ := hTransfer
      _ ≤ ((q₀ : ℕ) : ℝ) ^ m := hqm _ _ hm
  have hQPowLeExpT : ∀ m, m ≤ k → ((q₀ : ℕ) : ℝ) ^ m ≤ Real.exp sc.T := fun m hm => (hqm _ _ hm).trans hQPowLeExp
  have hbOneLeBZero : b₁ ≤ b₀ := by omega
  have hLModBounds : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.stepModulus j : ℕ) : ℝ) ∧
      ((L.stepModulus j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [LevelData.stepModulus, Nat.cast_pow, hLLower, hLUpper, hLBound, hLogN]
    refine ⟨hBoundLeQPow _ (by omega), hQPowLeExpT _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j - 1) ≤ 2 * b * (t.n - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : b + 2 * b * (t.n - 1) ≤ 2 * b * t.n := by
      obtain ⟨m, hm⟩ : ∃ m, t.n = m + 1 := ⟨t.n - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring_nf
      omega
    omega
  have hM : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.M j : ℕ) : ℝ) ∧
      ((L.M j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [LevelData.M, Nat.cast_pow, hLLower, hLUpper, hLBound, hLogN]
    refine ⟨hBoundLeQPow _ (by omega), hQPowLeExpT _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j) ≤ 2 * b * t.n := Nat.mul_le_mul_left _ (by omega)
    omega
  have hLMZeroEq : ((L.M 0 : ℕ) : ℝ) = ((q₀ : ℕ) : ℝ) ^ k := by
    simp only [LevelData.M, Nat.cast_pow, hLLower, hLUpper, hLBound, hLogN, Nat.sub_zero, hk]
  have hTFifthLeTPowA : sc.T ^ 5 ≤ sc.T ^ a := pow_le_pow_right₀ hOneLeT (by omega)
  have hn1 : (t.n : ℝ) + 1 ≤ 2 * sc.T := by linarith
  have hInvTPowALe : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))
  have hTenYPowLe : 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * ((L.M 0 : ℕ) : ℝ) := by
    rw [hLMZeroEq, ← div_eq_inv_mul, le_div_iff₀ hBetaPos]
    have h1 : 10 * g.β ≤ g.β * sc.T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hBetaPos.le
    have h2 : c * (sc.n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) := by gcongr
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) := by gcongr; exact le_self_pow₀ hOneLeBetaT h2
      _ ≤ ((q₀ : ℕ) : ℝ) ^ k := hkBound
  have hBetaTPowALe : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := ScalingConsequences.defect_eq_sum_eta hOneLeBeta hTPos.le (by omega)
  have hOneLeBetaTPowA : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le hOneLeBeta (hOneLeT.trans hTLeTPowA)
  have hBetaTPowSuccLe : (g.β * sc.T ^ a) ^ (cH + 1) ≤ (g.β * sc.T) ^ (aH + a) := by
    calc (g.β * sc.T ^ a) ^ (cH + 1) ≤ ((g.β * sc.T) ^ a) ^ (cH + 1) := by gcongr
      _ = (g.β * sc.T) ^ (aH + a) := by rw [← pow_mul, haHEq]; ring_nf
  have hBetaTPowMulLe : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + 2 * a) := by
    have h1 := hBetaTPowSuccLe
    have h2 : sc.T ^ a ≤ (g.β * sc.T) ^ a := by
      gcongr; exact le_mul_of_one_le_left hTPos.le hOneLeBeta
    calc (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + a) * (g.β * sc.T) ^ a := by
          gcongr
      _ = (g.β * sc.T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  have hTLeBetaTPow : sc.T ≤ (g.β * sc.T ^ a) ^ (cH + 1) :=
    (hTLeTPowA.trans (le_mul_of_one_le_left (by positivity) hOneLeBeta)).trans (le_self_pow₀ hOneLeBetaTPowA (by omega))
  have hInvTPowALeInvT : (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ hTPos hTLeTPowA
  have hInvBetaLeRatioPow : g.β⁻¹ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (hTPowLeBetaOfLe _ (by omega))
  have hRatioPowLeLambda : ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a) ^ 20 ≤ ((g.β * sc.T) ^ (aH + 2 * a)) ^ 20 := by
          gcongr
      _ = (g.β * sc.T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ c := hBetaTPowMono _ (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let scH : InfiniteDepthScaling := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.bounded2, sc.one_le_n, sc.depthBound2, sc.hundred_le_T, hTLeBetaTPow, by positivity, hInvTPowALeInvT, by positivity, hInvBetaLeRatioPow, hRatioPowLeLambda⟩
  have hTPowTwentyPos : 0 < sc.T ^ 20 := by positivity
  have hTPowTwentyLe : sc.T ^ 20 ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ hOneLeT (by omega)
  have hTPowTwentyLeMax : sc.T ^ 20 ≤ max sc.G ((g.β * sc.T) ^ d) := by
    refine le_max_of_le_right ?_
    calc sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by gcongr; exact le_mul_of_one_le_left hTPos.le hOneLeBeta
      _ ≤ (g.β * sc.T) ^ d := pow_le_pow_right₀ hOneLeBetaT (by omega)
  have hInvTPowCLe : (sc.T ^ (20 * C))⁻¹ ≤ 1 / sc.T ^ 20 := by
    rw [one_div]; exact inv_anti₀ hTPowTwentyPos hTPowTwentyLe
  have hInvBetaLePowFour : g.β⁻¹ ≤ ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 := by
    have h : ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 = (sc.T ^ (4 * (20 * C + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (hTPowLeBetaOfLe _ (by omega))
  have hee : sc.e ≤ (sc.T ^ (20 * C))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  have hMaxRatioLeLambda : (max sc.G ((g.β * sc.T) ^ d) / (sc.T ^ (20 * C))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ d) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : sc.T ^ (20 * C) ≤ (g.β * sc.T) ^ (20 * C) := by gcongr; exact le_mul_of_one_le_left hTPos.le hOneLeBeta
      calc ((g.β * sc.T) ^ d * sc.T ^ (20 * C)) ^ 20 ≤ ((g.β * sc.T) ^ d * (g.β * sc.T) ^ (20 * C)) ^ 20 := by
            gcongr
        _ = (g.β * sc.T) ^ (20 * (d + 20 * C)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c := hBetaTPowMono _ (by omega)
        _ ≤ sc.ω.Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ sc.card_le2
      have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hGNonneg sc.tPowInvPos hee) 20
  let sc' : InfiniteDepthScaling := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * C))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ d), sc.lo,
    sc.Y, sc.bounded2, sc.one_le_n, sc.depthBound2.trans hTLePowTwenty, sc.hundred_le_T.trans hTLePowTwenty, hTPowTwentyLeMax, by positivity, hInvTPowCLe, by positivity,
    hInvBetaLePowFour, hMaxRatioLeLambda⟩
  have hTPowAChLeTC : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← haHEq]; exact pow_le_pow_right₀ hOneLeT (by omega)
  have hScHValid : GridSizeBounds cH scH g (sc.T ^ a) := by
    have hBetaTPowChLe : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, haHEq]
        _ ≤ (g.β * sc.T) ^ c := hBetaTPowMono _ (by omega)
    exact ⟨hK.trans hTLeTPowA, hKEta.trans hTLeTPowA, hTPowAChLeTC.trans hTPowLeBeta, hBetaTPowChLe.trans hlo, hBetaTPowChLe.trans hΛ, hScaleBound,
      ScalingConsequences.mul_pow_le_pow_mul hThin (inv_anti₀ (by positivity) hTPowAChLeTC), hYAux⟩
  have hModBound : ∀ (q : ℕ) [NeZero q] (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.VanishingWeights scH q (t.trunc r).toBoundedStep) := by
    intro q _ r h1 h2
    refine hF w scH g (sc.T ^ a) hTLeTPowA le_rfl hScHValid (pow_le_pow_right₀ hOneLeBetaTPowA (by omega))
      (inv_anti₀ (by positivity) (hTPowAChLeTC.trans hTPowLeBeta)) le_rfl _ q ?_ (RectangleRepresentation.toBoundedStep_adapted _)
      (RectangleRepresentation.toBoundedStep_le_one _) h1 h2
    refine RectangleRepresentation.toBoundedStep_isBounded _ fun i => ?_
    show min (t.hConstants2 i) r - min (t.hConstants2 (i + Lp)) r ≤ sc.n
    have h3 := t.anti (Nat.zero_le i)
    have h4 : t.hConstants2 0 = t.n := rfl
    omega
  let shiftedFamily4 : ∀ r j, w.RationalApproximantFamily sc'.ω (L.stepModulus j) sc'.n (t.trunc r).toBoundedStep ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (hModBound (L.stepModulus j) r (hLModBounds j).1 (hLModBounds j).2)).toRationalApproximantFamily
  let stepFamily2 : ∀ r j, w.RationalApproximantFamily sc'.ω (L.M j) sc'.n (t.trunc r).toBoundedStep ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (hModBound (L.M j) r (hM j).1 (hM j).2)).toRationalApproximantFamily
  have hBetaTPowLeMax : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ d) :=
    le_max_of_le_right (hBetaTPowSuccLe.trans (pow_le_pow_right₀ hOneLeBetaT (by omega)))
  have hLPrime : L.AdmissibleScale c₁ sc' g t ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ := by
    have hTPowTwentyCOneLe : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeT (by omega)
    have hBetaTPowTwentyLe : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
            gcongr; exact ScalingConsequences.defect_eq_sum_eta hOneLeBeta hTPos.le (by norm_num)
        _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
        _ ≤ (g.β * sc.T) ^ c := hBetaTPowMono _ (by omega)
    have hOneLeTPowTwenty : 1 ≤ sc.T ^ 20 := hOneLeT.trans hTLePowTwenty
    refine
      { compat13 := ⟨⟨?_, le_rfl⟩, hK.trans hTLePowTwenty, hKEta.trans hTLePowTwenty, hTPowTwentyCOneLe.trans hTPowLeBeta, hBetaTPowTwentyLe.trans hlo, hBetaTPowTwentyLe.trans hΛ,
          hScaleBound, ScalingConsequences.mul_pow_le_pow_mul hThin (inv_anti₀ (by positivity) hTPowTwentyCOneLe), hYAux⟩
        hLogQBound5 := by rw [hLLower]; exact hq₀.trans hTLePowTwenty
        n_eq := hLogN.symm
        dimLe2 := by rw [hLogN]; exact htnLeN
        card_le := by show (L.n : ℝ) + 2 ≤ sc.T ^ 20; rw [hLogN]; linarith
        parameter_bounds := by
          show Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T ^ 20)
          rw [hLLower]
          refine htSpec.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have := one_div_le_one_div_of_le hTPos hTLePowTwenty
          linarith
        hPowerLower5 := by
          show (sc.T ^ 20) ^ c₁ ≤ (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ)
          rw [Nat.cast_pow, hLLower, hLUpper]
          exact (pow_le_pow_right₀ hOneLeTPowTwenty (by omega)).trans hu
        hScaleLe23 := by
          show 8 * ((L.n : ℝ) + 1) / (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ) ≤ g.β⁻¹
          rw [Nat.cast_pow, hLLower, hLUpper, hLogN]
          exact hCompat
        hPrimeLift2 := by
          intro P hP
          show 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ g.β⁻¹ / 8
          rw [hLLower, hLSize, hLogN, div_le_iff₀ (by positivity)]
          have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
            pow_le_pow_left₀ (by positivity) (sc.bounded2 P hP).2 _
          have h1 : 4 * ((t.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n ≤ 4 * ((t.n : ℝ) + 1) * sc.Y ^ sc.n :=
            mul_le_mul_of_nonneg_left hPPowLeYPow (by positivity)
          linarith
        hScaleLeModulusPow := by
          show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
          rw [hLLower, hLSize]
          refine le_trans ?_ hTransfer
          gcongr
          · exact one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeTPowTwenty
          · omega
        size_le := by
          show ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T ^ 20
          rw [hLogN, hLUpper, hLBound, hLSize, hLLower]
          exact hsize
        hEPos3 := by positivity
        share := by
          show ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ + (sc.T ^ (20 * C))⁻¹ / 2 ≤ 1 / 10
          rw [hLogN]
          have h1 : ((t.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ 1 / 20 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            linarith
          have h2 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / 10 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) (by linarith)
          linarith
        hErrLe8 := by
          show 60 * ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹
          rw [hLogN, ha, pow_add, mul_inv]
          have h1 : 60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            linarith
          calc 60 * ((t.n : ℝ) + 1) * ((sc.T ^ (20 * C))⁻¹ * (sc.T ^ 5)⁻¹)
              = (sc.T ^ (20 * C))⁻¹ * (60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹) := by ring
            _ ≤ (sc.T ^ (20 * C))⁻¹ * 1 := by gcongr
            _ = (sc.T ^ (20 * C))⁻¹ := mul_one _
        hOneLeG6 := one_le_pow₀ hOneLeBetaTPowA
        hLogRatioLe5 := by
          show Real.log ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ≤ sc.T ^ 20
          rw [div_inv_eq_mul]
          have h1 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ sc.Y :=
            hBetaTPowMulLe.trans ((hBetaTPowMono _ (by omega)).trans (hlo.trans hScBounds.1))
          have h2 := Real.log_le_log (by positivity) h1
          have h3 : 0 ≤ Real.log sc.Y := Real.log_nonneg hOneLeY
          have h4 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
          have h5 : Real.log sc.Y ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_left h3 h4
          linarith [sc.depthBound2]
        hGLarge := by
          show 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1) ≤
            max sc.G ((g.β * sc.T) ^ d)
          rw [hLogN]
          refine le_max_of_le_right ?_
          have h1 : 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 ≤ sc.T ^ 5 := by
            have h2 : ((t.n : ℝ) + 1) ^ 2 ≤ 4 * sc.T ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hn1 2
              linarith [show (2 * sc.T) ^ 2 = 4 * sc.T ^ 2 by ring]
            have h3 : 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 5 := by
              have h4 : 10 ^ 6 ≤ sc.T ^ 3 := by
                calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
                  _ ≤ sc.T ^ 3 := by gcongr
              calc 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr; linarith
                _ = sc.T ^ 5 := by ring
            linarith
          have h5 : sc.T ^ 5 * sc.T ^ 20 ≤ (g.β * sc.T) ^ 25 := by
            rw [← pow_add]; gcongr; exact le_mul_of_one_le_left hTPos.le hOneLeBeta
          calc 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1)
              ≤ sc.T ^ 5 * sc.T ^ 20 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ ≤ (g.β * sc.T) ^ 25 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ = (g.β * sc.T) ^ d := by rw [← pow_add, hd]; ring_nf }
    show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))
  have hOneLeTPowEight : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ hOneLeT
  have hsq : √(sc.T ^ 20) = sc.T ^ 10 := by
    rw [show sc.T ^ 20 = (sc.T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  refine ⟨sc', L, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, shiftedFamily4, stepFamily2,
    hLPrime, hLLower, hLogN, by rw [hLUpper, hLogN, hLBound]; exact hk, rfl, ?_, ?_, hTPowLeBetaOfLe 20 (by omega), ?_, by positivity, ?_, ?_,
    rfl, rfl, rfl, rfl, hTLePowTwenty, hee, le_max_left _ _, hInvBetaLeTau, hTenYPowLe, ?_, ?_, ?_⟩
  · rw [hLSpec]; exact Nat.le_ceil _
  · rw [hLSpec]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    linarith
  · show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ 2)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))
  · rw [hLogN]
    have h1 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ sc.T ^ a := by
      have h2 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ 1600 * sc.T * sc.T ^ 2 := by gcongr
      have h3 : 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 5 := by
        have h4 := hTPowAux
        calc 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr
          _ = sc.T ^ 5 := by ring
      linarith
    calc 16 * (t.n : ℝ) * (100 * (sc.T ^ a)⁻¹ * sc.T) * sc.T = (1600 * (t.n : ℝ) * sc.T ^ 2) * (sc.T ^ a)⁻¹ := by
          ring
      _ ≤ sc.T ^ a * (sc.T ^ a)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · show 40 * (sc.T ^ (20 * C))⁻¹ * √(sc.T ^ 20) ≤ 1 / (2 * sc.T)
    rw [hsq, le_div_iff₀ (by positivity)]
    have h1 : 80 * sc.T ^ 11 ≤ sc.T ^ (20 * C) := by
      calc 80 * sc.T ^ 11 ≤ sc.T * sc.T ^ 11 := by gcongr; linarith
        _ = sc.T ^ 12 := by ring
        _ ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ hOneLeT (by omega)
    calc 40 * (sc.T ^ (20 * C))⁻¹ * sc.T ^ 10 * (2 * sc.T) = (80 * sc.T ^ 11) * (sc.T ^ (20 * C))⁻¹ := by ring
      _ ≤ sc.T ^ (20 * C) * (sc.T ^ (20 * C))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · intro r j X hX
    exact Setup2.VanishingWeights.norm_le_of_boundedBy w _ hX
  · intro Γ Z hZSpec hH r j X hX
    rw [inner_comm]
    exact Setup2.VanishingWeights.gram_partition_lower_bound w (Classical.choice (hModBound (L.M j) r (hM j).1 (hM j).2)) hX hZSpec hH
  · exact Setup2.VanishingWeights.of_le_params w (sc' := sc')
      (Classical.choice (hModBound (L.M 0) L.n (hM 0).1 (hM 0).2)) rfl rfl rfl rfl hTLePowTwenty hInvTPowALe hBetaTPowLeMax le_rfl hTenYPowLe

end ZeroEstimates
