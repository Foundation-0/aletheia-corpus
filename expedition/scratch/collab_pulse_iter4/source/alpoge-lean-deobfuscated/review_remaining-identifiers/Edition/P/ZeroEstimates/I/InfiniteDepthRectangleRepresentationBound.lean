/- Reading edition
Combines binary-entropy inequalities, harmonic-balance parameter scaling, and an
error-budget bound to construct bounded residual approximations for families of rectangle
representations under infinite-depth scaling.
-/

module

public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.A.AdaptedPathIsometryProperty
public import P.ZeroEstimates.C.CombinedPointStabilityAndProfileMass
public import P.ZeroEstimates.S.ShiftedFamilyPrimePlaceSplitBound
public import P.ZeroEstimates.P.PlacePairingCombinedApproximantLowerBound
public import P.ZeroEstimates.C.CombinedApproximantPartitionEstimate
public import P.ZeroEstimates.G.GridLayerStepIntegrals
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

private theorem one_le_Y (sc : InfiniteDepthScaling) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.primeGe P hP
  linarith [(sc.bounded2 P hP).2]

private theorem scale_le_beta_mul_scale {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hR : ScaleConditions2 c sc g) : sc.T ≤ g.β * sc.T := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hR.2.2.2.1
  nlinarith

private theorem modulus_lower_bound_of_exponent_le {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hR : ScaleConditions2 c' sc g) {q0 : ℝ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q0) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q0 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeBetaT6 : 1 ≤ g.β * sc.T := hOneLeT5.trans (scale_le_beta_mul_scale hR)
  have hY : 0 ≤ sc.Y ^ sc.n := pow_nonneg (zero_le_one.trans (one_le_Y sc)) _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT6 hcc) hY).trans hq

private theorem conditional_entropy_error_mono_left {x y T : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) (hT : 0 ≤ T) :
    entropyScale x T ≤ entropyScale y T := by
  unfold entropyScale
  apply Real.sqrt_le_sqrt
  have hb : Real.binEntropy x ≤ Real.binEntropy y :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by norm_num; linarith⟩ ⟨hx.trans hxy, by norm_num; linarith⟩ hxy
  have := mul_le_mul_of_nonneg_right hxy hT
  linarith

private theorem bin_entropy_le_three_mul_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.binEntropy x ≤ 3 * √x := by
  have hb := binEntropy_le_three_mul_rpow h0 h1
  have hr : x ^ ((3 : ℝ) / 4) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    rcases h0.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num)
  linarith

private theorem conditional_entropy_error_le_inv_pow3 {T τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 30 * (T ^ 40)⁻¹) :
    entropyScale τ (2 * T) ≤ 5 * (T ^ 10)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  set u : ℝ := (T ^ 10)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hTInvEq : (T ^ 40)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [hTInvEq] at hτ
  have hHundredLeTPowTen : 100 ≤ T ^ 10 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hu1 : u ≤ 1 / 100 := by
    rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hUSqTMulBound : u ^ 2 * T ≤ 1 / 60 := by
    have hUSqTEqInvPow : u ^ 2 * T = (T ^ 19)⁻¹ := by
      rw [hu]; field_simp
    rw [hUSqTEqInvPow]
    have : (60 : ℝ) ≤ T ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact this)
  have hτ1 : τ ≤ 1 := by nlinarith [pow_le_pow_left₀ hu0.le hu1 4]
  have hsq : √τ ≤ 6 * u ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc τ ≤ 30 * u ^ 4 := hτ
      _ ≤ (6 * u ^ 2) ^ 2 := by nlinarith [pow_pos hu0 4]
  have hBinEntropyBound : Real.binEntropy τ ≤ 18 * u ^ 2 := by
    have := bin_entropy_le_three_mul_sqrt h0 hτ1
    linarith
  have hTauMulTwoTLeUSq : τ * (2 * T) ≤ u ^ 2 := by
    calc τ * (2 * T) ≤ 30 * u ^ 4 * (2 * T) := mul_le_mul_of_nonneg_right hτ (by linarith)
      _ = u ^ 2 * (60 * (u ^ 2 * T)) := by ring
      _ ≤ u ^ 2 * 1 := by gcongr; linarith
      _ = u ^ 2 := by ring
  unfold entropyScale
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

private theorem total_error_le_half_scaled_weight {T β s₀ k z e Φ F η : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (hKNonneg10 : 0 ≤ k) (hk : k ≤ T)
    (hz : z ≤ T) (hs0 : 0 ≤ s₀) (hs : s₀ ≤ β * T) (he : e = (T ^ 30)⁻¹) (hPhiNonneg5 : 0 ≤ Φ)
    (hΦ : Φ ≤ 5 * (T ^ 10)⁻¹) (hF0 : 0 ≤ F) (hF : F ≤ 5 * (T ^ 10)⁻¹) (hη : η = k * β / T ^ 3) :
    k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) + 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) +
        k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) + k * s₀ * (200 * k * e * T) + 3 * T * (k * s₀ * (2 * F)) ≤
      k * β / (2 * T) := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  set A : ℝ := (T ^ 10)⁻¹ with hA
  have hAPos : 0 < A := by positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hELeA : e ≤ A := by
    rw [he, hA]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by norm_num))
  have hATCubeBound : A * T ^ 3 ≤ 1e-14 := by
    have h : A * T ^ 3 = (T ^ 7)⁻¹ := by rw [hA]; field_simp
    have h7 : (1e14 : ℝ) ≤ T ^ 7 := by
      calc (1e14 : ℝ) = 100 ^ 7 := by norm_num
        _ ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    rw [h]
    calc (T ^ 7)⁻¹ ≤ (1e14 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h7
      _ = 1e-14 := by norm_num
  have hATFourthBound : A * T ^ 4 ≤ 1e-12 := by
    have h : A * T ^ 4 = (T ^ 6)⁻¹ := by rw [hA]; field_simp
    have h6 : (1e12 : ℝ) ≤ T ^ 6 := by
      calc (1e12 : ℝ) = 100 ^ 6 := by norm_num
        _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    rw [h]
    calc (T ^ 6)⁻¹ ≤ (1e12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h6
      _ = 1e-12 := by norm_num
  have hSqrtTwoTLeT : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left hTPos4.le]; nlinarith
  have hSqrtKZLeT : √(k * z) ≤ T := by
    rw [Real.sqrt_le_left hTPos4.le]
    nlinarith [mul_le_mul_of_nonneg_left hz hKNonneg10, mul_le_mul_of_nonneg_right hk hTPos4.le]
  have hOneLeBetaT6 : 0 ≤ β * T := by positivity
  have hKBetaTNonneg : 0 ≤ k * (β * T) := mul_nonneg hKNonneg10 hOneLeBetaT6
  have hKSLeKBetaT : k * s₀ ≤ k * (β * T) := mul_le_mul_of_nonneg_left hs hKNonneg10
  have hKSNonneg : 0 ≤ k * s₀ := mul_nonneg hKNonneg10 hs0
  have h1 : k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) ≤
      k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by
    have hBounds2 : 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 ≤ 10000 * T * (6 * A) + 400 * A * T ^ 2 := by
      have a1 : √(2 * T) * (e + Φ) ≤ T * (6 * A) :=
        mul_le_mul hSqrtTwoTLeT (by linarith) (by linarith) hTPos4.le
      have a2 : e * T ^ 2 ≤ A * T ^ 2 := mul_le_mul_of_nonneg_right hELeA (by positivity)
      nlinarith
    have hErrorSumNonneg : 0 ≤ 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 := by
      have := Real.sqrt_nonneg (2 * T)
      have : 0 ≤ √(2 * T) * (e + Φ) := mul_nonneg this (by linarith)
      nlinarith [sq_nonneg T]
    calc _ ≤ k * (β * T) * (10000 * T * (6 * A) + 400 * A * T ^ 2) := mul_le_mul hKSLeKBetaT hBounds2 hErrorSumNonneg hKBetaTNonneg
      _ = k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by ring
  have h2 : 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) ≤ k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by
    have hBounds2 : k * s₀ * (20 * e + 20 * Φ) ≤ k * (β * T) * (120 * A) :=
      mul_le_mul hKSLeKBetaT (by linarith) (by linarith) hKBetaTNonneg
    have hThreeTEtaEq : 3 * T * η = k * β * (3 / T ^ 2) := by rw [hη]; field_simp
    calc 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) = 3 * T * η + 3 * T * (k * s₀ * (20 * e + 20 * Φ)) := by ring
      _ ≤ k * β * (3 / T ^ 2) + 3 * T * (k * (β * T) * (120 * A)) := by
          rw [hThreeTEtaEq]; gcongr
      _ = k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by ring
  have h3 : k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) ≤ k * β * (2700 * (A * T ^ 2)) := by
    have a1 : k * (70 * e + 40 * Φ) ≤ k * (270 * A) := mul_le_mul_of_nonneg_left (by linarith) hKNonneg10
    have a2 : 10 * s₀ * √(k * z) ≤ 10 * (β * T) * T :=
      mul_le_mul (by linarith) hSqrtKZLeT (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ k * (270 * A) * (10 * (β * T) * T) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = k * β * (2700 * (A * T ^ 2)) := by ring
  have h4 : k * s₀ * (200 * k * e * T) ≤ k * β * (200 * (A * T ^ 3)) := by
    have a1 : 200 * k * e * T ≤ 200 * T * A * T := by
      have := mul_le_mul hk hELeA he0 hTPos4.le
      nlinarith
    calc _ ≤ k * (β * T) * (200 * T * A * T) := mul_le_mul hKSLeKBetaT a1 (by positivity) hKBetaTNonneg
      _ = k * β * (200 * (A * T ^ 3)) := by ring
  have h5 : 3 * T * (k * s₀ * (2 * F)) ≤ k * β * (30 * (A * T ^ 2)) := by
    have a1 : k * s₀ * (2 * F) ≤ k * (β * T) * (10 * A) := mul_le_mul hKSLeKBetaT (by linarith) (by linarith) hKBetaTNonneg
    calc _ ≤ 3 * T * (k * (β * T) * (10 * A)) := by gcongr
      _ = k * β * (30 * (A * T ^ 2)) := by ring
  have hErrorSumLeInvTwoT : 3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3) ≤ 1 / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have hx : (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) * (2 * T) =
        6 / T + 126180 * (A * T ^ 3) + 1200 * (A * T ^ 4) := by field_simp; ring
    rw [hx]
    have h6 : 6 / T ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
    nlinarith
  have hKBetaNonneg : 0 ≤ k * β := mul_nonneg hKNonneg10 hβ.le
  calc _ ≤ k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) + k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) +
        k * β * (2700 * (A * T ^ 2)) + k * β * (200 * (A * T ^ 3)) + k * β * (30 * (A * T ^ 2)) := by
        linarith
    _ = k * β * (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) := by ring
    _ ≤ k * β * (1 / (2 * T)) := mul_le_mul_of_nonneg_left hErrorSumLeInvTwoT hKBetaNonneg
    _ = k * β / (2 * T) := by ring

theorem exists_harmonic_decomposition_norm_bounds (hH : BandApproximantExists) (hS : ProfilePerturbationBound) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → RectangleRepresentation g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).ImportedBelow (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep),
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ) (radius7 : ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) → (∀ α, s α ≤ radius7) →
      0 ≤ radius7 → radius7 ≤ g.β * sc.T →
    ∀ (v : σ → ℕ) [∀ α, NeZero (v α)], (∀ α, Real.log (v α) ≤ z) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (SampleDomain → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, Uniform2 G → (r G).mean2 = 0) ∧
      ∀ (X : ∀ α, SampleDomain → ZMod (q α)) (Rx : ∀ α, SampleDomain → Fin (v α)) (G : SampleDomain → Θ),
        Uniform2 (pair2 (pair2 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) →
        ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α) P - g.β / (2 * sc.T)) ≤
            (w.A.pl P).b (w.combinedApproximant J X) ((w.A.pl P).nu2 ((coneSum Finset.univ fun α =>
              (s α).toNNReal • partitionValue w.A.toEquivariantModel
                (fun ω => (((X α ω).val : ZMod (P : ℕ)), (X α ω).val / Ω α, Rx α ω))) ⊞₂ r G)) ∧
          norm2 ((coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.A.toEquivariantModel
                  (fun ω => (((X α ω).val : ZMod (P : ℕ)), (X α ω).val / Ω α, Rx α ω))) ⊞₂ r G) ≤
            10 * radius7 * Real.sqrt (Fintype.card σ * z) ∧
          norm2 (r G) ≤ 10 * radius7 * Real.sqrt (Fintype.card σ * z) := by
  classical
  obtain ⟨cS, hCS⟩ := exists_exponent_shift_error_bound hS
  obtain ⟨cH, hCH⟩ := exists_factorization_scale_data hH cS
  refine ⟨cH + 12 * cS + 304, ?_⟩
  intro w sc g hR σ _ _ hcard S hf hi hVSub q _ z hq hqz hzBound J Ω hOneLeOmega hOmegaLower hOmegaSpec P hP s radius7 hs hSqrtM hSqrtNonneg hSqrtCardLeT v _
    hDBound21
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hBalance : ScaleConditions2 cH sc g := ScaleConditions2.mono (by omega) hR
  have hLogQLeT : ∀ α, Real.log (q α) ≤ sc.T := fun α => (hqz α).trans hzBound
  have hQLower : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q α := fun α => modulus_lower_bound_of_exponent_le (by omega) hR (hq α)
  obtain ⟨ST⟩ := hCH w sc g hBalance σ hcard S hf hi hVSub q hQLower hLogQLeT J P hP s hs
  set s₀ : ℝ≥0 := radius7.toNNReal with hsZeroDef
  have hSZeroCoe : (s₀ : ℝ) = radius7 := Real.coe_toNNReal _ hSqrtNonneg
  have hs₀ : ∀ α, s α ≤ s₀ := fun α => by rw [hSZeroCoe]; exact hSqrtM α
  have hSZeroLeBetaT : (s₀ : ℝ) ≤ g.β * sc.T := by rw [hSZeroCoe]; exact hSqrtCardLeT
  have hspec := realizationPoint_eqv_polar_fixed ST s₀
  refine ⟨ST.Construction3, inferInstance, inferInstance, realizationPoint ST s₀, hspec.1, fun G hG => (hspec.2 G hG).1, ?_⟩
  intro X Rx G hU
  have hU' : Uniform2 (pair2 (pair2 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) := hU
  have hη := fun U hU2 hUY => hCS w sc g S hi q J P s ST hVSub hf hP hcard hs U hU2 hUY
  obtain ⟨Y₀, X'', hPowEq, hXe, hY0Spec⟩ := local_pairing_mix_rows_bound ST hVSub hf hP hcard hs hs₀ hSZeroLeBetaT hqz hzBound hη _ _ G hU'
  have hTPowLeOmega : ∀ α, sc.T ^ 41 ≤ Ω α := fun α =>
    (pow_le_pow_right₀ hOneLeT5 (by omega : 41 ≤ cH + 12 * cS + 304)).trans (hOmegaLower α)
  have hOmegaMulLeD : ∀ α, (Ω α : ℝ) * sc.T ^ 41 ≤ ST.D α := by
    intro α
    have h1 := hOmegaSpec α
    have h2 := ST.hQLe15 α
    have h3 : sc.T ^ (cH + 12 * cS + 304) =
        sc.T ^ (12 * cS + 262) * (sc.T ^ 41 * sc.T ^ (cH + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hA : 0 < sc.T ^ (12 * cS + 262) := by positivity
    have hC : sc.T ≤ sc.T ^ (cH + 1) := le_self_pow₀ hOneLeT5 (by omega)
    have hOmegaNonneg : (0 : ℝ) ≤ Ω α := Nat.cast_nonneg _
    have hB : 0 ≤ sc.T ^ 41 := by positivity
    rw [h3] at h1
    have h4 : (Ω α : ℝ) * (sc.T ^ 41 * sc.T ^ (cH + 1)) ≤ 2 * ST.D α := by
      have : sc.T ^ (12 * cS + 262) * ((Ω α : ℝ) * (sc.T ^ 41 * sc.T ^ (cH + 1))) ≤
          sc.T ^ (12 * cS + 262) * (2 * ST.D α) := by nlinarith
      exact le_of_mul_le_mul_left this hA
    have h5 : (Ω α : ℝ) * sc.T ^ 41 * 100 ≤ (Ω α : ℝ) * (sc.T ^ 41 * sc.T ^ (cH + 1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) hOmegaNonneg
    nlinarith
  have hKey := local_pairing_partition_sum_bound ST hVSub hf hP hcard hs hs₀ hSZeroLeBetaT hqz hzBound Ω hOneLeOmega hTPowLeOmega hOmegaMulLeD hDBound21 _ _ G Y₀ X'' hPowEq hXe
  have hnorm := norm_full_realization_le ST hVSub hf hP hcard hs hs₀ hSZeroLeBetaT hqz hzBound Ω hOneLeOmega hDBound21 _ _ G hU'
  refine ⟨?_, by rw [← hSZeroCoe]; exact hnorm.1, by rw [← hSZeroCoe]; exact hnorm.2⟩
  have hEval : ∀ α, (S α).cappedRectangleSumAboveCutoff (hi α) (s α) P = s α * (crossEnergy sc.n (S α).toBoundedStep
      (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0) - totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1)) := by
    intro α
    rcases hs α with h0 | ⟨h1, _⟩
    · rw [h0, zero_mul]
      unfold RectangleRepresentation.cappedRectangleSumAboveCutoff
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos g.betaPos (Real.exp_pos _)).le)]
      ring
    · have hpos : 0 < s α := lt_of_lt_of_le (div_pos g.betaPos (by linarith)) h1
      exact ShiftedStep.sum_local_defect_eq (S α) (hi α) hpos.le P hpos sc.n (hf α)
  have hPhiNonneg5 : 0 ≤ entropyErrorBudget ST := Real.sqrt_nonneg _
  have hTauNonneg : 0 ≤ ST.scale10.τ := ST.scale10.tauPos.le
  have hTInvEq : 0 < (sc.T ^ 40)⁻¹ := by positivity
  have hInvTPowFortyBound : (sc.T ^ 40)⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 1000 : ℝ)⁻¹ = 1000 := by norm_num
      _ ≤ sc.T ^ 2 := by nlinarith
      _ ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hΦ : entropyErrorBudget ST ≤ 5 * (sc.T ^ 10)⁻¹ := by
    unfold entropyErrorBudget
    rw [ST.hFieldsEq.2.2.2.2]
    have ht := ST.τ''.2.2.1
    calc entropyScale (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.scale10.τ) (2 * sc.T) ≤ entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) :=
          conditional_entropy_error_mono_left (by positivity) (by linarith) (by linarith) (by linarith)
      _ ≤ 5 * (sc.T ^ 10)⁻¹ := conditional_entropy_error_le_inv_pow3 hT (by positivity) le_rfl
  have hF := conditional_entropy_error_le_inv_pow3 hT (by positivity : (0 : ℝ) ≤ 30 * (sc.T ^ 40)⁻¹) le_rfl
  have hF0 : 0 ≤ entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
  have hErrorEstimate := total_error_le_half_scaled_weight hT g.betaPos (Nat.cast_nonneg _) hcard hzBound s₀.2 hSZeroLeBetaT ST.e'' hPhiNonneg5 hΦ hF0 hF
    (η := Fintype.card σ * g.β / sc.T ^ 3) rfl
  have hsum : ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α) P - g.β / (2 * sc.T)) =
      ∑ α, s α * (crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0) -
        totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1)) - Fintype.card σ * g.β / (2 * sc.T) := by
    rw [Finset.sum_sub_distrib]
    simp_rw [hEval]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  refine le_trans ?_ hKey
  have key : ∀ (A B errOne E2 errThree errFour errFive R : ℝ), A - errOne - E2 - errThree ≤ B → errOne + E2 + errThree + errFour + errFive ≤ R →
      A - R ≤ B - errFour - errFive := by
    intros; linarith
  exact key _ _ _ _ _ _ _ _ hY0Spec hErrorEstimate

end ZeroEstimates
