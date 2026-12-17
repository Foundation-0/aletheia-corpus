/- Reading edition
Combines unbounded limit data, band approximants and two further field hypotheses to prove
the layered correlation bound for the Frobenius share of a Galois number field.
-/

module

public import P.Zeta.S.SeparatedStartsAndAssembly
public import P.Zeta.E.EventualScaleInequalities
public import P.Zeta.A.AveragedProfileSupportBounds
public import P.Zeta.A.AffinePairSummation

@[expose] public section

noncomputable section

namespace ZetaTheory
open ZeroEstimates ZeroEstimates.Field.Quantitative2 Filter
variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem layeredCorrelation_of_inputs (hw : ZeroEstimates.Field.Quantitative2.HasUnboundedLimitData L) (hh : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) (hc : galoisProfileStatement L)
    (hl : primeCorrelationStatement L) : layeredCorrelationBound (ZeroEstimates.frobeniusShare L) := by
  classical
  intro β hBeta hBetaSmall
  obtain ⟨w₀, -⟩ := hw 0
  set β₁ : ℝ := min β (1 / 100) / 2 with hBetaOneDef
  have hMinPos : 0 < min β (1 / 100) := lt_min hBeta (by norm_num)
  have hBetaOnePos : 0 < β₁ := by positivity
  have hBetaOneLeHundredth : β₁ ≤ 1 / 100 := by have := min_le_right β (1 / 100); rw [hBetaOneDef]; linarith
  have hBetaOneLeHalf : β₁ ≤ β / 2 := by have := min_le_left β (1 / 100); rw [hBetaOneDef]; linarith
  obtain ⟨c₁, xOne, hc₁, hcol⟩ := hc w₀ β₁ hBetaOnePos hBetaOneLeHundredth
  obtain ⟨K₀, xTwo, A, hSumLe31⟩ := ParameterEstimates.primeCorrelation_bucket_bound L hl w₀ hBeta hBetaSmall
  set xOneMax : ℝ := max xOne 0 with hMaxDef
  set xTwoMax : ℝ := max xTwo 0 with hXTwoMaxDef
  have hXOneNonneg : 0 ≤ xOneMax := le_max_right _ _
  have hXTwoMaxNonneg : 0 ≤ xTwoMax := le_max_right _ _
  refine ⟨c₁ / 2, by positivity, xOneMax + 1, K₀, ?_⟩
  intro ε hε hEpsSmall δ hδ logXLower
  obtain ⟨h₀, hh₀, hcol⟩ := hcol ε (δ / 2) hε (by positivity) (A + 2)
  obtain ⟨a', c₂, hcol⟩ := hcol (h₀ + 1)
  set expBound : ℝ := 3 * |a'| + h₀ + 8 with hExponentDef
  obtain ⟨c₃, hSumLe31⟩ := hSumLe31 expBound
  set c : ℕ := max c₂ c₃ + ⌈|A|⌉₊ + ⌈3 * |a'|⌉₊ + ⌈h₀⌉₊ + 45 with hcEq
  obtain ⟨c', hcPrime⟩ := ParameterEstimates.exists_box_of_band_approximant L hh c
  obtain ⟨B, hBProp⟩ := ParameterEstimates.exists_scale_hypotheses L w₀ c c' (by omega)
  obtain ⟨x₁, hcol⟩ := hcol B
  obtain ⟨x₂, hSumLe31⟩ := hSumLe31 B
  set d : ℝ := ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) with hdDef2
  set cardD : ℝ := ((Fintype.card w₀.D : ℕ) : ℝ) with hRewriteEq2
  have hDNonneg : 0 ≤ d := Nat.cast_nonneg _
  have hNatCastNonneg : 0 ≤ cardD := Nat.cast_nonneg _
  have hcR : (3 : ℝ) * |a'| + 45 ≤ c := by
    have h1 := Nat.le_ceil (3 * |a'|)
    have h2 : ⌈3 * |a'|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈3 * |a'|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have hAbsALe : |A| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |A|
    have h2 : ⌈|A|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈|A|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h45LeC : 45 ≤ c := by omega
  have hHZeroAddOneLeC : h₀ + 1 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil h₀
    have h2 : ⌈h₀⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈h₀⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have hMaxLeC : max c₂ c₃ ≤ c := by omega
  have e1 := ParameterEstimates.eventually_tangentHeightStep_bounds hh₀ (show (0 : ℝ) < min (β₁ / 2) (1 / 50) by positivity)
  have e2 := ParameterEstimates.eventually_depth_scale_bounds (d := d) (a' := a') (h₀ := h₀) (c := (c : ℝ)) hBeta hDNonneg hXOneNonneg
    (by linarith [abs_nonneg a']) hh₀
  have hGate := ParameterEstimates.eventually_log_and_rpow_bounds (A := A) (ε := ε) (δ := δ) (xOneMax := xOneMax)
    (K := (1 + xOneMax) * (xTwoMax + d ^ 2)) (d := d) (c := (c : ℝ)) hε hEpsSmall hδ hAbsALe
  have hCountAux := ParameterEstimates.eventually_exp_square_level_bounds (B := B) (c := c) (c' := c') (d := cardD) (by omega) hNatCastNonneg
  obtain ⟨x, ⟨⟨⟨⟨hsx, hStep2⟩, hCount⟩, hUpper⟩, hCongr⟩, hRest⟩ :=
    ((((hBProp.and e1).and e2).and hGate).and hCountAux).and
      (eventually_ge_atTop (max (max x₁ x₂) (Real.exp logXLower))) |>.exists
  obtain ⟨w, sc, h, hBoundary, hTMul, hex, hTauEstimate, hLower, hSizeBound, hLevelSet, hInitialBound⟩ := hsx
  obtain ⟨hx1, hEtaLower2, hEtaUpper, hEtaLeMin, hK1, hKx⟩ := hStep2
  obtain ⟨hSumLe, hCardBound, hCardMulBound, hUpperAux, hceil, hLogBound⟩ := hUpper
  obtain ⟨hqLower, hTwoLe, hQLeT, hQUpper⟩ := hCongr
  have hx0 : 0 < x := by linarith
  have hXOneLe : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRest
  have hXTwoLe : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRest
  have hExpLeX : Real.exp logXLower ≤ x := le_trans (le_max_right _ _) hRest
  have hLogPos : 0 < Real.log x := Real.log_pos hx1
  set K : ℕ := ⌈x ^ h₀ * Real.log x⌉₊ with hKEq
  set η : ℝ := ParameterEstimates.logGridSpacing h₀ x with hEtaDef
  have hOneLeK : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hKEta : (K : ℝ) * η = Real.log x := by
    rw [hEtaDef, ParameterEstimates.logGridSpacing, ← hKEq]
    field_simp
  have hEtaPos : 0 < η := by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [hEtaDef, ParameterEstimates.logGridSpacing, ← hKEq]
    positivity
  have hEtaLeHalfBetaOne : η ≤ β₁ / 2 := hEtaLeMin.trans (min_le_left _ _)
  have hEtaLe : η ≤ 1 / 50 := hEtaLeMin.trans (min_le_right _ _)
  obtain ⟨m, hm0, hm1, hmBound⟩ := ParameterEstimates.exists_pow_two_between4 ⌈2 * x ^ (|a'| + 1)⌉₊
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hCardGF : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  set NF : ℝ := ((2 ^ m : ℕ) : ℝ) with hNFDef
  have hNFLower : 2 * x ^ (|a'| + 1) ≤ NF := (Nat.le_ceil _).trans (by rw [hNFDef]; exact_mod_cast hm1)
  have hNFLe : NF ≤ 4 * x ^ (|a'| + 1) + 4 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * x ^ (|a'| + 1) by positivity)
    have h2 : NF ≤ 2 * (⌈2 * x ^ (|a'| + 1)⌉₊ : ℝ) + 2 := by
      rw [hNFDef]
      exact_mod_cast hmBound
    linarith
  obtain ⟨hMatrixAux, hMFBound, hCount3, hCLogT, hsq⟩ := hCount NF hNFLower hNFLe
  have hhPos : 0 < h := by linarith
  let g : ExtendedGridPoint := ⟨h, η, K, hhPos, hEtaPos, hEtaLe⟩
  set q : ℕ := ⌈Real.exp (x ^ 2)⌉₊ with hqDef2
  haveI : NeZero q := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let inRange : ℕ → Prop := fun n => x ^ ε ≤ n ∧ (n : ℝ) ≤ x ^ (0.9 : ℝ)
  let nR : ℕ → ℕ := fun n => if inRange n then n else ⌈x ^ ε⌉₊
  have hnR : ∀ n, inRange (nR n) := by
    intro n
    by_cases hn : inRange n
    · simp only [nR, if_pos hn]
      exact hn
    · simp only [nR, if_neg hn]
      exact ⟨Nat.le_ceil _, hceil⟩
  have hC := fun n => hcol x hXOneLe η hEtaLower2 hEtaUpper (nR n) (hnR n).1 (hnR n).2
  choose rowCount GaloisTransferData stepValue hgUpper hP using hC
  set Q : ℕ → ℕ := fun n => 2 ^ m / rowCount n with hQDef
  have hy : ∀ n, Nonempty (Fin (rowCount n) × Fin (Q n) ↪ GaloisField 2 m) := by
    intro n
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hCardGF]
    exact Nat.mul_div_le (2 ^ m) (rowCount n)
  let gRestricted : ∀ n, Fin (rowCount n) → ℤ → ℕ := fun n t k => if inRange n then stepValue n t k else 0
  let gPrime : ∀ n, Fin (GaloisTransferData n) → Bool → ℤ → ℕ := fun n t b k => if inRange n then hgUpper n t b k else 0
  let D : ParameterEstimates.ProfileCodeData (GaloisField 2 m) :=
    ⟨rowCount, GaloisTransferData, Q, gRestricted, gPrime, fun n => (hy n).some, fun n => (hy n).some.injective⟩
  set depth : ℕ := ParameterEstimates.levelCountNat β₁ η with hUniformityEq
  have hNREq : ∀ n, inRange n → nR n = n := fun n hn => if_pos hn
  have hDepthLt : (depth : ℝ) * η < β₁ + η :=
    (ParameterEstimates.admissible_support_lt_levelCount hBetaOnePos hEtaPos ((hP 0).2.2.2.1 ⟨0, (hP 0).1⟩)).2
  have hDepthLe : (depth : ℝ) * η + η ≤ β := by linarith
  have hGLe : ∀ n t k, D.g n t k ≤ n := by
    intro n t k
    show (if inRange n then stepValue n t k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.1 t).1 k
      rwa [hNREq n hn] at this
    · exact Nat.zero_le _
  have hGPrimeLeN : ∀ n t b k, D.g' n t b k ≤ n := by
    intro n t b k
    show (if inRange n then hgUpper n t b k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.2.1 t b).1 k
      rwa [hNREq n hn] at this
    · exact Nat.zero_le _
  have hGSupport : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < depth := by
    intro n t k hk
    have hk' : stepValue n t k ≠ 0 ∧ inRange n := by
      by_cases hn : inRange n
      · exact ⟨by simpa [D, gRestricted, hn] using hk, hn⟩
      · exact absurd (by simp [D, gRestricted, hn]) hk
    exact (ParameterEstimates.admissible_support_lt_levelCount hBetaOnePos hEtaPos ((hP n).2.2.2.1 t)).1 k hk'.1
  have hGPrimeSupport : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < depth := by
    intro n t b k hk
    have hk' : hgUpper n t b k ≠ 0 ∧ inRange n := by
      by_cases hn : inRange n
      · exact ⟨by simpa [D, gPrime, hn] using hk, hn⟩
      · exact absurd (by simp [D, gPrime, hn]) hk
    exact (ParameterEstimates.admissible_support_lt_levelCount hBetaOnePos hEtaPos ((hP n).2.2.2.2.1 t b)).1 k hk'.1
  have hxa : x ^ a' ≤ x ^ (|a'| + 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [le_abs_self a'])
  have hDoubleAuxLePow : ∀ n, 2 * rowCount n ≤ 2 ^ m := by
    intro n
    have h1 := (hP n).2.2.1
    have h2 : (rowCount n : ℝ) ≤ x ^ a' := by
      have : ((rowCount n + GaloisTransferData n : ℕ) : ℝ) = rowCount n + GaloisTransferData n := by push_cast; ring
      have h3 : (0 : ℝ) ≤ GaloisTransferData n := Nat.cast_nonneg _
      linarith
    have h4 : ((2 * rowCount n : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have := hNFLower
      rw [hNFDef] at this
      push_cast at this ⊢
      linarith
    exact_mod_cast h4
  have hBetaLeLog : β ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hDepthData : ParameterEstimates.AdmissibleProfileHyp D depth K₀ η β :=
    ⟨hEtaPos, hGLe, hGPrimeLeN, hGSupport, hGPrimeSupport, by linarith, hBetaLeLog, by linarith⟩
  let φ : (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℕ → ℝ := fun τ b n j =>
    if inRange n then ParameterEstimates.averagedProfile (fun n => Fin (D.rowCount n)) (ParameterEstimates.reversedProfileReal D depth) D.ρ τ b n j
    else 0
  have hLogXLower : logXLower ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos logXLower) hExpLeX; rwa [Real.log_exp] at this
  refine ⟨Real.log x, hLogXLower, η, hEtaPos, by linarith, φ, ?_, ?_, ?_, ?_⟩
  · intro τ b n k
    show 0 ≤ (if inRange n then _ else 0) ∧ (if inRange n then _ else 0) ≤ (n : ℝ)
    split_ifs with hn
    · exact ParameterEstimates.averagedProfile_nonneg D depth hGLe τ b n k
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro τ b n k hk
    show (if inRange n then _ else 0) = 0
    split_ifs with hn
    · refine ParameterEstimates.averagedProfile_eq_zero_of_depth_le D depth (fun n t k h => (hGSupport n t k h).1) τ b n k ?_
      have h1 : ((depth : ℝ) + 1) * η < ((k : ℝ) + 1) * η := by linarith
      have h2 : (depth : ℝ) < k := by
        have := lt_of_mul_lt_mul_right h1 hEtaPos.le
        linarith
      exact_mod_cast h2.le
    · rfl
  · intro τ b n hn1 hn2
    have hn : inRange n := by
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at hn1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at hn2
        exact hn2
    have hsum : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k =
        ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
          ParameterEstimates.averagedProfile (fun n => Fin (D.rowCount n)) (ParameterEstimates.reversedProfileReal D depth) D.ρ τ b n k :=
      Finset.sum_congr rfl fun k _ => if_pos hn
    have hIndexJ : depth ≤ ⌊β / η⌋₊ + 1 := by
      have h1 : (depth : ℝ) ≤ β / η := by
        rw [le_div_iff₀ hEtaPos]
        linarith
      have h2 := Nat.le_floor h1
      omega
    rw [hsum, ParameterEstimates.sum_averagedProfile_le D hEtaPos n (fun t k h => hGSupport n t k h) (hP n).1 _ hIndexJ τ b]
    have hLinearLower : c₁ * n ≤ averageProfileMass β₁ η (D.g n) := by
      have h1 := (hP n).2.2.2.2.2.1
      have h2 : D.g n = stepValue n := by funext t k; exact if_pos hn
      rw [h2]
      rwa [hNREq n hn] at h1
    have hPowLe : 2 ^ m ≤ 2 * (Q n * rowCount n) := by
      have h1 : 2 ^ m < 2 ^ m / rowCount n * rowCount n + rowCount n := Nat.lt_div_mul_add (by have := (hP n).1; omega)
      show 2 ^ m ≤ 2 * (2 ^ m / rowCount n * rowCount n)
      have h2 := hDoubleAuxLePow n
      generalize 2 ^ m / rowCount n * rowCount n = P at h1 ⊢
      omega
    have hF : (Fintype.card (GaloisField 2 m) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by rw [hCardGF]
    have hF0 : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hPowLeDoubleProduct : ((2 ^ m : ℕ) : ℝ) ≤ 2 * ((D.Q n * D.rowCount n : ℕ) : ℝ) := by exact_mod_cast hPowLe
    rw [hF]
    have hHalfLe : (1 : ℝ) / 2 ≤ ((D.Q n * D.rowCount n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hF0]
      linarith
    calc c₁ / 2 * (n : ℝ) = 1 / 2 * (c₁ * n) := by ring
      _ ≤ ((D.Q n * D.rowCount n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) * averageProfileMass β₁ η (D.g n) :=
        mul_le_mul hHalfLe hLinearLower (by positivity) (by positivity)
  · intro ι _ len num start hnum hJoin hdisj
    have hNumProp : ∀ i, inRange (num i) := fun i => by
      obtain ⟨h1, h2⟩ := hnum i
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at h1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at h2
        exact h2
    have hcs : stepSum η φ len num start = stepSum η
        (ParameterEstimates.averagedProfile (fun n => Fin (D.rowCount n)) (ParameterEstimates.reversedProfileReal D depth) D.ρ) len num start := by
      funext τ u
      unfold stepSum
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      funext j
      exact if_pos (hNumProp i)
    rw [hcs]
    have hhx : h ≤ h * x := le_mul_of_one_le_right hhPos.le hx1.le
    have hs0 := hLevelSet h le_rfl hhx
    have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
    have hTEq : sc.T = x ^ (c : ℝ) := by rw [hTMul, Real.rpow_natCast]
    have hxc : x ≤ x ^ c := le_self_pow₀ hx1.le (by omega)
    have hLogLePow : Real.log x ≤ x ^ c := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hD : ((Fintype.card w.D : ℕ) : ℝ) = cardD := by
      rw [hRewriteEq2]
      exact congrArg (fun H : ZeroEstimates.Field.LocalExpansionData L => ((Fintype.card H.D : ℕ) : ℝ)) hBoundary
    have hTauEq : sc.τ = (sc.T ^ (4 * c + 4))⁻¹ := by
      have : ((sc.T ^ c)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * c + 4))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
        ring_nf
      rw [hTauEstimate, hex, this]
    have hTauLe : sc.τ ≤ (sc.T ^ (4 * c + 4))⁻¹ := le_of_eq hTauEq
    have hFamilyEstimate2 : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal, (∀ τ, IsDecreasingProfile sc.n (a τ)) →
        (∀ τ, g.IsBandConstant (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.VanishingWeightsFamily sc q a) := by
      intro a ha hon hle
      have hKLeT : (g.K : ℝ) ≤ sc.T := by
        show (K : ℝ) ≤ sc.T
        rw [hTEq]
        exact hKx.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hHZeroAddOneLeC)
      have hExpKEtaLeT2 : Real.exp (g.K * g.η) ≤ sc.T := by
        show Real.exp (K * η) ≤ sc.T
        rw [hKEta, Real.exp_log hx0, hTMul]
        exact hxc
      obtain ⟨hW, hG, hTail⟩ := hInitialBound g le_rfl hhx hKLeT hExpKEtaLeT2
      have hq := (hQUpper sc.Y h hs0.hLogBound18 hhPos hSizeBound)
      refine hcPrime w sc g (le_of_eq hex.symm) hW hG hTauLe hTail a q ha hon hle ?_ ?_ ?_
      · rw [hs0.n_eq, hTMul]
        exact_mod_cast hq.1
      · rw [hs0.n_eq, hD, hTauEq, hTMul]
        exact_mod_cast hq.2
      · rw [hD, hTMul]
        exact_mod_cast hQLeT
    have hDepthCastEq : ((depth : ℕ) : ℤ) = levelCount2 β₁ η := by
      rw [hUniformityEq, ParameterEstimates.levelCountNat]
      exact Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg hBetaOnePos.le hEtaPos.le))
    have hRangeBound : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ,
        FieldScaleHypotheses w c B x sc h' → ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.rowCount n) ⊕ Fin (D.GaloisTransferData n),
          w.VanishingWeightsFamily sc ((fun _ => q) ν)
            fun τ' => WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (combineProfiles L (D.g n) (D.g' n) τ ν τ')) h' η,
        conjugateBoxSumApprox w J (x ^ a')
          (h' * (∑ ν : Fin (D.rowCount n) ⊕ Fin (D.GaloisTransferData n), ∑ τ' : L ≃ₐ[ℚ] L,
              WeightSystem.wt (WeightSystem.indicatorBelow (combineProfiles L (D.g n) (D.g' n) τ ν τ')) η n 0 depth) *
              Real.log q +
            D.rowCount n * h' * n ^ 2 * (xOneMax * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))) := by
      intro n hn1 hn2 h' hs' τ
      have hn : inRange n := ⟨hn1, hn2⟩
      have hgn : D.g n = stepValue n := by funext t k; exact if_pos hn
      have hGEq : D.g' n = hgUpper n := by funext t b k; exact if_pos hn
      rw [hgn, hGEq]
      intro J
      have hStep := (hP n).2.2.2.2.2.2 w hBoundary sc h'
        (ParameterEstimates.fieldScaleHypotheses_mono L (le_of_max_le_left hMaxLeC) hx1.le hs') τ q hqLower hTwoLe J
      rw [hNREq n hn] at hStep
      refine ParameterEstimates.boxBound_mono L hStep le_rfl ?_ le_rfl
      rw [hDepthCastEq]
      have hhNonneg : 0 ≤ h' := le_trans (pow_nonneg (by linarith [sc.hundred_le_T]) _) hs'.hPowLeH
      have hOneLeN : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1.le hε.le).trans hn1
      have hLogNNonneg : 0 ≤ Real.log n := Real.log_nonneg hOneLeN
      gcongr
      exact le_max_left _ _
    have hNegPowLeEta : x ^ (-expBound) ≤ η :=
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [hExponentDef]; linarith [abs_nonneg a'])).trans hEtaLower2
    have hUniformEstimate := hSumLe31 x hXTwoLe η hNegPowLeEta hEtaLe K hKEta w hBoundary sc h
      (ParameterEstimates.fieldScaleHypotheses_mono L (le_of_max_le_right hMaxLeC) hx1.le hs0) q hqLower hTwoLe
    have hWPowLeT : w.supportedSet ^ 10 ≤ sc.T := hs0.scale_le_S.trans (by rw [hTMul]; exact hLogLePow)
    have hWLeLog : w.supportedSet ≤ Real.log x := by
      rcases le_or_gt w.supportedSet 1 with h1 | h1
      · linarith
      · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans hs0.scale_le_S
    have hΛ : sc.T ^ 40 ≤ sc.ω.Λ := by
      have h1 := hs0.lambdaLe
      have h2 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) hLower
      calc sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
        _ ≤ (h * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h2 c
        _ ≤ sc.ω.Λ := h1
    have hErrorLeXPow : Real.log x * sc.T ^ 3 / (h * x) +
        (1 + d * (Real.log x / β + 1) * xOneMax) / Real.sqrt x ≤ x ^ ε := by
      have hTCubeLeH : sc.T ^ 3 ≤ h := (pow_le_pow_right₀ hOneLeT (by omega : 3 ≤ c)).trans hs0.hPowLeH
      have h1 : Real.log x * sc.T ^ 3 / (h * x) ≤ Real.log x / x := by
        rw [div_le_div_iff₀ (mul_pos hhPos hx0) hx0]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTCubeLeH hLogPos.le) hx0.le
        calc Real.log x * sc.T ^ 3 * x ≤ Real.log x * h * x := h3
          _ = Real.log x * (h * x) := by ring
      have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1.le hε.le
      linarith [hsq]
    exact ParameterEstimates.bucket_correlation_bound_assembly L w sc g q D hx1 rfl rfl hKEta hDepthData hhPos hε hδ hXOneNonneg hXTwoMaxNonneg hLevelSet hFamilyEstimate2 hRangeBound
      (fun ν β' _ _ _ _ block h1 h2 h3 st nm ψ h4 h5 hDepthExpLower h7 hAuxBound D' J hIndexJ => by
        refine (hUniformEstimate ν β' block h1 h2 h3 st nm ψ h4 h5 hDepthExpLower h7 hAuxBound D' J hIndexJ).trans ?_
        have hSumNonneg : 0 ≤ ∑ n, (nm n : ℝ) ^ 2 * Real.exp (-((st n : ℝ) * η)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hMulLe := mul_le_mul_of_nonneg_right (le_max_left xTwo 0) hSumNonneg
        linarith)
      (fun n => ⟨(hP n).1, by rw [hCardGF]; exact hDoubleAuxLePow n⟩)
      (fun n => by show 2 ^ m / rowCount n = _; rw [hCardGF])
      (fun n => (hP n).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
      hGLe hDepthLe hBeta le_rfl hMatrixAux (by rw [hCardGF]; exact hMFBound) (by rw [hCardGF]; exact hCount3)
      (by rw [hCardGF, hTEq]; exact hCLogT)
      (by have h1 := (hP 0).2.2.1; have h0 : (1 : ℝ) ≤ rowCount 0 := (by exact_mod_cast (hP 0).1)
          push_cast at h1; linarith [(Nat.cast_nonneg (GaloisTransferData 0) : (0 : ℝ) ≤ _)])
      hWPowLeT hWLeLog hΛ (by rw [hTEq]; exact hSumLe)
      (fun n hn => hCardBound.trans (by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx0 ε) hn
        rwa [Real.log_rpow hx0] at this))
      (fun n hn => by
        have h1 : d * xOneMax * Real.log x ≤ δ / 2 * n :=
          hCardMulBound.trans (mul_le_mul_of_nonneg_left hn (by positivity))
        calc d * xOneMax * Real.log x ^ 2 = (d * xOneMax * Real.log x) * Real.log x := by ring
          _ ≤ (δ / 2 * n) * Real.log x := mul_le_mul_of_nonneg_right h1 hLogPos.le
          _ = δ / 2 * Real.log x * n := by ring)
      hUpperAux hErrorLeXPow ι len num start hNumProp hJoin hdisj

end ZetaTheory
