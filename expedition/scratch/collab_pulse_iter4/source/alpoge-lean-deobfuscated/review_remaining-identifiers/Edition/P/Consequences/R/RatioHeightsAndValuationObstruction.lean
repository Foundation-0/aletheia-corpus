/- Reading edition
Combines upper and lower bounds for average ratio heights with counting and unit estimates
to rule out the specified valuation configuration.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain
public import P.Consequences.A.AveragedValuationClosenessBounds
public import P.Consequences.Q.QuotientHeightFromValuations

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Real NumberField IsDedekindDomain Module ArithmeticCore.V.Vojta ArithmeticResults.SumProduct2.ValuationCloseness
open scoped Classical

private theorem weighted_mean_ratio_height_le {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ) (K₁ : ℝ) (R₀ : ℕ)
    (hNonzero : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ) (hWeight8 : ∀ Γ, 0 ≤ wt Γ) (hWtSumEqOne : ∑ Γ ∈ cls, wt Γ = 1)
    (hClassSpec2 : ∀ Γ ∈ cls, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, valuationOrder2 q c = valuationOrder2 q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c')
    (hm : ∀ q ∈ S, ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q) :
    ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm2 q) / finrank ℚ K) := by
  set d : ℝ := (finrank ℚ K : ℝ) with hdDef
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have hLogNormNonneg : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ logNorm2 q := fun q => Real.log_natCast_nonneg _
  set g : Finset K → K → ℝ := fun Γ c => ∑ q ∈ S, logNorm2 q * |(valuationOrder2 q c : ℝ) - m q Γ| with hgDef2
  have hAvgEq : ∀ Γ : Finset K, (∑ c ∈ Γ, g Γ c) / #Γ =
      ∑ q ∈ S, logNorm2 q * ((∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ) := by
    intro Γ
    rw [hgDef2]
    simp only
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, mul_div_assoc]
  have hClassBound3 : ∀ Γ ∈ cls, (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * (∑ q ∈ S, logNorm2 q * ((∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ)) / d := by
    intro Γ hΓ
    obtain ⟨hGammaBound19, h0⟩ := hNonzero Γ hΓ
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast hGammaBound19.card_pos
    have hHeightRatioLe : ∀ c₀ ∈ Γ, ∀ c ∈ Γ, affineHeight2 (c / c₀) ≤ Real.log 2 + (g Γ c + g Γ c₀) / d := by
      intro c₀ hc₀ c hc
      have h := log_height_div_le_of_valuation_eq K S c₀ c (fun h => h0 (h ▸ hc₀)) (fun h => h0 (h ▸ hc)) (hClassSpec2 Γ hΓ c₀ hc₀ c hc).1
        (hClassSpec2 Γ hΓ c hc c₀ hc₀).2
      rw [← hdDef] at h
      refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hd.le))
      rw [hgDef2]
      simp only
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      have := abs_sub_le (valuationOrder2 q c : ℝ) (m q Γ) (valuationOrder2 q c₀)
      rw [abs_sub_comm (m q Γ : ℝ)] at this
      nlinarith [hLogNormNonneg q]
    have hsum : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀) ≤
        ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) :=
      sum_le_sum fun c₀ hc₀ => sum_le_sum fun c hc => hHeightRatioLe c₀ hc₀ c hc
    have hcomp : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul, ← mul_sum]
      ring
    rw [← hAvgEq, div_le_iff₀ (by positivity)]
    have : (Real.log 2 + 2 * ((∑ c ∈ Γ, g Γ c) / #Γ) / d) * (#Γ : ℝ) ^ 2 =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      field_simp
    linarith
  calc ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2
      ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, logNorm2 q * ((∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum fun Γ hΓ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hClassBound3 Γ (mem_filter.1 hΓ).1) (hWeight8 Γ)
    _ ≤ ∑ Γ ∈ cls, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, logNorm2 q * ((∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => mul_nonneg (hWeight8 Γ) ?_
        have : 0 ≤ ∑ q ∈ S, logNorm2 q * ((∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ) :=
          sum_nonneg fun q _ => mul_nonneg (hLogNormNonneg q) (div_nonneg (sum_nonneg fun c _ => abs_nonneg _)
            (Nat.cast_nonneg _))
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
    _ = Real.log 2 + 2 * (∑ q ∈ S, logNorm2 q * ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ) / d := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hWtSumEqOne, one_mul]
        congr 1
        have e : ∀ Γ ∈ cls, wt Γ * (2 * (∑ q ∈ S, logNorm2 q * ((∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ)) / d) =
            2 * (∑ q ∈ S, logNorm2 q * (wt Γ * (∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ)) / d := by
          intro Γ _
          rw [show ∑ q ∈ S, logNorm2 q * (wt Γ * (∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ) =
              wt Γ * ∑ q ∈ S, logNorm2 q * ((∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q Γ|) / #Γ) from by
            rw [mul_sum]; exact sum_congr rfl fun q _ => by ring]
          ring
        rw [sum_congr rfl e, ← sum_div, ← mul_sum, sum_comm]
        simp_rw [← mul_sum]
    _ ≤ Real.log 2 + 2 * (∑ q ∈ S, logNorm2 q * (K₁ * Δ q)) / d := by
        gcongr with q hq
        · exact hLogNormNonneg q
        · exact hm q hq
    _ = Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm2 q) / finrank ℚ K) := by
        simp only [mul_sum, sum_div]
        congr 1
        exact sum_congr rfl fun q _ => by ring

private theorem half_height_le_mean_ratio_height {K : Type} [Field K] [NumberField K] (Γ : Finset K) (H : ℝ) (M : ℕ)
    (hH : 0 ≤ H) (h0 : (0 : K) ∉ Γ) (hNonzero : Γ.Nonempty)
    (hM : ∀ U : Finset K, (∀ x ∈ U, affineHeight2 x ≤ H) → #U ≤ M) (hΓ : 2 * M ≤ #Γ) :
    H / 2 ≤ (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hg : ∀ x : K, 0 ≤ affineHeight2 x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hCardPos : (0 : ℝ) < #Γ := by exact_mod_cast hNonzero.card_pos
  have key : ∀ c₀ ∈ Γ, (#Γ : ℝ) * H / 2 ≤ ∑ c ∈ Γ, affineHeight2 (c / c₀) := by
    intro c₀ hc₀
    have hC0Ne : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
    have hFewSmall : #(Γ.filter fun c => affineHeight2 (c / c₀) ≤ H) ≤ M := by
      have hinj : Set.InjOn (fun c => c / c₀) (Γ.filter fun c => affineHeight2 (c / c₀) ≤ H : Set K) := by
        intro x _ y _ hxy
        simpa [div_left_inj' hC0Ne] using hxy
      rw [← card_image_of_injOn hinj]
      apply hM
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hc).2
    have hsplit := card_filter_add_card_filter_not (s := Γ) (fun c => affineHeight2 (c / c₀) ≤ H)
    have hLargeSumGe : ((#Γ : ℝ) - M) * H ≤ ∑ c ∈ Γ with ¬ affineHeight2 (c / c₀) ≤ H, affineHeight2 (c / c₀) := by
      have h1 : ∑ c ∈ Γ with ¬ affineHeight2 (c / c₀) ≤ H, H ≤ ∑ c ∈ Γ with ¬ affineHeight2 (c / c₀) ≤ H, affineHeight2 (c / c₀) :=
        sum_le_sum fun c hc => le_of_lt (not_le.1 (mem_filter.1 hc).2)
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : (#Γ : ℝ) - M ≤ #(Γ.filter fun c => ¬ affineHeight2 (c / c₀) ≤ H) := by
        have e1 : (#Γ : ℝ) = #(Γ.filter fun c => affineHeight2 (c / c₀) ≤ H) + #(Γ.filter fun c => ¬ affineHeight2 (c / c₀) ≤ H) := by
          exact_mod_cast hsplit.symm
        have e2 : (#(Γ.filter fun c => affineHeight2 (c / c₀) ≤ H) : ℝ) ≤ M := by exact_mod_cast hFewSmall
        linarith
      nlinarith
    have hSubsumLe : ∑ c ∈ Γ with ¬ affineHeight2 (c / c₀) ≤ H, affineHeight2 (c / c₀) ≤ ∑ c ∈ Γ, affineHeight2 (c / c₀) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hg _
    have hM2 : (2 * M : ℝ) ≤ #Γ := by exact_mod_cast hΓ
    nlinarith
  have hDoubleSumGe : (#Γ : ℝ) * (#Γ * H / 2) ≤ ∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀) := by
    have := sum_le_sum key
    rwa [sum_const, nsmul_eq_mul] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private theorem exclude_valuation_configuration (r : ℕ) (κ K₁ A ε coeffSum2 : ℝ) (k E M D R₀ : ℕ) (hκ : 0 < κ) (hK₁ : 0 < K₁)
    (hA : 0 ≤ A) (hEpsDef7 : ε = κ ^ 2 / (384 * K₁)) (hCoeffSumNonneg4 : 0 ≤ coeffSum2)
    (hk : 8 * (r + 16 * A * K₁ / κ + 1) / κ ≤ k)
    (hSU : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ k' ≤ k,
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (s : K) (u : Fin k' → K) (T : ℝ), 0 ≤ T → s ≠ 0 →
      (∀ j, u j ≠ 0 ∧ u j ≠ 1) → (∀ q ∉ S, valuationOrder2 q s = 0 ∧ ∀ j, valuationOrder2 q (u j) = 0) → affineHeight2 s ≤ T →
      (∀ j, affineHeight2 (u j) ≤ T) → ¬ Exceptional2 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationOrder2 q (u j - 1)) : ℝ) * logNorm2 q) / finrank ℚ K ≤
          ∑ q ∈ S, logNorm2 q + A * T + ε * ∑ j, affineHeight2 (u j) + coeffSum2)
    (hM : ∀ (K : Type) [Field K] [NumberField K] (U : Finset K), finrank ℚ K ≤ r →
      (∀ x ∈ U, affineHeight2 x ≤ 8 * (Real.log 2 + 2 * K₁ * (8 * (A + ε * k) * Real.log 2 / κ + coeffSum2)) + 1) → #U ≤ M)
    (hD : ∀ (K : Type) [Field K] [CharZero K] (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => Exceptional2 E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (hOneLeR8 : 1 ≤ R₀) (hTwoMLe : 2 * M ≤ R₀) (hRDivLower : 4 * ((D : ℝ) + k) / κ ≤ R₀)
    (K : Type) [Field K] [NumberField K] (hDegLe : finrank ℚ K ≤ r) : ¬ LocalConcentration K κ K₁ R₀ := by
  have hε : 0 < ε := by rw [hEpsDef7]; positivity
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ₁ : ℝ := 8 * (A + ε * k) * Real.log 2 / κ + coeffSum2 with hLeftEq2
  have hRho1Nonneg : 0 ≤ ρ₁ := by positivity
  set H₀ : ℝ := Real.log 2 + 2 * K₁ * ρ₁ with hRightEq2
  have hH0Nonneg : 0 ≤ H₀ := by positivity
  clear_value ρ₁ H₀
  rintro ⟨cls, wt, S, Δ, m, hNonzero, hWeight8, hWtLeOne, hClassSpec2, hClsProp, hS⟩
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hdr : (finrank ℚ K : ℝ) ≤ r := by exact_mod_cast hDegLe
  have hLogNormNonneg2 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ logNorm2 q := fun q => Real.log_natCast_nonneg _
  set ρ : ℝ := (∑ q ∈ S, (Δ q : ℝ) * logNorm2 q) / finrank ℚ K with hRDef5
  have hRhoNonneg : 0 ≤ ρ := div_nonneg (sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (hLogNormNonneg2 q)) hd.le
  set H₁ : ℝ := Real.log 2 + 2 * K₁ * ρ with hParamDef2
  have hH₁ : 0 < H₁ := by positivity
  set T : ℝ := 8 * H₁ / κ with hTDef2
  have hT : 0 < T := by positivity
  clear_value ρ H₁ T
  set B : ℝ := r * ρ + A * T + ε * k * T + coeffSum2 with hBDef4
  have hB : 0 ≤ B := by positivity
  clear_value B
  have hLogNormSumLe : ∑ q ∈ S, logNorm2 q ≤ r * ρ := by
    have h1 : ∑ q ∈ S, logNorm2 q ≤ ∑ q ∈ S, (Δ q : ℝ) * logNorm2 q :=
      sum_le_sum fun q hq => le_mul_of_one_le_left (hLogNormNonneg2 q) (by exact_mod_cast (hS q hq).1)
    have h2 : ∑ q ∈ S, (Δ q : ℝ) * logNorm2 q = finrank ℚ K * ρ := by
      rw [hRDef5]; field_simp
    nlinarith
  have hSUnit : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuationOrder2 q s = 0 ∧ ∀ j, valuationOrder2 q (u j) = 0) → affineHeight2 s ≤ T → (∀ j, affineHeight2 (u j) ≤ T) →
      ¬ Exceptional2 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationOrder2 q (u j - 1)) : ℝ) * logNorm2 q) / finrank ℚ K ≤ B := by
    intro k' hk' s u hs hu hSumNondeg hSumBound45 hHeightULe hCountBound10
    have h := hSU K hDegLe k' hk' S s u T hT.le hs hu hSumNondeg hSumBound45 hHeightULe hCountBound10
    have hsum : ∑ j, affineHeight2 (u j) ≤ k * T := by
      have h3 := sum_le_card_nsmul univ (fun j => affineHeight2 (u j)) T fun j _ => hHeightULe j
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : (k' : ℝ) * T ≤ k * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hT.le
      linarith
    have hEpsSumLe : ε * ∑ j, affineHeight2 (u j) ≤ ε * k * T := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hε.le
    linarith
  set B' : ℝ := B + k * ρ / 3 * ((D + k) / R₀) with hBPrimeDef4
  set β : ℝ := 2 * k * ρ / (3 * T) with hBeta7
  have hB' : 0 ≤ B' := by positivity
  have hβ : 0 ≤ β := by positivity
  clear_value B' β
  have hClassBound3 : ∀ Γ ∈ cls.filter fun Γ => R₀ ≤ #Γ,
      (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationCloseness S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) ≤
        B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2) := by
    intro Γ hΓ
    obtain ⟨hGammaMem15, hGammaEq4⟩ := mem_filter.1 hΓ
    obtain ⟨hGammaBound19, h0⟩ := hNonzero Γ hGammaMem15
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast hGammaBound19.card_pos
    have hc : ∀ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, valuationCloseness S Δ (c / c₀)) / #Γ) ≤
        B' + β * ((∑ c ∈ Γ, affineHeight2 (c / c₀)) / #Γ) := fun c₀ hc₀ => by
      rw [hBPrimeDef4, hBeta7]
      exact average_ratio_closeness_le S Δ Γ c₀ k E D R₀ ρ T B h0 hc₀
        (fun c hc q hq => (hClassSpec2 Γ hGammaMem15 c hc c₀ hc₀).1 q hq) hGammaEq4 hOneLeR8 hRDef5 hT hB
        (fun U R hR hU => hD K U R hR hU) hSUnit
    have e1 : (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationCloseness S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, valuationCloseness S Δ (c / c₀)) / #Γ)) / #Γ := by
      rw [← mul_sum, ← sum_div]; field_simp
    have e2 : B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (B' + β * ((∑ c ∈ Γ, affineHeight2 (c / c₀)) / #Γ))) / #Γ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (sum_le_sum hc) hn.le
  have hClsBound := weighted_pair_closeness_lower_bound cls wt S Δ κ R₀ hNonzero fun q hq => (hS q hq).2.2
  have hClassBound := weighted_mean_ratio_height_le cls wt S Δ m K₁ R₀ hNonzero hWeight8 hWtLeOne hClassSpec2 fun q hq => (hS q hq).2.1
  rw [← hRDef5] at hClsBound hClassBound
  rw [← hParamDef2] at hClassBound
  have hWtSumLe : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤ 1 :=
    hWtLeOne ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => hWeight8 Γ
  have hKRhoLe : (k : ℝ) * (κ * ρ / 3) ≤ B' + β * H₁ := by
    calc (k : ℝ) * (κ * ρ / 3)
        ≤ k * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationCloseness S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hClsBound (Nat.cast_nonneg _)
      _ = ∑ Γ ∈ cls with R₀ ≤ #Γ,
            wt Γ * ((k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationCloseness S Δ (c / c₀)) / (#Γ : ℝ) ^ 2)) := by
          rw [mul_sum]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2)) :=
          sum_le_sum fun Γ hΓ => mul_le_mul_of_nonneg_left (hClassBound3 Γ hΓ) (hWeight8 Γ)
      _ = B' * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ +
            β * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ B' * 1 + β * H₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hWtSumLe hB') (mul_le_mul_of_nonneg_left hClassBound hβ)
      _ = B' + β * H₁ := by ring
  have hBetaH1Eq : β * H₁ = k * κ * ρ / 12 := by
    rw [hBeta7, hTDef2]; field_simp; ring
  have hDegTermLe : k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * κ * ρ / 12 := by
    have hR : (0 : ℝ) < R₀ := by exact_mod_cast hOneLeR8
    have h1 : ((D : ℝ) + k) / R₀ ≤ κ / 4 := by
      rw [div_le_iff₀ hR]
      rw [div_le_iff₀ hκ] at hRDivLower
      linarith
    calc k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * ρ / 3 * (κ / 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k * κ * ρ / 12 := by ring
  have hEpsKTEq : ε * k * T = 8 * ε * k * Real.log 2 / κ + k * κ * ρ / 24 := by
    rw [hEpsDef7, hTDef2, hParamDef2]; field_simp; ring
  have hATEq : A * T = 8 * A * Real.log 2 / κ + 16 * A * K₁ / κ * ρ := by
    rw [hTDef2, hParamDef2]; field_simp; ring
  have hk' : (r : ℝ) + 16 * A * K₁ / κ + 1 ≤ k * κ / 8 := by
    rw [div_le_iff₀ hκ] at hk
    linarith
  have hRhoLeRho1 : ρ ≤ ρ₁ := by
    have h1 : (k : ℝ) * κ * ρ / 6 ≤ B := by
      have := hKRhoLe
      rw [hBPrimeDef4, hBetaH1Eq] at this
      linarith [hDegTermLe]
    rw [hBDef4, hEpsKTEq, hATEq] at h1
    have h2 := mul_le_mul_of_nonneg_right hk' hRhoNonneg
    rw [hLeftEq2]
    have h3 : 8 * ε * k * Real.log 2 / κ + 8 * A * Real.log 2 / κ = 8 * (A + ε * k) * Real.log 2 / κ := by ring
    linarith
  have hWeightedSumLe : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2 ≤ H₀ := by
    refine hClassBound.trans ?_
    rw [hRightEq2]
    have := mul_le_mul_of_nonneg_left hRhoLeRho1 (by positivity : (0 : ℝ) ≤ 2 * K₁)
    linarith
  have hFinalBound : (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight2 (c / c₀)) / (#Γ : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun Γ hΓ => ?_
    obtain ⟨hGammaMem15, hGammaEq4⟩ := mem_filter.1 hΓ
    obtain ⟨hGammaBound19, h0⟩ := hNonzero Γ hGammaMem15
    have h := half_height_le_mean_ratio_height Γ (8 * H₀ + 1) M (by positivity) h0 hGammaBound19
      (fun U hU => hM K U hDegLe hU) (hTwoMLe.trans hGammaEq4)
    rw [mul_div_assoc]
    calc (8 * H₀ + 1) / 2 * wt Γ = wt Γ * ((8 * H₀ + 1) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hWeight8 Γ)
  have hScaleLe29 : (8 * H₀ + 1) / 2 * (1 / 4) ≤ (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ :=
    mul_le_mul_of_nonneg_left hClsProp (by positivity)
  linarith

theorem valuation_obstruction_of_bounds : ValuationToExclusionReduction := by
  intro hN hGridPoint G hU u g hu hg hGLe K _ _ hIndexWeightEq
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at hGLe ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = 656 * u ^ 5 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 2 ^ (E + 2) ^ g := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (E + 2) ^ (k + 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ P := ⟨_, rfl⟩
  rw [← hR₀]
  have hULeFifth : u ≤ u ^ 5 := Nat.le_self_pow (by norm_num) u
  have huCubeLe : u ^ 3 ≤ u ^ 5 := Nat.pow_le_pow_right hu (by norm_num)
  have hOneLeFifth : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ hu
  have hKAddFourLe : k + 4 ≤ g := by omega
  have hELower3 : 2000 ≤ E := by omega
  have hR0Large : 2 * 2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1)) ≤ R₀ := by
    rw [hR₀, ← pow_succ']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : (u + 1) ^ 3 ≤ E := by
      have : (u + 1) ^ 3 ≤ (2 * u) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hTwoUCubeEq : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
      omega
    have h2 : 10 * E * (E ^ 2 + 1) + 1 ≤ (E + 2) ^ 4 := by nlinarith [Nat.mul_le_mul_right (E ^ 3) hELower3]
    have h3 : (E + 2) ^ 4 ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 10 * (u + 1) ^ 3 * (E ^ 2 + 1) ≤ 10 * E * (E ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h1)
    omega
  have hR0Ge : 4 * (D + k) * u ≤ R₀ := by
    have hELeP : E + 2 ≤ P := hP ▸ Nat.le_self_pow (by omega) _
    have hPLtD : P < D := hD ▸ Nat.lt_two_pow_self
    have hTwoPLe : 2 * P ≤ (E + 2) ^ g := by
      calc 2 * P ≤ (E + 2) * P := Nat.mul_le_mul_right _ (by omega)
        _ = (E + 2) ^ (k + 4) := by rw [hP]; ring
        _ ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) hKAddFourLe
    have hDSqLe : D * D ≤ R₀ := by
      rw [hD, hR₀, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hKLeD : k ≤ D := by omega
    have hEightULe : 8 * u ≤ D := by omega
    nlinarith [Nat.mul_le_mul_right u hKLeD, Nat.mul_le_mul_left D hEightULe]
  have hx : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hx0 : (0 : ℝ) < u := by linarith
  have hx2 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx3 : (u : ℝ) ^ 3 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx1 : (u : ℝ) ≤ (u : ℝ) ^ 5 := by simpa using pow_le_pow_right₀ hx (by norm_num : 1 ≤ 5)
  have hKCast : (k : ℝ) = 656 * (u : ℝ) ^ 5 := by rw [hk]; push_cast; ring
  have hGCast : (g : ℝ) = 2000 * (u : ℝ) ^ 5 := by rw [hg]; push_cast; ring
  have hELower : 2000 * (u : ℝ) ^ 5 ≤ E := by rw [← hGCast]; exact_mod_cast hGLe
  have hDivInv : ∀ a : ℝ, a / (1 / (u : ℝ)) = a * u := fun a => by rw [div_div_eq_mul_div, div_one]
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine exclude_valuation_configuration u (1 / u) u (4 * (u : ℝ) ^ 2 + 1) (1 / (384 * (u : ℝ) ^ 3)) (2 * (u : ℝ) ^ 2 + 2 * k + E)
    k E (2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1))) D R₀ (by positivity) hx0 (by positivity)
    (by field_simp) (by positivity) ?_ ?_ ?_ ?_ (hR₀ ▸ Nat.one_le_two_pow) hR0Large ?_ K hIndexWeightEq
  · rw [hDivInv, hDivInv, hKCast]
    nlinarith
  · intro K' _ _ hKDeg k' hk' S s v T hT hs hV hSApply hSumBound45 hVZero hCountBound10
    have h3 : 3 ≤ 1 / (384 * (u : ℝ) ^ 3) * g := by
      rw [hGCast, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith
    have h := hU u k' g _ (by omega) (by omega) h3 K' hKDeg S s v T hT hs hV hSApply hSumBound45 hVZero (hE ▸ hCountBound10)
    have hKPrimeLe : (k' : ℝ) ≤ k := by exact_mod_cast hk'
    rw [← hE] at h
    linarith
  · intro K' _ _ U hKDeg hUBound
    refine hN u (E ^ 2) K' U hKDeg fun y hy => (hUBound y hy).trans ?_
    have hCoeffEq : 1 / (384 * (u : ℝ) ^ 3) * k = 41 / 24 * (u : ℝ) ^ 2 := by rw [hKCast]; field_simp; ring
    rw [hCoeffEq, hDivInv, hKCast]
    have hA : 0 ≤ 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * (u : ℝ) := by positivity
    have hMulBound := mul_le_mul_of_nonneg_left hLogTwoLeOne hA
    have hρ : 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * Real.log 2 * u +
        (2 * (u : ℝ) ^ 2 + 2 * (656 * (u : ℝ) ^ 5) + E) ≤ 2 * E := by nlinarith
    have hELarge : (2000 : ℝ) ≤ E := by nlinarith
    push_cast
    nlinarith
  · intro K' _ _ U R hR hRHyp
    have h := hGridPoint E (k + 1) K' U R hR hRHyp
    rwa [show k + 1 + 2 = k + 3 by ring, ← hP, ← hD] at h
  · rw [hDivInv]
    exact_mod_cast hR0Ge

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
