/- Reading edition
Establishes an explicit lower bound on the probability that two coupled integer
observations differ substantially and derives a parameterized consequence.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain
public import P.Consequences.T.TwoSidedTailContraction
public import P.Consequences.A.AbsoluteMomentsFromTailDecay
public import P.Consequences.T.ThresholdEntropyAndCopySeparation
public import P.Consequences.F.FiniteConditionalEntropyLaws

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Real IntegerTailDefinitions BinaryEntropyBounds ConditionalCopyDisagreement ThresholdSeparation
open scoped Classical

theorem coupled_integer_separation_bound (ε θ : ℝ) (hε : 0 < ε) (hEpsLe15 : ε ≤ 1) (hθ : 0 < θ) (hThetaLe17 : θ ≤ 1 / 2) :
    0 < (ε * θ / 24) ^ 2 / 2 ∧ (ε * θ / 24) ^ 2 / 2 ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < totalAbsTailProb μ₁ μ₂ X Y (r - 1 : ℕ) →
      (ε * θ / 24) ^ 2 / 2 ≤ ((μ₁.abelianProd μ₂).copyFiltration W).hProb2 (fun p =>
          (⌈(ε * θ / 24) ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have htPos : 0 < t := by positivity
  have htLeOne : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr hMain
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.abelianProd μ₂ with hNuDef2
  have hν : ν.IsProbability := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with hcDef
  have hTwoKappaLe : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have hTailLeC : tailWeight (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := entropyGauge_sq_le_three_mul htPos.le htLeOne
    rw [hcDef]; rw [ht] at this; linarith
  have hCastSub : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.copyFiltration W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [FiniteDistribution.copyFiltration, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have hCopyNonneg := copyFiltration_weight_nonneg ν hν W
  have hXTail : μ₁.hProb2 (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine prob_le_add_of_imp_or_on_supp μ₁ h₁.1 fun ω _ h => ?_
    rw [hCastSub] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have hYTail : μ₂.hProb2 (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine prob_le_add_of_imp_or_on_supp μ₂ h₂.1 fun ω _ h => ?_
    rw [hCastSub] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : FiniteDistribution Ω') (hμ : μ.IsProbability) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.hProb2 (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.hProb2 fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) cl < ν.condEntropy (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.hProb2 (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.copyFiltration W).hProb2 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D hTail10 hnc hPowEq38
    refine copy_separation_of_threshold_entropy ν hν W D r hr (t ^ 2 / 2) c (by positivity) hTwoKappaLe hTailLeC fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have hjHalf : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := tail_prob_le_twice_condEntropy μ hμ Z cl hTail10 _ hρ
    have hmono := prob_mono_on_supp μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt hjHalf h)
    have hH : θ / 8 < μ.condEntropy (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.condEntropy (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [hcDef]; nlinarith
      linarith
  have hDiffAbs : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.copyFiltration W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.copyFiltration W).hProb2 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.copyFiltration W).hProb2 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (prob_mono_on_supp _ hCopyNonneg fun p hp hle => (hD p hp) ▸ hle)
  have hSignSupp2 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.copyFiltration W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have hSignSupp : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.copyFiltration W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have hLamHalf : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.hProb2 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.hProb2 fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have hMuHalf : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.hProb2 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.hProb2 fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have hTailOr : θ / 4 < μ₁.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.hProb2 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold totalAbsTailProb at hMain
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases hTailOr with h | h | h | h
  · exact hDiffAbs (fun ω => 1 * X ω.1) (hSignSupp2 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (hLamHalf 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact hDiffAbs (fun ω => -1 * X ω.1) (hSignSupp2 (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (hLamHalf (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact hDiffAbs (fun ω => 1 * Y ω.2) (hSignSupp 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (hMuHalf 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact hDiffAbs (fun ω => -1 * Y ω.2) (hSignSupp (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (hMuHalf (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)


theorem estimate_of_separation_bound (hEntropyBasics : EntropyBasics) (ε : ℝ) (hε : 0 < ε) (hEpsLe15 : ε ≤ 1) (θ : ℝ) (hθ : 0 < θ)
    (hFourAux4 : θ ≤ 1 / 4) (hW : LogLossBound ε θ) :
    CopySeparationOrVanishing ε ((ε * θ / 24) ^ 2 / 2) (52 / (θ * ((ε * θ / 24) ^ 2 / 2))) := by
  have decay := @vanishing_and_two_sided_tail_decay hEntropyBasics ε hε θ hθ hFourAux4 hW
  obtain ⟨hκ, hTwoKappaLe, sc⟩ := coupled_integer_separation_bound ε θ hε hEpsLe15 hθ (by linarith)
  set κ₁ := (ε * θ / 24) ^ 2 / 2 with hκ₁
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  have H : TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W := ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩
  obtain ⟨d0, hDecay⟩ := decay μ₁ μ₂ X lam Y mu W H
  have ex : ∃ r : ℕ, totalAbsTailProb μ₁ μ₂ X Y r ≤ θ := by
    obtain ⟨T, hT⟩ := TailDecayMoments.exists_zero_combined_tail μ₁ μ₂ X Y
    exact ⟨T, hT ▸ hθ.le⟩
  by_cases hr : Nat.find ex = 0
  · left
    apply d0
    have := Nat.find_spec ex
    rwa [hr, Nat.cast_zero] at this
  · right
    set r := Nat.find ex with hrDef
    have r1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have hlt : θ < totalAbsTailProb μ₁ μ₂ X Y ((r - 1 : ℕ) : ℝ) :=
      lt_of_not_ge (Nat.find_min ex (by omega))
    have hs := sc μ₁ μ₂ X lam Y mu W H r r1 hlt
    set R₁ := ⌈(r : ℝ) / θ⌉₊ with hR₁
    have hR1Pos : 1 ≤ R₁ := Nat.one_le_iff_ne_zero.mpr (by
      rw [hR₁]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have hE := TailDecayMoments.expect_abs_add_le_of_tail_decay μ₁ μ₂ X lam Y mu h₁ h₂ R₁ hR1Pos (fun R hR => by
      apply hDecay r R r1 (Nat.find_spec ex)
      have h1 : (r : ℝ) / θ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
      rw [div_le_iff₀ hθ] at h1
      linarith)
    refine ⟨⌈κ₁ * r⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', hs, ?_⟩
    have hc1 : (R₁ : ℝ) ≤ r / θ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hRatioGe : 1 ≤ (r : ℝ) / θ := by rw [le_div_iff₀ hθ]; linarith
    have hΔ : κ₁ * r ≤ (⌈κ₁ * r⌉₊ : ℝ) := Nat.le_ceil _
    have key : 26 * (R₁ : ℝ) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ := by
      have : 52 / (θ * κ₁) * (κ₁ * r) = 52 * (r / θ) := by field_simp
      have h3 : 52 / (θ * κ₁) * (κ₁ * r) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      linarith
    linarith


theorem CopySeparationOrVanishing.mono {ε κ₁ K₁ kappaSmall K₁' : ℝ} (h : CopySeparationOrVanishing ε κ₁ K₁) (hκ : kappaSmall ≤ κ₁) (hK : K₁ ≤ K₁') :
    CopySeparationOrVanishing ε kappaSmall K₁' := by
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  rcases h μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂ with h0 | ⟨Δ, hΔ, hp, hE⟩
  · exact Or.inl h0
  · refine Or.inr ⟨Δ, hΔ, hκ.trans hp, hE.trans ?_⟩
    have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
    nlinarith

theorem explicit_separation_estimate : ExplicitCopySeparationOrVanishing := by
  intro s ε hEpsLe15 hs1_2
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hsGeOne : 1 ≤ s := by exact_mod_cast hs1
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ (5000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (1000 * s ^ 2) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by norm_num)
  have hPowBound : 2 ^ 16 * s ^ 2 ≤ 2 ^ (1000 * s ^ 2) := by
    have hsSqGe : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hsGeOne
    calc 2 ^ 16 * s ^ 2 ≤ 2 ^ 16 * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (16 + s ^ 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (1000 * s ^ 2) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have hELower : (2 : ℝ) ^ 16 * (s : ℝ) ^ 2 ≤ E := by rw [hE]; exact_mod_cast hPowBound
  have hPowEq38 : (2 : ℝ) ^ (16000 * s ^ 2) = M ^ 3 * E := by
    rw [hM, hE, ← pow_mul, ← pow_add]; congr 1; ring
  have hFourAux4 : 1 / M ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ M := by
      rw [hM]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (5000 * s ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hInvMPos : 0 < 1 / M := by positivity
  have hW : LogLossBound ε (1 / M) := by
    have h := (explicit_log_loss_threshold_spec ε hε0 hEpsLe15).2.2
    refine h.mono ?_
    rw [hM]
    exact dyadic_le_explicit_log_loss_threshold s ε hEpsLe15 hs1_2
  have hB : CopySeparationOrVanishing ε ((ε * (1 / M) / 24) ^ 2 / 2) (52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2))) :=
    estimate_of_separation_bound finite_entropy_laws ε hε0 hEpsLe15 (1 / M) hInvMPos hFourAux4 hW
  have hκ : 1 / (1152 * (s : ℝ) ^ 2 * M ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    have e1 : ε * (1 / M) / 24 = ε / (24 * M) := by field_simp
    have e2 : (1 : ℝ) / (1152 * (s : ℝ) ^ 2 * M ^ 2) = (1 / (s : ℝ) / (24 * M)) ^ 2 / 2 := by
      field_simp; ring
    rw [e1, e2]
    gcongr
  have hCubeBound : 1152 * (s : ℝ) ^ 2 * M ^ 2 ≤ M ^ 3 * E := by
    have h1 : 1152 * (s : ℝ) ^ 2 ≤ M * E := by nlinarith
    calc 1152 * (s : ℝ) ^ 2 * M ^ 2 = (1152 * (s : ℝ) ^ 2) * M ^ 2 := by ring
      _ ≤ (M * E) * M ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M ^ 3 * E := by ring
  have h1 : 1 / (2 : ℝ) ^ (16000 * s ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    rw [hPowEq38]
    exact (one_div_le_one_div_of_le (by positivity) hCubeBound).trans hκ
  have h2 : 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ (2 : ℝ) ^ (16000 * s ^ 2) := by
    rw [hPowEq38]
    have hpos : 0 < 1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2)) := by positivity
    calc 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ 52 / (1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2))) :=
          div_le_div_of_nonneg_left (by norm_num) hpos (mul_le_mul_of_nonneg_left hκ (by positivity))
      _ = 59904 * (s : ℝ) ^ 2 * M ^ 3 := by field_simp; ring
      _ ≤ M ^ 3 * E := by nlinarith [pow_pos (lt_of_lt_of_le one_pos hM1) 3]
  exact @CopySeparationOrVanishing.mono ε _ _ _ _ hB h1 h2

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
