/- Reading edition
Defines threshold splitting of profiles, proves preservation of uniform bounds and
establishes the shift chain condition for original and split coordinate families.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.Zeta.U.UniformApproxFromWeightedApprox
public import P.ZeroEstimates.T.ThresholdProfileSplit
public import P.ZeroEstimates.W.WeightCalculusForApproximations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.ProfileSplitting

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def splitProfiles {σ : Type} (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    Nat.Primes → (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ) (fun α j μ => a P (α, i.2) j μ - θ) i.1

omit [IsGalois ℚ L] in
theorem uniform_bounds_split_profiles {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    HasUniformProfileBounds ω S n (splitProfiles a θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · obtain ⟨hst, -⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hst (α, τ)
    · refine ⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => ?_⟩
      funext μ
      simp [splitProfiles, hz i hi]
    · refine ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => ?_⟩
      funext μ
      simp [splitProfiles, hz i hi]
  · obtain ⟨-, hb⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ i μ
    · exact (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans (hb (α, τ) i μ)
    · exact (NNReal.coe_le_coe.mpr tsub_le_self).trans (hb (α, τ) i μ)
  · have e : Fintype.card ((σ ⊕ σ) × (L ≃ₐ[ℚ] L)) = 2 * Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]; ring
    rw [e]; push_cast; exact hσ

open Classical in
theorem shift_chain_of_modulus_bounds {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} (hS : 1 ≤ S) (hω : w.Support2 ω) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (hPowLe23 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α)
    (hEventually17 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {X : ∀ α, SampleDomain → ResidueVector w.D (q α)} (hX : Uniform2 fun o α => X α o) :
    w.ShiftChainCondition ω S n a (scaledComponent w X) := by
  obtain ⟨hA, hcard, hACondition⟩ := ha
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (scaledComponent w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • lift2 (w.galoisConjugateBasis 1) (X α.1 o) = α.2 • lift2 (w.galoisConjugateBasis 1) (X α.1 o')
      rw [h']⟩
  refine ⟨hV, hcard, fun P hP => ⟨(hA P hP).1, (hA P hP).2, hACondition P hP, ?_⟩⟩
  have hSp : P ∈ w.SubFamily := hω (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with hQEq5
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ α, Q ≤ q α := fun α => max_le (hPowLe23 α P hP) (Nat.ceil_le.2 (hEventually17 α P hP))
  obtain ⟨E, hE⟩ := w.exists_conjugates_near_residues hSp n Q hPQ hQ X hX
  have hQPos : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have hCardPPowSPowLeQ : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hCardPPowDivQLe : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ tau2 S := by
    rw [div_le_iff₀ hQPos, ZeroEstimates.tau2, inv_pow]
    have hSPowPos2 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left hCardPPowSPowLeQ (inv_nonneg.2 hSPowPos2.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans hCardPPowDivQLe

open Classical in
theorem shift_chain_split_profiles {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.SizeParams ω S n q) (hq' : w.SizeParams ω S n q') (hqScaledLe : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (hEventually17 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {Z : SampleDomain → (α : σ) → ResidueVector w.D (q α)} {X' : SampleDomain → (α : σ) → ResidueVector w.D (q' α)} (hPairZXPrime : Uniform2 (pair2 Z X')) :
    w.ShiftChainCondition ω S n (splitProfiles a θ) (scaledComponent w fun γ o => Split2.pairFamily Z X' γ o) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hSPowPos2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hSumElimLower : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ := by
    rintro (α | α) P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := hEventually17 α P hP
        _ = q' α * 1 := (mul_one _).symm
        _ ≤ q' α * S ^ 20 := mul_le_mul_of_nonneg_left hSPowPos2 h0
        _ ≤ q α := hqScaledLe α
    · exact hEventually17 α P hP
  have hSumElimCondition : w.SizeParams ω S n (Sum.elim q q') := fun γ => by
    cases γ with
    | inl α => exact hq α
    | inr α => exact hq' α
  have hPowLe23 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ P hP => by
    have hf := (hSumElimCondition γ).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have hPPowPos := pow_pos hP0 n
    have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by
      calc ((P : ℕ) : ℝ) ^ n = ((P : ℕ) : ℝ) ^ n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := mul_le_mul_of_nonneg_left (by linarith) hPPowPos.le
        _ = 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by ring
    have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((Sum.elim q q' γ : ℕ) : ℝ) := by
      push_cast; exact h4.trans hf
    exact_mod_cast h5
  have hU : Uniform2 fun o γ => Split2.pairFamily Z X' γ o := Split2.nondegenerate_pairFamily hPairZXPrime
  convert shift_chain_of_modulus_bounds (σ := σ ⊕ σ) (a := splitProfiles a θ) (q := Sum.elim q q')
    (X := fun γ o => Split2.pairFamily Z X' γ o) hS hreg.2.1 (uniform_bounds_split_profiles ha hσ θ) hPowLe23 hSumElimLower (by convert hU)

end ZetaTheory.GridApproximation.ProfileSplitting
