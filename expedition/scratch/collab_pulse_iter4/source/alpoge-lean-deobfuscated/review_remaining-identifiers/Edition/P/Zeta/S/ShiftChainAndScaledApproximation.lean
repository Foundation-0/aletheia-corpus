/- Reading edition
Derives a shift chain condition from large moduli and nondegenerate data, and shows
uniform approximation for a weight family scales by a constant c with bound cB and error
ce + 1/S.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.Q.QuantitativeApproximationPredicates
public import P.ZeroEstimates.Q.QuantitativeProfileCombination
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.UniformApproxTransfer

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.GridApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem shiftChainCondition_of_large_moduli {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} (hS : 1 ≤ S) (hω : w.Support2 ω) {n : ℕ} {σ : Type}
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
    have hSPow3 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left hCardPPowSPowLeQ (inv_nonneg.2 hSPow3.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans hCardPPowDivQLe

open Classical in
theorem hasUniformApprox_smul {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : HasUniformProfileBounds ω S n (c • a)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.SizeParams ω S n q)
    (hEventually17 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : HasUniformApprox w ω S n a q B e) :
    HasUniformApprox w ω S n (c • a) q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hPowLe23 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α := fun α P hP => by
    have hQAtPrime := (hq α).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have hPPowPos := pow_pos hP0 n
    have hSPow3 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by push_cast; nlinarith
    exact_mod_cast this
  intro X hX
  exact Setup2.HasWeightedApprox.smul hreg (shiftChainCondition_of_large_moduli hS hreg.2.1 ha hPowLe23 hEventually17 hX) hc (shiftChainCondition_of_large_moduli hS hreg.2.1 hca hPowLe23 hEventually17 hX)
    hB he hce (h X hX)

end ZetaTheory.GridApproximation.UniformApproxTransfer
