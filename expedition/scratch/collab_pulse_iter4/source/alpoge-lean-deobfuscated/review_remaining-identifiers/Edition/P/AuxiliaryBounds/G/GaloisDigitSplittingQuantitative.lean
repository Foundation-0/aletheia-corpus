/- Reading edition
Extends digit splitting to vectors over a number field basis at a good prime power,
producing uniform independent coarse digits and decoders whose disagreement probability is
bounded by the prime power over q.
-/

module
public import P.AuxiliaryBounds.D.DigitSplittingAndPrescribedLifts
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem exists_independent_residue_decoder (w : Setup2 L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → SampleDomain → ResidueVector w.D (q α)} (hX : Uniform2 fun o α => X α o) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (Q : (α : σ) → SampleDomain → Θ α)
      (dec : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α → ResidueVector w.D (q α)),
      (∀ α, Function.Injective (dec α)) ∧
        (∀ α e θ, w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (dec α (e, θ))) = e) ∧
        Uniform2 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, prob (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨j, hj⟩ := DigitSplitting.exists_is_unit_basis_image (w.galoisConjugateBasis β) (P : ℕ) n (w.reduction_exists P hP n)
  obtain ⟨E, Q, hU, hI, hpr⟩ := DigitSplitting.exists_splitting_of_ker_le_range (σ := σ)
    (fun c => w.reduction_exists P hP n (w.galoisConjugateBasis β c)) j hj.unit hX hDataZ hXZ hm
  refine ⟨fun α => Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)),
    fun α => (inferInstance : Fintype (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => (inferInstance : DecidableEq (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos _)⟩, 0)⟩, E, Q,
    fun α => DigitSplitting.prescribedLift (q := q α) (fun c => w.reduction_exists P hP n (w.galoisConjugateBasis β c)) j hj.unit,
    fun α => DigitSplitting.prescribedLift_injective _ j hj.unit hj.unit_spec.symm, fun α e θ => ?_, hU, hI, ?_⟩
  · rw [DigitSplitting.reduction_integerLift_eq_sum w hP n]
    exact DigitSplitting.inner_prescribedLift _ j hj.unit hj.unit_spec.symm (e, θ)
  · intro α
    exact_mod_cast hpr α

theorem shift_chain_of_integer_lifts (w : Setup2 L) {β : L ≃ₐ[ℚ] L} {ω : PrimeWeights2} {S : ℝ} (hS : 1 ≤ S) (hω : w.Support2 ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.SizeParams ω S n q) {X : (α : σ) → SampleDomain → ResidueVector w.D (q α)} (hX : Uniform2 fun o α => X α o) :
    w.ShiftChainCondition ω S n a fun α => w.galoisIntegerLift β (X α) := by
  obtain ⟨hA, hcard, hSetCond⟩ := hst
  obtain ⟨indexSet, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.of_determined (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [Setup2.galoisIntegerLift, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, hSetCond P hP, ?_⟩⟩
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have hOneLeSPow : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hPPowLeQ : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have hPowPos16 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, hTheta, tot, iN, E, Q, dec, -, hSpecA, hSpecB, -, hpr⟩ := exists_independent_residue_decoder w (β := β) hX
    (Z := fun _ : SampleDomain => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indep_of_disjoint_supports hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _))
    (hω (Finset.mem_coe.2 hP)) hPPowLeQ
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) ≃ ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Θ α) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : Uniform2 (pair2 (fun o α => E α o) (fun o α => Q α o)) := Locality.nondegenerate_comp_equiv hSpecB e
  refine ⟨E, Locality.nondegenerate_fst_of_pair hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ w.primePowerReduction P n (w.galoisIntegerLift β (X α) o)} ⊆ {o | X α o ≠ dec α (E α o, Q α o)} := by
    intro o ho heq
    apply ho
    show E α o = w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (X α o))
    rw [heq, hSpecA]
  have hQRealPos : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have hqP := (hq α).2 P hP
  calc prob (fun o => E α o ≠ w.primePowerReduction P n (w.galoisIntegerLift β (X α) o))
      ≤ prob (fun o => X α o ≠ dec α (E α o, Q α o)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ tau2 S := by
      rw [div_le_iff₀ hQRealPos, tau2, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have hPowPos16 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end ZeroEstimates.Field.Quantitative2
