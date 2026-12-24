/- Reading edition
Establishes residue approximation bounds for number field transvections, allows larger
approximation tolerances, and derives the shift chain condition from primewise residue
estimates.
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.S.ShiftedLiftResidueApproximation
public import P.AuxiliaryBounds.S.ShearResidueApproximationChains

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace ShearApproximation2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem gather_at_eq_reduction {w : Setup2 L} {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) (a : 𝓞 L) :
    w.primePowerReduction P n a = w.reduction_exists P hP n a := by
  unfold Setup2.primePowerReduction
  rw [dif_pos hP]
  rfl

theorem has_mono_of_eq_on_support {σ : Type} [Fintype σ] [DecidableEq σ] {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hab : ∀ P ∈ ω.S, a P = b P) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {B B' e e' : ℝ} (hB : B ≤ B') (he : e ≤ e') (h : w.Has2 ω S n a β q B e) :
    w.Has2 ω S n b β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hFCond, hfe, hf⟩ := h X hX
  refine ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, hFCond, hfe.trans he, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem exists_nondegenerate_loc_pair (w : Setup2 L) (q₁ modBound : ℕ) [NeZero q₁] [NeZero modBound] :
    ∃ (X : SampleDomain → ResidueVector w.D q₁) (Y : SampleDomain → ResidueVector w.D modBound), Uniform2 (pair2 X Y) ∧ Loc (pair2 X Y) := by
  exact exists_nondegenerate_local_pair (D := w.D) q₁ modBound

theorem nondegenerate_shear {w : Setup2 L} {β : L ≃ₐ[ℚ] L} {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound] {X : SampleDomain → ResidueVector w.D q₁}
    {Y : SampleDomain → ResidueVector w.D modBound} (h : Uniform2 (pair2 X Y)) (k : ℤ) :
    Uniform2 (w.shiftByIntegralVector β X fun o => (k : 𝓞 L) * w.galoisIntegerLift β Y o) := by
  exact nondegenerate_shift_mul (w.galoisConjugateBasis β) h (k : 𝓞 L)

theorem loc_integer_lift_shear {w : Setup2 L} {β : L ≃ₐ[ℚ] L} {q₁ modBound : ℕ} {X : SampleDomain → ResidueVector w.D q₁} {Y : SampleDomain → ResidueVector w.D modBound}
    (h : Loc (pair2 X Y)) (k : ℤ) : Loc (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => (k : 𝓞 L) * w.galoisIntegerLift β Y o)) := by
  exact loc_lift_shift_mul (w.galoisConjugateBasis β) h (k : 𝓞 L)

theorem shear_bounds_of_six {w : Setup2 L} {β : L ≃ₐ[ℚ] L} {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound] {X : SampleDomain → ResidueVector w.D q₁}
    {Y : SampleDomain → ResidueVector w.D modBound} (hXY : Uniform2 (pair2 X Y)) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {E₆ E' : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 (pair2 E₆ E')) {τ : ℝ}
    (hτ : prob (fun ω => E₆ ω ≠ w.primePowerReduction P n (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o) ω)) +
      prob (fun ω => E' ω ≠ w.primePowerReduction P n (w.galoisIntegerLift β Y ω)) + 12 * Fintype.card w.D * (modBound : ℝ) / q₁ ≤ τ)
    (v : ℕ) (hWitness : v ≤ 6) :
    w.Bounds5 P n τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod ((P : ℕ) ^ n)) * E' ω)
      (fun _ => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => ((v : ℤ) : 𝓞 L) * w.galoisIntegerLift β Y o)) := by
  have hrd := gather_at_eq_reduction hP n
  have h := residueApprox_shift_of_le (w.galoisConjugateBasis β) hXY (w.reduction_exists P hP n) hE (τ := τ) (by simpa only [hrd] using hτ) v hWitness
  unfold Setup2.Bounds5
  simp only [hrd]
  exact h

theorem shear_two_bounds_and_indep {w : Setup2 L} {β : L ≃ₐ[ℚ] L} {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound] {X : SampleDomain → ResidueVector w.D q₁}
    {Y : SampleDomain → ResidueVector w.D modBound} (hXY : Uniform2 (pair2 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) (hSp : P ∈ w.SubFamily)
    {E₆ E' : SampleDomain → ZMod ((P : ℕ) ^ 1)} (hE : Uniform2 (pair2 E₆ E'))
    (hind : Indep E' (pair2 (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o)) E₆)) {τ : ℝ}
    (hτ : prob (fun ω => E₆ ω ≠ w.primePowerReduction P 1 (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o) ω)) +
      prob (fun ω => E' ω ≠ w.primePowerReduction P 1 (w.galoisIntegerLift β Y ω)) + 12 * Fintype.card w.D * (modBound : ℝ) / q₁ ≤ τ) :
    w.Bounds5 P 1 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o))
          (fun (_ : Unit) => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => (((2 : ℕ) : ℤ) : 𝓞 L) * w.galoisIntegerLift β Y o))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (pair2 (fun o (_ : Unit) => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o) o)
          (fun o (_ : Unit) => E₆ o)) := by
  have hrd := gather_at_eq_reduction hSp 1
  have h := residueApprox_two_with_indep (w.galoisConjugateBasis β) hXY hP (w.reduction_exists P hSp 1) hE hind (τ := τ) (by simpa only [hrd] using hτ)
  refine ⟨?_, h.2⟩
  unfold Setup2.Bounds5
  simp only [hrd]
  exact h.1

theorem bounds_left_of_sum_elim {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : Setup2 L}
    {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ} {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)}
    {E' : σ' → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : σ → SampleDomain → 𝓞 L} {V' : σ' → SampleDomain → 𝓞 L}
    (h : w.Bounds5 P n τ (Sum.elim E E') (Sum.elim V V')) : w.Bounds5 P n τ E V := by
  exact residueApprox_sum_left (f := fun a => w.primePowerReduction P n a) h

theorem shift_chain_of_primewise_bounds {σ : Type} [Fintype σ] [DecidableEq σ] {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S n a) {V : σ → SampleDomain → 𝓞 L} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V) : w.ShiftChainCondition ω S n a V := by
  exact ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

end ShearApproximation2

end ZeroEstimates.Field.Quantitative2
