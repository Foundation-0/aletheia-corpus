/- Reading edition
Constructs nondegenerate prime-power approximations of Galois integer lifts and bounds
their disagreement with transvections by bounded shifts or a second lifted variable.
-/

module
public import P.AuxiliaryBounds.N.NearResiduesCountingFacts
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_gather_transvection_bound (w : Setup2 L) {q : ℕ} [NeZero q] {β : L ≃ₐ[ℚ] L} {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X)
    {Δ : Type} {Z : SampleDomain → Δ} (hXZ : Indep X Z) (integerShift : Δ → 𝓞 L) {b : ℝ}
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * (maxCoordAbs (w.galoisConjugateBasis β) (integerShift c) : ℝ) ≤ b) {P : Nat.Primes} (hP : P ∈ w.SubFamily)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 E ∧ Indep E Z ∧
      prob (fun o => E o ≠ w.primePowerReduction P n (w.galoisIntegerLift β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      prob (fun o => E o + w.primePowerReduction P n (integerShift (Z o)) ≠ w.primePowerReduction P n (w.galoisIntegerLift β (w.shiftByIntegralVector β X (integerShift ∘ Z)) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + b / q := by
  obtain ⟨E₀, hResidue10⟩ := Setup2.exists_nondegenerate_mod_approx2 w hP (n := n) (β := β) hX
  obtain ⟨E, hECondition2, hIndep47, hErrLe10⟩ := TowerApproximation.exists_indep_coupling_le_error (V := fun o => w.primePowerReduction P n (w.galoisIntegerLift β X o)) hXZ
    (fun ω ω' h => by simp only [Setup2.galoisIntegerLift, h]) hResidue10.1
  have hIndepEZ : Indep E Z := FiniteProbability.indep_of_determined_left (Y := E) hIndep47 (fun ω ω' h => congrArg Prod.fst h)
  have hE : prob (fun o => E o ≠ w.primePowerReduction P n (w.galoisIntegerLift β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans hErrLe10 hResidue10.2
  refine ⟨E, hECondition2, hIndepEZ, hE, ?_⟩
  obtain ⟨basePoint⟩ : Nonempty SampleDomain := inferInstance
  have hd : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_slotIndex
  have hb : 0 ≤ b := le_trans (by positivity) (hκ (Z basePoint))
  have hB : ∀ o, maxCoordAbs (w.galoisConjugateBasis β) ((integerShift ∘ Z) o) ≤ ⌊b / Fintype.card w.D⌋₊ := fun o =>
    Nat.le_floor (by rw [le_div_iff₀ hd, mul_comm]; exact hκ (Z o))
  have hCardFloorLe : (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ b := by
    have h1 := Nat.floor_le (div_nonneg hb hd.le)
    calc (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ Fintype.card w.D * (b / Fintype.card w.D) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = b := by field_simp
  have hw := prob_integerLift_shift_ne_le (w.galoisConjugateBasis β) hX (t := integerShift ∘ Z)
    (FiniteProbability.indep_of_determined_right (Y := integerShift ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h])) hB
  have hw' := le_trans hw (div_le_div_of_nonneg_right hCardFloorLe (Nat.cast_nonneg q))
  refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => E o ≠ w.primePowerReduction P n (w.galoisIntegerLift β X o))
    (C := fun o => lift2 (w.galoisConjugateBasis β) (shiftByElement (w.galoisConjugateBasis β) (X o) ((integerShift ∘ Z) o)) ≠ lift2 (w.galoisConjugateBasis β) (X o) + (integerShift ∘ Z) o) ?_)
    (add_le_add hE hw')
  intro o hB' hC hA
  apply hA
  push_neg at hB' hC
  simp only [Setup2.galoisIntegerLift, Setup2.shiftByIntegralVector, Function.comp_apply] at hB' hC ⊢
  rw [hC, hB']
  simp only [w.prime_power_reduction_eq_of_mem hP, map_add]

theorem exists_pair_gather_transvection_bound (w : Setup2 L) {q q' : ℕ} [NeZero q] [NeZero q'] {β : L ≃ₐ[ℚ] L}
    {X : SampleDomain → ResidueVector w.D q} {Y' : SampleDomain → ResidueVector w.D q'} (hXY : Uniform2 (pair2 X Y')) {P : Nat.Primes} (hP : P ∈ w.SubFamily)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E couplingY : SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 (pair2 E couplingY) ∧
      prob (fun o => E o ≠ w.primePowerReduction P n (w.galoisIntegerLift β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      prob (fun o => couplingY o ≠ w.primePowerReduction P n (w.galoisIntegerLift β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' ∧
      prob (fun o => E o + couplingY o ≠ w.primePowerReduction P n (w.galoisIntegerLift β (w.shiftByIntegralVector β X (w.galoisIntegerLift β Y')) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q := by
  obtain ⟨hX, hY, hIndep⟩ := nondegenerate_pair_iff.1 hXY
  obtain ⟨F₀, hF₀⟩ := Setup2.exists_nondegenerate_mod_approx2 w hP (n := n) (β := β) hY
  obtain ⟨couplingY, hEhatDist, hEhatIndep, hCouplingError⟩ := TowerApproximation.exists_indep_coupling_le_error (V := fun o => w.primePowerReduction P n (w.galoisIntegerLift β Y' o))
    hIndep.symm (fun ω ω' h => by simp only [Setup2.galoisIntegerLift, h]) hF₀.1
  obtain ⟨E₀, hResidue10⟩ := Setup2.exists_nondegenerate_mod_approx2 w hP (n := n) (β := β) hX
  obtain ⟨E, hECondition2, hIndep47, hErrLe10⟩ := TowerApproximation.exists_indep_coupling_le_error (V := fun o => w.primePowerReduction P n (w.galoisIntegerLift β X o))
    hEhatIndep.symm (fun ω ω' h => by simp only [Setup2.galoisIntegerLift, h]) hResidue10.1
  have hind : Indep E couplingY :=
    FiniteProbability.indep_of_determined_right (Y := couplingY) (FiniteProbability.indep_of_determined_left (Y := E) hIndep47 (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : prob (fun o => E o ≠ w.primePowerReduction P n (w.galoisIntegerLift β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans hErrLe10 hResidue10.2
  have hMismatchBound : prob (fun o => couplingY o ≠ w.primePowerReduction P n (w.galoisIntegerLift β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' :=
    le_trans hCouplingError hF₀.2
  refine ⟨E, couplingY, nondegenerate_pair_iff.2 ⟨hECondition2, hEhatDist, hind⟩, hE, hMismatchBound, ?_⟩
  have hw := prob_integerLift_shift_ne_le (w.galoisConjugateBasis β) hX (t := w.galoisIntegerLift β Y')
    (FiniteProbability.indep_of_determined_right (Y := w.galoisIntegerLift β Y') hIndep (fun ω ω' h => by simp only [Setup2.galoisIntegerLift, h]))
    (B := q') (fun o => w.maxCoordAbs_integerLift_le β (Y' o))
  have h2 : prob (fun o => couplingY o ≠ w.primePowerReduction P n (w.galoisIntegerLift β Y' o) ∨
      lift2 (w.galoisConjugateBasis β) (shiftByElement (w.galoisConjugateBasis β) (X o) (w.galoisIntegerLift β Y' o)) ≠ lift2 (w.galoisConjugateBasis β) (X o) + w.galoisIntegerLift β Y' o) ≤
      (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q :=
    le_trans (FiniteProbability.event_measure_le_add_of_imp_or (fun o h1 h2 h => h.elim h1 h2)) (add_le_add hMismatchBound hw)
  refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => E o ≠ w.primePowerReduction P n (w.galoisIntegerLift β X o))
    (C := fun o => couplingY o ≠ w.primePowerReduction P n (w.galoisIntegerLift β Y' o) ∨
      lift2 (w.galoisConjugateBasis β) (shiftByElement (w.galoisConjugateBasis β) (X o) (w.galoisIntegerLift β Y' o)) ≠ lift2 (w.galoisConjugateBasis β) (X o) + w.galoisIntegerLift β Y' o) ?_) ?_
  · intro o hB hC hA
    apply hA
    push_neg at hB hC
    simp only [Setup2.galoisIntegerLift, Setup2.shiftByIntegralVector] at hB hC ⊢
    rw [hC.2, hB, hC.1]
    simp only [w.prime_power_reduction_eq_of_mem hP, map_add]
  · linarith

end ZeroEstimates.Field.Quantitative2
