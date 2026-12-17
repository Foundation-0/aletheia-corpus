/- Reading edition
Factors the shift through auxiliary indices, proves nondegeneracy of the shifted
coordinate, and bounds the probability that integer lifting fails to preserve the shift.
-/

module
public import P.AuxiliaryBounds.D.DistinguishedCoordinateTransvections
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers)

def auxiliaryValueAtIndex (θ : Grid) : ResidueVector w.D (AlgNumbers (.inr frame4.j)) :=
  open Classical in if h : ∃ o, frame4.T₁ o = θ then frame4.U (.inr frame4.j) h.choose else 0

theorem auxiliary_value_at_observed_index (o : SampleDomain) : auxiliaryValueAtIndex frame4 (frame4.T₁ o) = frame4.U (.inr frame4.j) o := by
  have h : ∃ o', frame4.T₁ o' = frame4.T₁ o := ⟨o, rfl⟩
  unfold auxiliaryValueAtIndex
  rw [dif_pos h]
  exact frame4.mono36 frame4.j _ _ h.choose_spec

def shiftAtIndices (v : ℤ) (θ : Nodes × Grid) : ResidueVector w.D N :=
  coordReduce (w.galoisConjugateBasis 1) N ((v : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (auxiliaryValueAtIndex frame4 θ.2))

theorem shiftedX_eq (v : ℤ) : shiftedX frame4 v = fun o => frame4.X o + shiftAtIndices frame4 v (frame4.T₀ o, frame4.T₁ o) := by
  funext o
  simp only [shiftedX, Setup2.shiftByIntegralVector, shiftByElement, shiftAtIndices, Setup2.galoisIntegerLift, auxiliary_value_at_observed_index]

theorem nondegenerate_shifted_x (v : ℤ) : Uniform2 (shiftedX frame4 v) := by
  have h : Uniform2 (pair2 frame4.X fun o => (frame4.T₀ o, frame4.T₁ o)) := frame4.exists_uniform_multiplier_of_lifts
  rw [shiftedX_eq]
  exact (h.pair_add_comp_left (shiftAtIndices frame4 v)).of_pair_left

theorem max_coord_abs_int_mul_integer_lift_le {D O : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (v : ℤ) {k : ℕ} (hWitness : |v| ≤ (k : ℤ) + 2) (x : ResidueVector D q) :
    maxCoordAbs b ((v : O) * lift2 b x) ≤ (k + 2) * q := by
  unfold maxCoordAbs
  refine Finset.sup_le fun i _ => ?_
  have hrep : b.repr ((v : O) * lift2 b x) i = v * ((x i).val : ℤ) := by
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, lift2, b.repr_sum_self]
  rw [hrep, Int.natAbs_mul, Int.natAbs_natCast]
  have h0 : (v.natAbs : ℤ) ≤ k + 2 := by rw [Int.natCast_natAbs]; exact hWitness
  have h1 : v.natAbs ≤ k + 2 := by omega
  have h2 : (x i).val ≤ q := (ZMod.val_lt (x i)).le
  exact Nat.mul_le_mul h1 h2

theorem shifted_integer_lift_error_le (v : ℤ) {k : ℕ} (hWitness : |v| ≤ (k : ℤ) + 2) :
    prob (fun o => w.galoisIntegerLift 1 (shiftedX frame4 v) o ≠ w.galoisIntegerLift 1 frame4.X o + (v : 𝓞 L) * w.galoisIntegerLift 1 (frame4.U (.inr frame4.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * AlgNumbers (.inr frame4.j) : ℕ)) : ℝ) / N := by
  have h : Uniform2 (pair2 frame4.X fun o => (frame4.T₀ o, frame4.T₁ o)) := frame4.exists_uniform_multiplier_of_lifts
  have hi : Indep frame4.X fun o => (v : 𝓞 L) * w.galoisIntegerLift 1 (frame4.U (.inr frame4.j)) o := by
    refine FiniteProbability.indep_of_determined_right h.linear_independent_of_cover fun o o' hPairEq => ?_
    have h1 : frame4.T₁ o = frame4.T₁ o' := congrArg Prod.snd hPairEq
    have h2 := frame4.mono36 frame4.j o o' h1
    simp only [Setup2.galoisIntegerLift, h2]
  exact prob_integerLift_shift_ne_le (w.galoisConjugateBasis 1) h.of_pair_left hi fun o => max_coord_abs_int_mul_integer_lift_le (w.galoisConjugateBasis 1) v hWitness _

end ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
