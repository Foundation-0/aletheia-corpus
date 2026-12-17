/- Reading edition
Expresses the distinguished shift through observed indices, establishes nondegeneracy, and
bounds the probability that its integer lift differs from the expected sum.
-/

module
public import P.ZeroEstimates.D.DistinguishedCoordinateShift
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers)

def auxiliaryValueAtIndex (θ : indexType2) : ResidueVector w.D (AlgNumbers (.inr transfer16.j)) :=
  open Classical in if h : ∃ o, transfer16.T₁ o = θ then transfer16.U (.inr transfer16.j) h.choose else 0

theorem auxiliary_value_at_observed_index (o : SampleDomain) : auxiliaryValueAtIndex transfer16 (transfer16.T₁ o) = transfer16.U (.inr transfer16.j) o := by
  have h : ∃ o', transfer16.T₁ o' = transfer16.T₁ o := ⟨o, rfl⟩
  unfold auxiliaryValueAtIndex
  rw [dif_pos h]
  exact transfer16.factorsThrough transfer16.j _ _ h.choose_spec

def shiftAtIndices (v : ℤ) (θ : bound12 × indexType2) : ResidueVector w.D N :=
  coordReduce (w.galoisConjugateBasis 1) N ((v : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (auxiliaryValueAtIndex transfer16 θ.2))

theorem shiftedX_eq (v : ℤ) : shiftedX transfer16 v = fun o => transfer16.X o + shiftAtIndices transfer16 v (transfer16.T₀ o, transfer16.T₁ o) := by
  funext o
  simp only [shiftedX, Setup2.shiftByIntegralVector, shiftByElement, shiftAtIndices, Setup2.galoisIntegerLift, auxiliary_value_at_observed_index]

theorem nondegenerate_shifted_pair (v : ℤ) : Uniform2 (shiftedX transfer16 v) := by
  have h : Uniform2 (pair2 transfer16.X fun o => (transfer16.T₀ o, transfer16.T₁ o)) := transfer16.exists_uniform_multiplier_of_lifts
  rw [shiftedX_eq]
  exact (h.pair_add_function_of_snd (shiftAtIndices transfer16 v)).toPaired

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
    prob (fun o => w.galoisIntegerLift 1 (shiftedX transfer16 v) o ≠ w.galoisIntegerLift 1 transfer16.X o + (v : 𝓞 L) * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * AlgNumbers (.inr transfer16.j) : ℕ)) : ℝ) / N := by
  have h : Uniform2 (pair2 transfer16.X fun o => (transfer16.T₀ o, transfer16.T₁ o)) := transfer16.exists_uniform_multiplier_of_lifts
  have hi : Indep transfer16.X fun o => (v : 𝓞 L) * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o := by
    refine FiniteProbability.indep_of_determined_right h.linear_independent_of_cover fun o o' hPairEq => ?_
    have h1 : transfer16.T₁ o = transfer16.T₁ o' := congrArg Prod.snd hPairEq
    have h2 := transfer16.factorsThrough transfer16.j o o' h1
    simp only [Setup2.galoisIntegerLift, h2]
  exact prob_integerLift_shift_ne_le (w.galoisConjugateBasis 1) h.toPaired hi fun o => max_coord_abs_int_mul_integer_lift_le (w.galoisConjugateBasis 1) v hWitness _

end ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
