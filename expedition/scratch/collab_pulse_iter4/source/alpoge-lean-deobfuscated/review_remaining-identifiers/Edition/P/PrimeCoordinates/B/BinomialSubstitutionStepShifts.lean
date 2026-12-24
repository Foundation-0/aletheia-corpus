/- Reading edition
Shows that substituting binomial coefficient sequences into a grading shifts step
subspaces down by n/p^j, and transfers such shift bounds for one binomial shape to two
related shapes.
-/

module

public import P.PrimeCoordinates.P.ProjectiveTripleCompatibilityDefs
public import P.PrimeCoordinates.G.GradedSL2ModelData
import P.PrimeCoordinates.P.ProjectiveTripleFiberDistance
import P.PrimeCoordinates.B.BinomialEndomorphismShiftBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem IsProjectiveTripleExtension.localPairScore {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (ha : hasAtomlessProjectiveLaws p L) (j : ℕ)
    (G : IntegerGrading M)
    (hG : ∀ i : ℤ, G.upperTail i = (L (0 : K)).step (i / p ^ j) ∧
      G.lowerTail i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) ≤
      (L (1 : K)).step (β - n / p ^ j) := by
  have h0 := FiltrationSteps.projective_embedding_zero (K := K) p
  have a0 : ∀ a, (L (0 : K)).extendedGroupLaw {a} = 0 := fun a => by rw [← h0]; exact ha _ a
  have o := hL.of_equiv2 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  rw [h0, FiltrationSteps.projective_embedding_infty] at o
  let S : FiltrationSteps.AffineWeightedSystem M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => o.isCompl_step_of_no_atom (a0 a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.localPairScore p rfl a0 (v := (1, 1)) (by simp) (FiltrationSteps.dist_genericFiber_le p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem binomial_step_bounds_extend (G : IntegerGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K 1 1 n)) ≤ P (j - n) :=
  ⟨FiltrationSteps.neg_choose_shift_bound G anti h, FiltrationSteps.pos_shift_choose_shift_bound G h⟩
end AuxiliaryTheory.PrimeCoordinates
