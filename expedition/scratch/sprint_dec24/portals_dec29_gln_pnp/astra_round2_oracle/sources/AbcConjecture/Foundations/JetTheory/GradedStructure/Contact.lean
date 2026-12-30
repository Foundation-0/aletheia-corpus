module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Tripod
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs
import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.IntegerLabels
import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.LoweringEndomorphisms

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan Matrix
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem Tripod.contact {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) (ha : Atomless p L) (j : ℕ) (G : IntGrading M)
    (hG : ∀ i : ℤ, G.ge i = (L (0 : K)).step (i / p ^ j) ∧ G.lt i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).mapEnd (G.fn (binomFn K (-1) (-1) n)) ≤ (L (1 : K)).step (β - n / p ^ j) := by
  have opp : Fil.Opp (L (0 : K)) (L OnePoint.infty) :=
    TripodContact.rat_zero (K := K) p ▸ hL.opp (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀ : ∀ a, (L (0 : K)).law {a} = 0 := TripodContact.rat_zero (K := K) p ▸ ha (0 : ZMod p)
  let S : TripodContact.ComplementaryFiltrationTriple M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => FiniteLengthSystem.isCompl_step opp (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.contact p rfl ha₀ (v := (1, 1)) (by simp) (TripodContact.dist_fib_le p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem contact_of_contact (G : IntGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).mapEnd (G.fn (binomFn K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).mapEnd (G.fn (binomFn K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).mapEnd (G.fn (binomFn K 1 1 n)) ≤ P (j - n) :=
  ⟨TripodContact.lowers_pascal G anti h, TripodContact.lowers_inv G h⟩
end AbcFoundations.JetTheory
