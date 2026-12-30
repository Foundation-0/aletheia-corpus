import AbcConjecture.NumberFields.Effective.FiltrationSteps.Defs
import AbcConjecture.Foundations.Places.FiltrationHeights
import AbcConjecture.Foundations.Places.MergeDefects
import AbcConjecture.Foundations.Places.FiberBounds.Contact
import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation
import AbcConjecture.Foundations.HarderNarasimhan.FrobeniusContact.HasseDerivatives
import AbcConjecture.Foundations.JetTheory.Projections
import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.FiltrationCut

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone

variable {A : Arith} (d : Degree A)

def Phi (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.bAt q T n

def TwistedHeight₂ (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def iotaOff (A : Arith) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  Steps.iotaAt A U U' - Real.log q * A.supDef q U U'

def Tot {k : ℕ} (E : IntegerNodeData A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.fib (0, 1)) + 186 * (E.RR : ℝ) ^ 2 * Real.log (2 * E.H * E.RR)

abbrev mvS (A : Arith) (g : GG Name) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

def IsRenamingAwayFrom (I : Finset Name) (g : GG Name) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure Slope (A : Arith) (I : Finset Name) (Φ : A.M.F → ℝ) (Rm : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.Fin' y → A.Fin' z → HarderNarasimhan.IsIntegerLabel y Rm → HarderNarasimhan.IsIntegerLabel z Rm → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, IsRenamingAwayFrom I g → A.Fin' y → HarderNarasimhan.IsIntegerLabel y Rm → Φ y - a' * nrm y.ctr ≤ Φ (A.toLeveledPartitionPartyModel.mv g y)
  le : ∀ y, A.Fin' y → HarderNarasimhan.IsIntegerLabel y Rm → Φ y ≤ a * nrm y.ctr

end AbcNumberFields.E.Exact
