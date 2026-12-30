import AbcConjecture.NumberFields.AllDegrees.Laws.TwistStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.SumMeetStatement
import AbcConjecture.Foundations.Places.MergeDefects.MergeNetworkWire

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

abbrev SubobjectWithReductionsWire (A : Host) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.pl ℓ).T.toPP.Sub Unit

instance (A : Host) : IsModularLattice (SubobjectWithReductionsWire A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

variable {A : Host}

def subobjectWithBarsWire (S : A.M.Sub Unit) : SubobjectWithReductionsWire A := (S, fun ℓ => A.B.bar ℓ S)

namespace SubobjectWithReductionsWire

def index (a : SubobjectWithReductionsWire A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.B.bar ℓ a.1) (a.2 ℓ)

structure Good (a : SubobjectWithReductionsWire A) : Prop where
  word : A.Word a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.bar ℓ a.1
  fin : LogFin (index a)

end SubobjectWithReductionsWire

def mergedSubobjectWire (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : SubobjectWithReductionsWire A :=
  Merge.conv r (fun j => subobjectWithBarsWire (Y j)) (fun j => subobjectWithBarsWire (Z j)) i

end AbcNumberFields.DegreeFree.Laws.TwistB
