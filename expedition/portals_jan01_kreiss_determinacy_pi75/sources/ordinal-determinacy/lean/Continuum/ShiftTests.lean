import Continuum.ShiftRecovery
import Continuum.RestrictedSplit
import Continuum.SameCanonical
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open CanonicalContinuum.Reuse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Successor UniversalDet.Companion
open UniversalDet.Foundations UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Referee CanonicalContinuum.Algebras
local notation "Ord" => UniversalDet.Ord
variable {Ω : Cardinal.{0}} {α β γ : Ord} {V W U D K A B C G P R H Q T : Z}
variable {high : Bool} {f g : Form (Fin 1)} {χ : Form (Fin 2)}
local notation "J₁" => Expanded.carrier (Berkeley.N V)


/- Recover the common games as in Algebras.comparison93. -/
variable {ψ : Form (Fin 1)}
local notation "L" => Expanded.carrier (Berkeley.N V)
local notation "A₁" => extension D G
local notation "A₂" => extension D H
theorem comparison93 (p : Pair91 high V U α β γ ψ g D G P T H Q R)
    (u : Weak.Universal L) (r : Recognizes V A₂ χ) :
    Recovered V D A₂ ∧
    (UniversalOD A₁ ∧ UniversalOD A₂ ↔ Psi D) ∧
    (∀ X ∈ L, X.Nonempty → ∀ A, IsPayoff L X A →
      ∀ i, (Wins V X A i ↔ Wins A₁ X A i) ∧ (Wins V X A i ↔ Wins A₂ X A i)) ∧
    ((∀ η : UniversalDet.Ord, η.toZFSet ∈ D → 0 < η →
      ∀ A, IsPayoff D η.toZFSet A → OD D A → A ∈ L) → UniversalOD A₁ ∧ UniversalOD A₂) := by
  have t : Terminal V D A₂ (Long.targetWidth high α β) :=
    ⟨p.count,p.large,p.exactGround,p.before,p.comparison.right,u⟩
  have z := recover93 t p.longLists r
  refine ⟨z,(p.link.exact z.ground).1,?_,fun k => p.link.psi (z.test.mp (t.membership k))⟩
  intro X x n A a i
  have w := (z.games X x n A a).2.2 i
  have b := (p.link.verdicts (t.sub x) (t.sub a.1)).1 i
  exact ⟨w.trans b.symm,w⟩


open CanonicalContinuum.Reflection CanonicalContinuum.Reflection.Bounds
local notation "B₁" => extension D H
variable {ζ ξ : Form (Fin 1)}
theorem bounded_long (p : Pair91 true V U α β γ ζ ξ D G P R H Q T)
    (mm : MMPlusPlus V α) :
    Next B₁ Ordinal.omega0 α ∧ Next B₁ α β ∧ Restricted B₁ α β ∧ BoundedFormula B₁ α.toZFSet β.toZFSet := by
  have y : ListsFrom D V β := p.before
  have z : ListsFrom D B₁ β := p.longLists
  have o := (p.second.above p.outer.1 p.first.mem).le
  have l := Bounds.transfer y z o mm
  have i := (Bounds.below y o).1
  exact ⟨l.1,(z.successor i o).mp ((y.successor i o).mpr p.second),l,
    (bounded_iff z.outer.1 p.comparison.right.count l.1.mem).mpr l⟩



end
end CanonicalContinuum.Flat.Shift
