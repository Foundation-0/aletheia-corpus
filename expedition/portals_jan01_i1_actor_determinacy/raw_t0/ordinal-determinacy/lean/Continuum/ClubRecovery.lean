import Continuum.ReadWorld
namespace CanonicalContinuum.Algebras
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Search.Code.Listing UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Successor UniversalDet.Companion UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Foundations.Construct
open CanonicalContinuum.Definition CanonicalContinuum.Referee
variable {V M B D K X C F S A x z J W I Y : Z} {η α β ρ : UniversalDet.Ord}
variable {ι : Type} {φ : Form (Fin 2)} {w : Form (Fin 1)}
local notation "L" => Expanded.carrier (N V)
local notation "E" => η.toZFSet
local notation "H" => sets V η.toZFSet
local notation "R" => ρ.toZFSet
variable {ℓ : Language} {Ω : Cardinal.{0}}

/-- The comparison with the auxiliary model requires a terminal
exterior or another proof of the indicated referee determinacy. -/
structure Terminal (V D B : Z) (ρ : UniversalDet.Ord) : Prop where
  small : (V : Set Z).Countable
  large : UnboundedExtendibles V
  actual : D = Long.listModel V ρ
  lists : ListsFrom D V ρ
  leg : Long.Leg D B
  weak : Weak.Universal (N V).carrier

namespace Terminal
variable (t : Terminal V D B ρ)
include t

theorem inner : Search.Code.Small.Inner V N language :=
  (Berkeley.search t.lists.outer t.small t.large Concrete.tower_theorem).canonical.toInner

theorem setup : Long.Setup V L R := Long.auxiliary t.lists.outer.1 (t.lists.sub t.lists.width)

theorem sub : L ⊆ D := by rw [t.actual]; exact t.setup.inside

theorem inside : L ⊆ B := fun _ i => t.leg.data.1 (t.sub i)

theorem plays : OldPlays L B := by
  intro X x r h
  have k := t.leg.prefixData.old _ (t.sub x) r h
  exact inner_old t.inner _ x r (t.lists.sub k)

theorem ords (η : UniversalDet.Ord) : η.toZFSet ∈ V ↔ η.toZFSet ∈ B :=
  ⟨fun i => t.inside (t.inner.ordinals _ i (isOrdinal_toZFSet _)),
    fun i => t.lists.sub ((t.leg.data.2.1 _).mp i)⟩

theorem sides : ClubGame.Sides L V B := by
  intro X x n A a
  rcases t.weak X x n A a with f|s
  · exact ⟨_,f.wins t.lists.outer (Berkeley.sub _) (inner_old t.inner) x,
      f.wins t.leg.zfc t.inside t.plays x⟩
  exact ⟨_,s.wins t.lists.outer (Berkeley.sub _) (inner_old t.inner) x,
    s.wins t.leg.zfc t.inside t.plays x⟩

theorem same : Same V B := by
  have v := t.lists.outer
  have b := t.leg.zfc
  have k := abundant v.1 t.large (Berkeley.search v t.small t.large Concrete.tower_theorem)
  have w := abundant b.1 t.leg.large
    (Berkeley.search b t.leg.count t.leg.large Concrete.tower_theorem)
  have o := inner_old t.inner
  exact ⟨v.1,b.1,t.inner.zf,t.inside,t.ords,o,t.plays,
    ClubGame.agreement t.inner.zf v t.small k (Berkeley.sub V) o
      b t.leg.count w t.inside t.plays t.sides⟩

theorem games (x : X ∈ L) (n : X.Nonempty) (a : IsPayoff L X A) :
    WinnerIn V X A ∧ WinnerIn B X A ∧ ∀ i, Wins V X A i ↔ Wins B X A i := by
  obtain ⟨i,l,r⟩ := t.sides _ x n _ a
  have v := exclusive t.lists.outer.1 (Berkeley.sub _ x) (A := A)
  have b := exclusive t.leg.zfc.1 (t.inside x) (A := A)
  cases i
  · exact ⟨.inl l,.inl r,fun j => by
      cases j
      · exact iff_of_true l r
      exact iff_of_false (v l) (b r)⟩
  exact ⟨.inr l,.inr r,fun j => by
    cases j
    · exact iff_of_false (fun h => v h l) (fun h => b h r)
    exact iff_of_true l r⟩

theorem membership (k : ∀ η : UniversalDet.Ord, η.toZFSet ∈ D → 0 < η →
    ∀ A, IsPayoff D η.toZFSet A → OD D A → A ∈ L) : UniversalOD B := by
  apply universal_of_capture (D := L) _ _ (t.weak.outer t.leg.zfc t.inside t.plays)
  · exact fun η i => t.inner.ordinals _ ((t.ords η).mpr i) (isOrdinal_toZFSet _)
  intro η h l A a d
  have e := (t.leg.data.2.1 _).mp h
  obtain ⟨p,q⟩ := t.leg.capture _ e A a d
  exact k η e l A p q

end Terminal
end
end CanonicalContinuum.Algebras
