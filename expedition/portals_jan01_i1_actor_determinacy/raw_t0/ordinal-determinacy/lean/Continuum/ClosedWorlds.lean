import Continuum.InitialRanges
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G

theorem hits_iff : Meets M X A ↔ ¬ OnClub M X (CountableIn M X \ A) := by
  constructor
  · rintro h ⟨C,k,c⟩
    obtain ⟨x,q,w⟩ := h _ k
    exact (mem_sdiff.mp (c q)).2 w
  intro h C c
  by_contra! z
  exact h ⟨C,c,fun t j => mem_sdiff.mpr ⟨c.domain j,z _ j⟩⟩

theorem survives (a : Sealing.Agreement M V) (x : X ∈ M) (u : A ∈ M)
    (t : Meets M X A) : Meets V X A := by
  rw [hits_iff,same_countable a.small a.sub a.old x]
  have r : CountableIn M X \ A ∈ M := by
    have e : Expressible (fun _ (v : Option (Fin 1) → Z) => v none ∉ v (some 0)) := by
      firstOrder
    exact e.sep a.small (countable_in a.small x) ![A] (by intro i; fin_cases i; exact u)
  exact fun h => hits_iff.mp t (a.correct X x _ r (fun _ v => (mem_sdiff.mp v).1) h)

structure World (M : Z) (α : UniversalDet.Ord) : Prop where
  model : ModelsZFC M
  count : (M : Set Z).Countable
  high : UnboundedExtendibles M
  first : Next M Ordinal.omega0 α

structure Step (M P R t : Z) (α : UniversalDet.Ord) : Prop extends World M α where
  base : Base M P R
  top : IsTop P R t
  closed : LiteralClosed M P R

namespace Step
variable (o : Step M P R t α)
include o

theorem agree (g : Forcing.Generic M P R G) : Sealing.Agreement M V₁ :=
  Canonical.closed o.model o.count o.high o.base o.top o.closed g

theorem outer (g : Forcing.Generic M P R G) : World V₁ α :=
  ⟨o.base.zfc g o.model.2,extension_countable o.count G,High.unbounded o.base g o.high,
    Collapse.old_first o.model.1 (step o.model o.count o.base.order o.top o.closed g) o.first⟩

theorem collapse (g : Forcing.Generic M P R G) (x : X ∈ M) :
    Collapse.conditions V₁ Λ X = Collapse.conditions M Λ X := by
  have w := o.outer g
  have a := o.agree g
  have h := same_countable o.model.1 a.sub a.old (o.model.1.product o.first.mem x)
  ext p
  rw [Collapse.countable_iff w.model w.first (a.sub x),Collapse.countable_iff o.model o.first x]
  constructor
  · rintro ⟨l,b,k,z⟩
    have u := count_of_lists w.model.1 l b z
    rw [h] at u
    exact ⟨(countable_parts u).1,b,k,lists_of_count o.model.1 u⟩
  rintro ⟨l,b,k,z⟩
  have u := count_of_lists o.model.1 l b z
  rw [← h] at u
  exact ⟨a.sub l,b,k,lists_of_count w.model.1 u⟩

end Step
end
end CanonicalContinuum.Reflection
