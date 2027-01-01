import Continuum.TagSize
namespace CanonicalContinuum.Tag
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M N V I R X S K J H G F T W B D Y E U A C p q r i j k x y z a b : Z}

variable {κ β δ : UniversalDet.Ord}
local notation "I₀" => nodes D Y
local notation "R₀" => labels D Y
local notation "P₀" => poset M I₀ R₀ κ.toZFSet I₀
local notation "V₀" => extension M G

/-- Only the ground class, final universe and ordinals occur on the test side.
Position still uses the external intermediate-model quantifier. -/
def Reads (M V K A S : Z) :=
  ∃ X ∈ V, (∀ p, p ∈ X ↔ Position M V K p) ∧
    copyOrder M V X ∈ V ∧ Decoded V A X (copyOrder M V X) S

theorem read (d : Setting M I₀ R₀ κ) (g : Generic M P₀ (inclusion P₀) G)
    (o : D.IsOrdinal) (n : Limit.NoLast D) (h : D ∈ M) (v : Y ∈ M)
    (s : A ⊆ D) (u : ∀ x ∈ Y, x ⊆ A) :
    Reads M V₀ κ.toZFSet A S ↔ S ∈ Y := by
  obtain ⟨X,a,p,r,e,f,w,z,l⟩ := Data.reconstruct d g
  have c : Copy D Y X (copyOrder M V₀ X) e := by
    refine ⟨o,n,w,?_,?_,l⟩
    · intro t b
      obtain ⟨i,⟨hi,y⟩,_⟩ := z _ b
      exact ⟨_,hi,y⟩
    intro i hi j hj eq
    exact (z _ (w _ hi)).unique ⟨hi,rfl⟩ ⟨hj,eq⟩
  have b := d.forcing d.toBoard.all.1
  have m := c.enum_mem (b.zf g) (b.ground g h) (b.ground g v) a f
  constructor
  · rintro ⟨T,_,q,_,k⟩
    have t : T = X := by ext i; exact (q _).trans (p _).symm
    subst T
    exact (c.recover m s u).mp k
  exact fun i => ⟨X,a,p,r,(c.recover m s u).mpr i⟩

def length (β : UniversalDet.Ord) := (β + Ordinal.omega0).toZFSet
def vertices (B : Z) (β : UniversalDet.Ord) := nodes (length β) (space B β.toZFSet)
def relation (B : Z) (β : UniversalDet.Ord) := labels (length β) (space B β.toZFSet)

theorem extra (β : UniversalDet.Ord) : Limit.NoLast (length β) :=
  (Limit.noLast_iff _).mpr (Ordinal.isSuccLimit_add β Ordinal.isSuccLimit_omega0)

theorem embeds (β : UniversalDet.Ord) : β.toZFSet ⊆ length β :=
  Ordinal.toZFSet_subset_toZFSet_iff.mpr le_self_add

theorem prepared (m : ModelsZFC M) (k : Omega.Big M κ) (l : PowerBound M κ)
    (b : ModelsZF B) (t : B ⊆ M) (i : β.toZFSet ∈ B) (h : β + Ordinal.omega0 < κ) :
    Setting M (vertices B β) (relation B β) κ := by
  have v := m.1.trans _ k.card.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  refine setting m k l (isOrdinal_toZFSet _) (extra β) v (small_ordinal m.1 k.card.1 h)
    (t (b.power _ i)) ?_
  intro x a
  exact in_space.mpr ⟨fun _ j => embeds β ((in_space.mp a).1 j),t (in_space.mp a).2⟩

local notation "Q₀" => poset M (vertices B β) (relation B β) κ.toZFSet (vertices B β)

theorem old_family (m : ModelsZFC M) (k : Omega.Big M κ) (l : PowerBound M κ)
    (b : ModelsZF B) (t : B ⊆ M) (i : β.toZFSet ∈ B) (h : β + Ordinal.omega0 < κ)
    (g : Generic M Q₀ (inclusion Q₀) G) :
    Reads M V₀ κ.toZFSet β.toZFSet S ↔ S ⊆ β.toZFSet ∧ S ∈ B := by
  have d := prepared m k l b t i h
  have v := m.1.trans _ k.card.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  exact (read (D := length β) (Y := space B β.toZFSet) d g (isOrdinal_toZFSet _)
    (extra β) v (t (b.power _ i)) (embeds β) (fun _ a => (in_space.mp a).1)).trans in_space

end
end CanonicalContinuum.Tag
