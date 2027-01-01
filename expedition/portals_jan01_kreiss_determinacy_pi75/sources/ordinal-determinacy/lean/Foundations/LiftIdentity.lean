import Foundations.LiftLos

/-! Evaluation of the identity term at a seed yields the seed itself.
The argument uses all predecessors, so it also verifies that the
target contains every element of the larger support. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def identity (m : ModelsZF Q) (i : I ∈ Q) : Term Q I where
  graph := unitMap I
  member := m.filter (m.product i i) _ (fun _ : Fin 1 => I)
    (fun _ => i) (.eq (some none) none) (fun _ _ _ _ _ _ => Iff.rfl)
  fn := by
    constructor
    · intro z k
      unfold unitMap filterPairs at k
      obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp (mem_sep.mp k).1
      exact pair_mem_prod.mpr ⟨a,m.trans _ i b⟩
    intro x hx
    exact ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,hx⟩,rfl⟩,
      fun _ k => (pair_filterPairs.mp k).2.symm⟩

theorem ident_get (m : ModelsZF Q) (i : I ∈ Q) (r : x ∈ I) :
    (Lift.identity m i).get x = x :=
  ((Lift.identity m i).entry r).mp (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨r,r⟩,rfl⟩)

namespace Values
variable {π : Point Q I J → Z} (d : Values Q I R J j D π)
include d

abbrev unit := Lift.identity d.source.1 d.lo

theorem below (f : Point Q I J) (g : Term Q I) (h : b ∈ J)
    (k : ∀ x ∈ I, g.get x ⊆ I) (u : Lift.Belongs j f (on g h)) :
    ∃ z, ∃ hz : z ∈ J, Lift.Same j (on d.unit hz) f ∧ Lift.Belongs j (on d.unit hz) (on g h) := by
  have c : Expressible (fun _ (v : Fin 4 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ v 0, pair x y ∈ v 1 →
      ∃ z ∈ v 0, pair z x ∈ v 2 ∧ pair z y ∈ v 3) := by firstOrder
  have e := d.toScale.lift (v := ![I,matrix I (Member f.fn g),matrix I (Equal d.unit f.fn),
      matrix I (Member d.unit g)]) c (by
    intro n; fin_cases n; exact d.toScale.small
    exact matrix_small d.dom (member_mem d.source.1 d.lo _ _)
    exact matrix_small d.dom (equal_mem d.source.1 d.lo _ _)
    exact matrix_small d.dom (member_mem d.source.1 d.lo _ _))
  have t := e.mp (by
    intro x hx y hy r
    have l : f.fn.get x ∈ g.get y := (matrix_iff hx hy).mp r
    have a := k y hy l
    have z := ident_get d.source.1 d.lo a
    exact ⟨_,a,(matrix_iff a hx).mpr z,(matrix_iff a hy).mpr (show d.unit.get _ ∈ g.get y by
      rw [show d.unit.get _ = _ from z]; exact l)⟩)
  obtain ⟨z,r,s,q⟩ := t _ (d.toScale.at_target f.inside) _ (d.toScale.at_target h) u
  exact ⟨z,show z ∈ J by rw [← d.image]; exact r,s,q⟩

theorem unit_mem (i : a ∈ J) (h : b ∈ J) :
    Lift.Belongs j (on d.unit i) (on d.unit h) ↔ a ∈ b := by
  have c : Expressible (fun _ (v : Fin 2 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ v 0, pair x y ∈ v 1 ↔ x ∈ y) := by firstOrder
  have e := d.toScale.lift (v := ![I,matrix I (Member d.unit d.unit)]) c (by
    intro n; fin_cases n; exact d.toScale.small
    exact matrix_small d.dom (member_mem d.source.1 d.lo _ _))
  exact e.mp (by
    intro x hx y hy
    apply (matrix_iff (P₁ := Member d.unit d.unit) hx hy).trans
    change (Lift.identity d.source.1 d.lo).get x ∈ (Lift.identity d.source.1 d.lo).get y ↔ x ∈ y
    rw [ident_get d.source.1 d.lo hx,ident_get d.source.1 d.lo hy]) _ (d.toScale.at_target i) _ (d.toScale.at_target h)

theorem seed (i : a ∈ J) : π (on d.unit i) = a := by
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    ext z
    constructor
    · intro t
      obtain ⟨f,r,rfl⟩ := (d.members _ _).mp t
      obtain ⟨y,hy,q,u⟩ := d.below f d.unit i (by
        intro x hx; unfold unit; rw [ident_get _ _ hx]; exact fun _ h => d.dom.trans _ hx h) r
      have k := (d.unit_mem hy i).mp u
      rw [← d.same q,ih _ k hy]
      exact k
    intro t
    have h := d.cod.trans _ i t
    exact (d.members _ _).mpr ⟨_,(d.unit_mem h i).mpr t,ih _ t h⟩

end Values
end
end UniversalDet.Foundations.Lift
