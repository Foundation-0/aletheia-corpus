import Foundations.LiftIdentity

/-! The shift extends the prescribed map on the full internal power
set, including the distinguished subset in a challenge. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
namespace Values
variable {π : Point Q I J → Z} (d : Values Q I R J j D π)
include d

theorem test_subset (i : a ∈ J) (h : b ∈ J) (u : A ∈ ambient Q I) :
    Lift.Belongs j (on d.unit i) (on (Term.const d.source.1 d.lo (mem_inter.mp u).2) h) ↔
      a ∈ j A := by
  let g := Term.const d.source.1 d.lo (mem_inter.mp u).2
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ v 0, pair x y ∈ v 1 ↔ x ∈ v 2) := by firstOrder
  have e := d.toScale.lift (v := ![I,matrix I (Member d.unit g),A]) c (by
    intro n; fin_cases n; exact d.toScale.small
    exact matrix_small d.dom (member_mem d.source.1 d.lo _ _)
    exact u)
  exact e.mp (by
    intro x hx y hy
    apply (matrix_iff (P₁ := Member d.unit g) hx hy).trans
    change (Lift.identity d.source.1 d.lo).get x ∈ g.get y ↔ x ∈ A
    unfold g
    rw [ident_get d.source.1 d.lo hx,Term.const_value d.source.1 d.lo (mem_inter.mp u).2 hy])
    _ (d.toScale.at_target i) _ (d.toScale.at_target h)

theorem agree (u : A ∈ ambient Q I) : d.shift A = j A := by
  rw [d.shift_eq (mem_inter.mp u).2]
  ext x
  constructor
  · intro k
    obtain ⟨f,l,rfl⟩ := (d.members _ _).mp k
    obtain ⟨_,h,q,t⟩ := d.below f _ d.cod.1 (by
      intro y i
      rw [Term.const_value d.source.1 d.lo (mem_inter.mp u).2 i]
      exact mem_powerset.mp (mem_inter.mp u).1) l
    rw [← d.same q,d.seed]
    exact (d.test_subset h d.cod.1 u).mp t
  intro k
  have h := mem_powerset.mp (mem_inter.mp (d.elem.maps u)).1 k
  exact (d.members _ _).mpr ⟨_,(d.test_subset h d.cod.1 u).mpr k,d.seed h⟩

theorem support : d.shift I = J := (d.agree d.toScale.small).trans d.image

theorem fixed_low (i : x ∈ I) : d.shift x = x :=
  (d.agree (Tower.lower d.source.1 d.lo d.dom.trans i)).trans (d.fixed x i)

def embedding : Image Q :=
  ⟨D,d.transitive,d.shift,d.elementary,
    fun n => d.fixed_low (d.dom.trans _ d.dom.1 (natZ_in_omega n)),d.fixed_low d.dom.1⟩

theorem model : ModelsZFC D := Successor.target_model d.source d.embedding

end Values
end
end UniversalDet.Foundations.Lift
