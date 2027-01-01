import Foundations.LiftExt

/-! In a transitive collapse of membership on the representatives,
the induced equality is exactly the one computed by the tests. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

structure Values (Q I R J : Z) (j : Z → Z) (D : Z) (π : Point Q I J → Z)
    : Prop extends Scale Q I R J j where
  range : ∀ x, x ∈ D ↔ ∃ f, π f = x
  members : ∀ f x, x ∈ π f ↔ ∃ g, Lift.Belongs j g f ∧ π g = x

namespace Values
variable {π : Point Q I J → Z} (d : Values Q I R J j D π) {f g : Point Q I J}
include d

theorem maps (f : Point Q I J) : π f ∈ D := (d.range _).mpr ⟨_,rfl⟩

theorem transitive : D.IsTransitive := by
  intro x h y t
  obtain ⟨_,rfl⟩ := (d.range _).mp h
  obtain ⟨_,_,rfl⟩ := (d.members _ _).mp t
  exact d.maps _

theorem same (e : Lift.Same j f g) : π f = π g := by
  ext z
  rw [d.members,d.members]
  exact ⟨fun ⟨_,t,r⟩ => ⟨_,d.toScale.subst_right e t,r⟩,
    fun ⟨_,t,r⟩ => ⟨_,d.toScale.subst_right (d.toScale.symm e) t,r⟩⟩

theorem equal : π f = π g ↔ Lift.Same j f g := by
  refine ⟨?_,d.same⟩
  intro e
  have a {z : Z} {f g : Point Q I J} (i : π f = z) (k : π g = z) : Lift.Same j f g := by
    induction z using ZFSet.inductionOn generalizing f g with
    | _ z ih =>
      apply d.toScale.ext.mpr
      intro l
      constructor
      · intro b
        have v : π l ∈ z := i ▸ (d.members f _).mpr ⟨_,b,rfl⟩
        obtain ⟨u,t,p⟩ := (d.members g _).mp (show π l ∈ π g by rwa [k])
        exact d.toScale.subst_left (ih _ v rfl p) t
      intro b
      have v : π l ∈ z := k ▸ (d.members g _).mpr ⟨_,b,rfl⟩
      obtain ⟨u,t,p⟩ := (d.members f _).mp (show π l ∈ π f by rwa [i])
      exact d.toScale.subst_left (ih _ v rfl p) t
  exact a e rfl

theorem mem : π f ∈ π g ↔ Lift.Belongs j f g := by
  rw [d.members]
  exact ⟨fun ⟨_,k,e⟩ => d.toScale.subst_left (d.equal.mp e.symm) k,fun k => ⟨_,k,rfl⟩⟩

end Values
end
end UniversalDet.Foundations.Lift
