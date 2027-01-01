import Foundations.LiftStep
import Foundations.SectionFall

/-! Carry the section rank and a marked node along a shift, and
then use the visible letter to drop strictly below the moved rank. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

theorem lower_mark {f : Play (Letter X)} (m : ModelsZF Q)
    (d : Section.Falls Q omegaZ (natZ 0) T X (playZ f) E r F)
    (t' : t ∈ T) (s' : s ∈ T) (a' : a ∈ Q) {i : ℕ}
    (p : Section.Assigned Q F (natZ i) t a) (e : Stretch.Edge Q E t (f i).val s) :
    a.IsOrdinal ∧ ∃ b ∈ a, b.IsOrdinal ∧ Section.Assigned Q F (natZ (i+1)) s b := by
  have h := d.2 _ (natZ_in_omega i) _ t' _ a' p
  obtain ⟨_,u,q⟩ := h.2 _ (natZ_in_omega (i+1)) ((succ_iff _ _).mpr rfl) _
    (f i).property ((at_nat f i).mpr rfl) _ s' e
  exact ⟨Listing.ordinal_iff.mp h.1,_,u,Listing.ordinal_iff.mp
    (d.2 _ (natZ_in_omega _) _ s' _ (m.trans _ a' u) q).1,q⟩

namespace Step
variable (d : Lift.Step M Q R I J D k)
include d

theorem nat (l : Level omegaZ I) (n : ℕ) : k (natZ n) = natZ n :=
  d.fixes _ (l.trans _ l.1 (natZ_in_omega _))

theorem falls (q : ModelsZF Q) (lo : I ∈ Q) (l : Level omegaZ I) (t' : T ∈ Q) (y : X ∈ I)
    (x' : x ∈ I) (e : E ∈ Q) (u : r ∈ I) (g : F ∈ Q)
    (h : Section.Falls Q omegaZ (natZ 0) T X x E r F) :
    Section.Falls D omegaZ (natZ 0) (k T) X x (k E) r (k F) := by
  have a (z) (b : z ∈ I) : z ∈ Q := q.trans _ lo b
  have c := (Section.falls_code (0 : Fin 8) 1 2 3 4 5 6 7).transfer d.elem q.trans
    d.model.1.trans ![omegaZ,natZ 0,T,X,x,E,r,F] (by
      intro i; fin_cases i; exact q.omega_mem; exact natZ_mem q _; exact t'; exact a _ y
      exact a _ x'; exact e; exact a _ u; exact g)
  have b : Section.Falls D (k omegaZ) (k (natZ 0)) (k T) (k X) (k x) (k E) (k r) (k F) := c.mp h
  rwa [d.fixes _ l.1,d.nat l,d.fixes _ y,d.fixes _ x',d.fixes _ u] at b

theorem mark (q : ModelsZF Q) (l : Level omegaZ I) (g : F ∈ Q) {i : ℕ}
    (h : Section.Assigned Q F (natZ i) t a) :
    Section.Assigned D (k F) (natZ i) (k t) (k a) := by
  obtain ⟨_,p,rfl,h⟩ := h
  have e := d.elem.entry q.trans d.model.1.trans g h
  have b := d.elem.ordered q.trans d.model.1.trans (natZ_mem q _) (snd_in q.trans p) p
  rw [d.nat l] at b
  exact ⟨_,d.elem.maps p,b,e⟩

end Step
end
end UniversalDet.Foundations.Lift
