import VerificationMaster.MinIndex

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}
open Limit.Packing

/-- Break ties in a ground preorder by the ordinal index of each condition. -/
def Thin (R F : Z) := R.sep fun z =>
  ∃ p q, z = pair p q ∧ (¬relates R q p ∨ Le (ev F p) (ev F q))

theorem thin : relates (Thin R F) p q ↔
    relates R p q ∧ (¬relates R q p ∨ Le (ev F p) (ev F q)) := by
  rw [relates,Thin,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,y,e,u⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact u
  exact fun u => ⟨_,_,rfl,u⟩

theorem thin_old (d : Base M P R) (h : F ∈ M) : Thin R F ∈ M := by
  have e : Thin R F = R.sep fun z => ∃ p ∈ P, ∃ q ∈ P,
      z = pair p q ∧ (¬pair q p ∈ R ∨ Le (ev F p) (ev F q)) := by
    ext z
    rw [Thin,mem_sep,mem_sep]
    apply and_congr_right
    intro a
    obtain ⟨p,s,q,t,rfl⟩ := mem_prod.mp (d.order.domain a)
    constructor
    · rintro ⟨i,j,g,c⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp g
      exact ⟨_,s,_,t,rfl,c⟩
    exact fun ⟨i,_,j,_,g,c⟩ => ⟨i,j,g,c⟩
  rw [e]
  have m := d.model
  have p := d.order.conditions
  have r := d.order.order
  apply Rel.sep m r
  unfold Le
  model

theorem antisymm (d : Base M P R) (o : D.IsOrdinal) (h : Sieve.maps (Sieve.inside M) F P D)
    (i : Sieve.inj F) (n : P.Nonempty) : Sieve.forcing (Sieve.inside M) P (Thin R F) := by
  obtain ⟨w,f⟩ := maps_iff.mp h
  refine ⟨d.order.conditions,n,⟨thin_old d w,?_⟩,fun _ k => at_iff.mpr
    (thin.mpr ⟨d.order.refl _ k,.inr (.inr rfl)⟩),?_,?_⟩
  · intro z k
    obtain ⟨p,s,q,t,rfl⟩ := mem_prod.mp (d.order.domain (mem_sep.mp k).1)
    exact ⟨p,q,s,t,pair_iff.mpr rfl⟩
  · intro p q r a b
    obtain ⟨u,c⟩ := thin.mp (at_iff.mp a)
    obtain ⟨v,t⟩ := thin.mp (at_iff.mp b)
    apply at_iff.mpr
    apply thin.mpr
    refine ⟨d.chain u v,or_iff_not_imp_left.mpr fun h => ?_⟩
    have l := not_not.mp h
    have x := c.resolve_left (not_not.mpr (d.chain v l))
    have y := t.resolve_left (not_not.mpr (d.chain l u))
    rcases x with x|x
    · rcases y with y|y
      · exact .inl ((o.mem (value f (d.right v))).mem_trans x y)
      exact .inl (y ▸ x)
    rwa [x]
  intro p q a b
  obtain ⟨u,c⟩ := thin.mp (at_iff.mp a)
  obtain ⟨v,t⟩ := thin.mp (at_iff.mp b)
  have e := Le.anti (c.resolve_left (not_not.mpr v)) (t.resolve_left (not_not.mpr u))
  exact i _ _ _ (at_iff.mpr (Boundary.entry f (d.left u)))
    (at_iff.mpr (e.symm ▸ Boundary.entry f (d.right u)))

end
end VerificationMaster.Nice
