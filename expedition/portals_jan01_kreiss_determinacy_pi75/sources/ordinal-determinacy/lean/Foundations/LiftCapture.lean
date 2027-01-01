import Foundations.LiftAgreement

/-! Any subset of the larger support in the new model belongs to
the host, since it is a section of the image of a single matrix.
This inclusion uses no closure of the new model under sequences. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
namespace Values
variable {π : Point Q I J → Z} (d : Values Q I R J j D π)
include d

theorem captured (h : x ∈ D) (s : x ⊆ J) : x ∈ R := by
  obtain ⟨f,rfl⟩ := (d.range _).mp h
  let B := matrix I (Member d.unit f.fn)
  have k : j B ∈ R := (mem_inter.mp (d.elem.maps
    (matrix_small d.dom (member_mem d.source.1 d.lo d.unit f.fn)))).2
  have e : π f = J.sep fun y => pair y f.seed ∈ j B := by
    ext y
    rw [mem_sep]
    have a (i : y ∈ J) : y ∈ π f ↔ pair y f.seed ∈ j B := by
      conv => lhs; rw [← d.seed i]
      exact d.mem
    exact ⟨fun u => ⟨s u,(a (s u)).mp u⟩,fun u => (a u.1).mpr u.2⟩
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    pair (v none) (v (some 0)) ∈ v (some 1)) := by firstOrder
  rw [e]
  exact c.sep d.host d.hi ![f.seed,j B] (by
    intro n; fin_cases n; exact d.host.trans _ d.hi f.inside; exact k)

theorem trace_power : ambient D J ⊆ ambient R J := by
  intro x h
  obtain ⟨p,i⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨p,d.captured i (mem_powerset.mp p)⟩

theorem application (f : Term Q I) (i : a ∈ J) :
    pair a (π (on f i)) ∈ d.shift f.graph := by
  let g := Term.const d.source.1 d.lo f.member
  have eq : d.shift f.graph = π (on g i) := by
    rw [d.shift_eq f.member]
    apply d.same
    have c : Expressible (fun _ (v : Fin 2 → Z) =>
      ∀ x ∈ v 0, ∀ y ∈ v 0, pair x y ∈ v 1) := by firstOrder
    have e := d.toScale.lift (v := ![I,matrix I (Equal g g)]) c (by
      intro n; fin_cases n; exact d.toScale.small
      exact matrix_small d.dom (equal_mem d.source.1 d.lo _ _))
    exact e.mp (fun _ x _ y => (matrix_iff x y).mpr
      ((Term.const_value d.source.1 d.lo f.member x).trans
        (Term.const_value d.source.1 d.lo f.member y).symm))
        _ (d.toScale.at_target d.cod.1) _ (d.toScale.at_target i)
  have c : Expressible (fun _ (v : Fin 3 → Z) => pair (v 0) (v 1) ∈ v 2) := by firstOrder
  obtain ⟨p,t⟩ := c
  let v := ![d.unit,f,g]
  have l : TrueAt j a p v := by
    apply d.toScale.large_all i
    intro b u
    apply (t Q d.source.1.trans (fun _ => False) _ (fun n => (v n).maps u)).mpr
    change pair ((Lift.identity d.source.1 d.lo).get b) (f.get b) ∈
      (Term.const d.source.1 d.lo f.member).get b
    rw [ident_get _ _ u,Term.const_value _ _ _ u]
    exact f.atPoint u
  have r := (t D d.transitive (fun _ => False) (env π i v)
    (fun n => d.maps (on (v n) i))).mp ((d.los p i v).mpr l)
  change pair (π (on d.unit i)) (π (on f i)) ∈ π (on g i) at r
  rwa [d.seed i,← eq] at r

end Values
end
end UniversalDet.Foundations.Lift
