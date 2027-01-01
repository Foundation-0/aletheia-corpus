import VerificationMaster.Partition

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}

open Iteration
def Active (g a z : Z) := ∃ q ∈ g, pair q z ∈ a
def Graph (g a X x : Z) :=
  IsFunc omegaZ X x ∧ ∀ i ∈ omegaZ, ∀ y, (pair i y ∈ x ↔ Active g a (pair i y))

variable (d : Base M P R) (gen : Generic M P R g)
include d gen

omit d in
theorem active (k : p ∈ g) (h : Read P R a p i x) : Active g a (pair i x) := by
  obtain ⟨q,hq,l,w⟩ := h
  exact ⟨q,gen.upward _ k q hq l,w⟩

theorem eval_exists (hp : p ∈ g) (w : a ∈ M) (hx : X ∈ M)
    (h : Name M omegaZ P R p X a) :
    ∃ y ∈ extension M g, Graph g a X y := by
  have m := d.model
  have unique (i) (t : i ∈ omegaZ) (x y) (u : Active g a (pair i x)) (v : Active g a (pair i y)) :
      x = y := by
    obtain ⟨q,k,z⟩ := u
    obtain ⟨s,b,r⟩ := v
    obtain ⟨l,j,lq,ls⟩ := gen.directed _ k _ b
    obtain ⟨c,_,cl,cp⟩ := gen.directed _ j _ hp
    have z' := (name_iff d w).mpr h
    exact (z'.2 _ ((finite m).mpr t)).2 c _ _ (at_iff.mpr cp)
      ((read d).mpr ⟨q,gen.cond _ k,d.chain cl lq,z⟩) ((read d).mpr ⟨s,gen.cond _ b,d.chain cl ls,r⟩)
  have total (i) (t : i ∈ omegaZ) : ∃ x ∈ X, Active g a (pair i x) := by
    have k := m.trans _ m.omega_mem t
    have v : InModel M ![P,R,a,i,X] := by
      intro n; fin_cases n; exact d.order.conditions; exact d.order.order; exact w; exact k; exact hx
    have b : Expressible (fun W (v : Option (Fin 5) → Z) =>
        Works W (v (some 0)) (v (some 1)) (v (some 2)) (v none) (v (some 3)) (v (some 4))) :=
      works_code _ _ _ _ _ _
    obtain ⟨r,l,c⟩ := d.below gen (b.sep m d.order.conditions _ v) hp (by
      intro q a z
      obtain ⟨r,j,k,e⟩ := h _ t q a z
      exact ⟨_,mem_sep.mpr ⟨j,e⟩,k⟩)
    have good : Works M P R a r i X := (mem_sep.mp c).2
    obtain ⟨x,o,z⟩ := good.1
    exact ⟨_,o,active gen l z⟩
  let Y := (prod omegaZ X).sep (Active g a)
  have e := d.zf gen
  have l := d.ground gen (m.product m.omega_mem hx)
  have j := d.generic_mem gen
  have u := d.ground gen w
  have b : Y ∈ extension M g := Rel.sep e l (by unfold Active; model)
  have eq (i) (t : i ∈ omegaZ) (x) : pair i x ∈ Y ↔ Active g a (pair i x) := by
    refine ⟨fun z => (mem_sep.mp z).2,fun z => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨t,?_⟩,z⟩⟩
    obtain ⟨y,k,v⟩ := total i t
    rwa [unique i t x y z v]
  refine ⟨Y,b,⟨sep_subset,?_⟩,eq⟩
  intro i hi
  obtain ⟨x,_,v⟩ := total i hi
  exact ⟨_,(eq _ hi _).mpr v,fun y k => unique i hi y x ((eq _ hi _).mp k) v⟩

end
end VerificationMaster.Nice
