import Goldberg.Satisfaction

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

namespace Realizes
variable (re : Realizes D A I R)
include re

theorem maps (m : ModelsZF D) (j : region p ∈ D) (a : p ∈ A) (s : occurs I R p) :
    ∃ F ∈ D, Elementary (fun _ => False) (spaceOf D p) (lengthOf D I R) (ev F) ∧
      ∀ x ∈ region p, ev F (location D p x) = score D I R x := by
  have e := (re.diagrams.sound _ a).1
  have u := re.result
  let C := spaceOf D p
  let T := lengthOf D I R
  let F := (prod C T).sep fun z => ∃ x ∈ region p,
    z = pair (location D p x) (score D I R x)
  have c : C ∈ D := e.target
  have b := u.target
  have f : F ∈ D := by
    have g := e.graph
    have h := u.graph
    apply Rel.sep m (m.product c b)
    suffices Boundary.Rel D fun v : Unit → Z =>
        ∃ x ∈ region p, v () = pair (ev (graphOn (region p) (location D p)) x)
          (ev (graphOn I (score D I R)) x) by
      exact this.iff_of (by
        intro v _
        apply exists_congr
        intro x
        apply and_congr_right
        intro l
        rw [ev_graph l,ev_graph (s.1 l)])
    change graphOn (region p) (location D p) ∈ D at g
    model
  have eq (x) (t : x ∈ region p) : ev F (location D p x) = score D I R x := by
    apply ev_eq
    · intro x y z v w
      obtain ⟨_,b,j,g⟩ := mem_sep.mp v
      obtain ⟨_,c,l,f⟩ := mem_sep.mp w
      obtain ⟨e,rfl⟩ := pair_inj.mp g
      obtain ⟨d,rfl⟩ := pair_inj.mp f
      exact (re.coincide a s j l).mp (e.symm.trans d)
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨(e.range _).mpr ⟨_,t,rfl⟩,
      (u.range _).mpr ⟨_,s.1 t,rfl⟩⟩,_,t,rfl⟩
  refine ⟨F,f,⟨?_,?_⟩,eq⟩
  · intro x t
    obtain ⟨y,j,rfl⟩ := (e.range _).mp t
    change ev F (location D p y) ∈ lengthOf D I R
    rw [eq y j]
    exact (u.range _).mpr ⟨_,s.1 j,rfl⟩
  intro n φ v h
  choose z t l using fun i => (e.range _).mp (h i)
  have e' : location D p ∘ z = v := funext l
  have g' : score D I R ∘ z = ev F ∘ v :=
    funext fun i => (eq _ (t i)).symm.trans (congrArg (ev F) (l i))
  rw [←g',←e']
  exact re.elementary φ a s t
end Realizes

end
end VerificationMaster.Goldberg
