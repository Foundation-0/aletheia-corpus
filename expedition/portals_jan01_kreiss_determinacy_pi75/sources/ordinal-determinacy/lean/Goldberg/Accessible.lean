import Goldberg.Fallback

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

structure Accessible (D X F : Z) : Prop where
  covers : RealCover D X F
  eq : Cross D fun x y => ev F x = ev F y
  mem : Cross D fun x y => ev F x ∈ ev F y

namespace IndexBook
variable (ib : IndexBook D I P G a)
include ib

theorem at_node (i : x ∈ Cantor D) (j : y ∈ Cantor D) :
    (ev (directory D I P G a) x = ev (directory D I P G a) y ↔
      FoundTest SameSet D I P G a (fun _ => x) (fun _ => y) ∅) ∧
    (ev (directory D I P G a) x ∈ ev (directory D I P G a) y ↔
      FoundTest FoundIn D I P G a (fun _ => x) (fun _ => y) ∅) := by
  have m := ib.model
  have h := ib.base
  obtain ⟨p,t⟩ := ib.desk (col_mem m 1 i)
  obtain ⟨q,w⟩ := ib.desk (col_mem m 1 j)
  have u := value ib.points.2.1 (col_mem m 2 i)
  have v := value ib.points.2.1 (col_mem m 2 j)
  have b := (mem_powers.mp p).1
  have c := (mem_powers.mp q).1
  have r := collapse_of_bottom m h b t
  have s := collapse_of_bottom m h c w
  rw [directory,ev_graph i,ev_graph j]
  refine ⟨same_set m h b c r s u v,?_⟩
  unfold recoverSet FoundTest FoundIn arg param
  rw [s.members _ v]
  apply exists_congr
  intro z
  apply and_congr_right
  intro k
  apply and_congr_right
  intro _
  exact eq_comm.trans (same_set m h b c r s u k)

theorem accessible (dc : DC D) (ad : AD D) (q : Decodable D I P Q) :
    Accessible D (objects D I) (directory D I P G a) := by
  have m := ib.model
  have b := top m
  have s := arg_cont (A₀ := fun _ => True) m
  have t := param_cont (A₀ := fun _ => True) m
  refine ⟨ib.onto,crossed m ?_,crossed m ?_⟩
  · apply DecideOn.iff (repaired_test m dc ad q ib b s t (op := SameSet)
      (fun k l p u => same_set_test m dc ad ib.points ib.tables b k l p u))
    intro x i _
    exact (ib.at_node (col_mem m 1 i) (col_mem m 2 i)).1.symm
  apply DecideOn.iff (repaired_test m dc ad q ib b s t (op := FoundIn)
    (fun k l p u => found_in_test m dc ad ib.points ib.tables b k l p u))
  intro x i _
  exact (ib.at_node (col_mem m 1 i) (col_mem m 2 i)).2.symm

end IndexBook

theorem present_objects (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (p : RankedCover D I P) :
    ∃ F, Accessible D (objects D I) F := by
  obtain ⟨G,d⟩ := display m dc ad i o p
  have e : ∅ ∈ powers D (prod I I) := mem_powers.mpr ⟨m.empty,empty_subset _⟩
  obtain ⟨a,b,l⟩ := im_iff.mp (d.1.2.2 e)
  have h : IndexBook D I P G a := ⟨m,i,p.1,d,b,l⟩
  exact ⟨_,h.accessible dc ad (decodable m dc ad i o p)⟩

end
end VerificationMaster.Goldberg
