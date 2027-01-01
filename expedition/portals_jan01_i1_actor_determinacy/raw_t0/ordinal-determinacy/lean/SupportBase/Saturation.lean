import SupportBase.Least

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {r s t a b p q v T Y : Z}
open Recurrence

def param (Y L F T : Z) := pair (pair Y L) (pair F T)

theorem param_in (m : ModelsZF D) (hy : Y ∈ D) (hl : L ∈ D) (hf : F ∈ D) (ht : T ∈ D) :
    param Y L F T ∈ D := m.ordered (m.ordered hy hl) (m.ordered hf ht)

abbrev run (D Y L F T : Z) := Recurrence.process generate D (param Y L F T)

theorem run_next (m : ModelsZF D) (hy : Y ∈ D) (hl : L ∈ D) (hf : F ∈ D) (ht : T ∈ D)
    (o : L.IsOrdinal) (d : i.IsOrdinal) (hi : i ∈ D) (f : UniqueValues F) (g : UniqueValues T)
    (h : More Y L F T (graphOn i (run D Y L F T)) i) :
    run D Y L F T i ∈ Y ∧ Unused (graphOn i (run D Y L F T)) (run D Y L F T i) := by
  obtain ⟨y,k,a⟩ := choose_next o d h
  have stat : Single generate D (param Y L F T) i (graphOn i (run D Y L F T)) y := by
    refine ⟨⟨_,hy,_,hl,_,hf,_,ht,_,m.ordered hy hl,_,m.ordered hf ht,rfl,rfl,rfl,a⟩,?_⟩
    rintro u _ ⟨Y',_,L',_,F',_,T',_,p,_,q,_,e,rfl,rfl,z⟩
    obtain ⟨c,b⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp c
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    exact next_eq o d f g (fun _ _ _ r s => (pair_graphOn.mp r).2.trans
      (pair_graphOn.mp s).2.symm) z a
  have eq := process_eq generate_code m (param_in m hy hl hf ht) d hi (m.trans _ hy k) stat
  change run D Y L F T i = y at eq
  rw [eq]
  refine ⟨k,?_⟩
  rcases a.2 with ⟨_,_,v,_⟩|⟨_,_,_,_,_,v,_⟩
  · exact v.2.2
  exact v.2.2.1

theorem saturated (m : ModelsZF D) (hy : Y ∈ D) (hl : L ∈ D) (hf : F ∈ D) (ht : T ∈ D)
    (o : L.IsOrdinal) (f : UniqueValues F) (g : UniqueValues T) :
    ∃ i ∈ D, i.IsOrdinal ∧ ¬ More Y L F T (graphOn i (run D Y L F T)) i := by
  obtain ⟨β,hb,n⟩ := Limit.Packing.larger m hy
  by_contra! fail
  let Q := run D Y L F T
  have hQ := (Recurrence.graph generate_code m (param_in m hy hl hf ht)
    (isOrdinal_toZFSet β) hb).1
  have step (x) (hx : x ∈ β.toZFSet) : Q x ∈ Y ∧ Unused (graphOn x Q) (Q x) :=
    run_next m hy hl hf ht o ((isOrdinal_toZFSet β).mem hx) (m.trans _ hb hx) f g
      (fail _ (m.trans _ hb hx) ((isOrdinal_toZFSet β).mem hx))
  apply n
  apply Emb.lists _ m hb hy
  refine ⟨_,hQ,fun _ t => (ev_graph t).symm ▸ (step _ t).1,?_⟩
  intro x a y b eq
  rw [ev_graph a,ev_graph b] at eq
  exact first_eq (isOrdinal_toZFSet β) a b
    (fun p => unused.mp (step _ b).2 x (pair_graphOn.mpr ⟨p,eq.symm⟩))
    (fun p => unused.mp (step _ a).2 y (pair_graphOn.mpr ⟨p,eq⟩))

end
end VerificationMaster.Support
