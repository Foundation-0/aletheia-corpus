import Goldberg.Truncate

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Propagation Pullback.CutTree
variable {n : ℕ}

def RankedBelow (D I : Z) := ∀ j ∈ I, j.Nonempty → ∃ P, RankedCover D j P

def LimitBase (D I : Z) :=
  I ∈ D ∧ I.IsOrdinal ∧ omegaZ ∈ I ∧ RankedBelow D I ∧ ¬ ∃ P, RankedCover D I P

theorem first_unranked (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    ∃ L, LimitBase D L ∧ ∀ T, Theta D T → ∀ K ∈ T, CommonBase.First D K → L ⊆ K := by
  have m := lr.1.1
  obtain ⟨T,_,t,K,k,z,f,_⟩ := CommonBase.first_cut w lr ad
  have o := t.2.1.mem k
  have b := m.trans _ t.1 k
  obtain ⟨L,⟨j,n,g⟩,l⟩ := ZFSet.mem_wf.has_min
    {x : Z | x ∈ insert K K ∧ x.Nonempty ∧ ¬∃ P, RankedCover D x P}
      ⟨K,mem_insert _ _,⟨_,z.1⟩,(first_bound w lr ad t k f).2⟩
  have y := isOrdinal_succ o
  have a := y.mem j
  have i : L ∈ D := by
    rcases mem_insert_iff.mp j with e|e
    · rwa [e]
    exact m.trans _ b e
  have q : RankedBelow D L := by
    intro x p h
    exact by_contra fun e => l _ ⟨y.mem_trans p j,h,e⟩ p
  refine ⟨L,⟨i,a,?_,q,g⟩,?_⟩
  · by_contra h
    have u := (natural_bound m).ord
    exact g (truncate_rank m i a n u ((u.notMem_iff_subset a).mp h) (countable m))
  intro T t K k h
  have v := first_bound w lr ad t k h
  apply ((t.2.1.mem k).notMem_iff_subset a).mp
  intro e
  exact v.2 (q _ e ⟨_,v.1 (in_limit.mpr ⟨1,aleph_step m 0⟩)⟩)

theorem LimitBase.hart_below (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (u : LimitBase D L) (j : I ∈ L) (n : I.Nonempty) (b : H ∈ D) (h : Hart D I H) : H ∈ L := by
  obtain ⟨P,p⟩ := u.2.2.2.1 I j n
  obtain ⟨R,r⟩ := successor m dc ad (m.trans _ u.1 j) (u.2.1.mem j) n b h p
  by_contra t
  exact u.2.2.2.2 (truncate_rank m u.1 u.2.1 ⟨_,u.2.2.1⟩ h.1
    ((h.1.notMem_iff_subset u.2.1).mp t) r)

theorem LimitBase.initial (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (u : LimitBase D L) : Initial D L := by
  refine ⟨u.2.2.1,?_⟩
  intro i j e
  obtain ⟨F,_,v,_⟩ := show Emb D L i from e
  obtain ⟨H,b,h⟩ := hart_exists m (m.trans _ u.1 j)
  have t := u.hart_below m dc ad j ⟨_,v _ u.2.2.1⟩ b h
  exact h.2.1 (Emb.down (by assumption) (u.2.1.subset_of_mem t))

theorem LimitBase.uncountable_cofinality (m : ModelsZF D) (dc : DC D)
    (u : LimitBase D L) (f : F ∈ D) (v : ∀ i ∈ omegaZ, ev F i ∈ L) :
    ∃ b ∈ L, ∀ i ∈ omegaZ, ev F i ⊆ b := by
  let g := fun i => if ev F i = ∅ then omegaZ else ev F i
  have o := u.2.1
  have w := m.omega_mem
  have z := m.empty
  have y (i) (j : i ∈ omegaZ) : g i ∈ L ∧ (g i).Nonempty := by
    unfold g
    split
    · exact ⟨u.2.2.1,_,natZ_in_omega 0⟩
    rename_i e
    exact ⟨v _ j,by_contra fun h => e ((eq_empty _).mpr (fun x k => h ⟨x,k⟩))⟩
  let G := graphOn omegaZ g
  have q : G ∈ D := graph_mem m w (by unfold g; model)
  have k (i) (j : i ∈ omegaZ) : ev G i ∈ L ∧ (ev G i).Nonempty := by
    rw [ev_graph j]; exact y _ j
  by_contra bad
  apply u.2.2.2.2
  apply countable_union m dc u.1 o (o.subset_of_mem u.2.2.1) q
    (fun _ j => o.subset_of_mem (k _ j).1) _ (fun _ j => o.mem (k _ j).1)
    (fun _ j => u.2.2.2.1 _ (k _ j).1 (k _ j).2)
  intro x e
  obtain ⟨i,t,b⟩ := not_forall₂.mp (fun r => bad ⟨x,e,r⟩)
  have a : x ∈ ev F i := by_contra (fun c => b (((o.mem e).notMem_iff_subset (o.mem (v _ t))).mp c))
  refine ⟨i,t,?_⟩
  rw [ev_graph t]
  unfold g
  rw [ite_eq_right (show ev F i ≠ ∅ from fun e => notMem_empty x (e ▸ a))]
  exact a

end
end VerificationMaster.Goldberg
