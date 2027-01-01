import Goldberg.Frontier

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Propagation Pullback.CutTree
variable {n : ℕ}

def initials (D I : Z) := I.sep (Initial D)

theorem initials_old (m : ModelsZF D) (i : I ∈ D) : initials D I ∈ D := by
  have w := m.omega_mem
  apply Rel.sep m i
  unfold Initial Emb Injects
  model

theorem LimitBase.higher (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (u : LimitBase D L) (j : I ∈ L) : ∃ H ∈ L, I ∈ H ∧ Initial D H := by
  have o := u.2.1
  obtain ⟨J,b,s,w⟩ : ∃ J ∈ L, I ⊆ J ∧ omegaZ ⊆ J := by
    rcases (o.mem j).mem_trichotomous (natural_bound m).ord with t|t|t
    · exact ⟨_,u.2.2.1,(natural_bound m).ord.subset_of_mem t,fun _ y => y⟩
    · subst I; exact ⟨_,j,fun _ y => y,fun _ y => y⟩
    exact ⟨_,j,fun _ y => y,(o.mem j).subset_of_mem t⟩
  obtain ⟨H,a,h⟩ := hart_exists m (m.trans _ u.1 b)
  have n := u.hart_below m dc ad b ⟨_,w (natZ_in_omega 0)⟩ a h
  have p := hart_step m a (o.mem b) h
  have y {x : Z} (e : x.IsOrdinal) (k : x ⊆ J) : x ∈ H := by
    rcases (e.subset_iff_eq_or_mem (o.mem b)).mp k with t|t
    · rwa [t]
    exact h.1.mem_trans t p
  exact ⟨_,n,y (o.mem j) s,initial_hart m a h (y (natural_bound m).ord w)⟩

theorem LimitBase.many (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (u : LimitBase D L) : ¬ Emb D (initials D L) omegaZ := by
  rintro ⟨F,f,p,q⟩
  let A := initials D L
  have a := initials_old m u.1
  let g := fun i => ⋃₀ (A.sep fun x => ev F x = i)
  have g' : Fn D g := by unfold g A; model
  have e (x) (j : x ∈ A) : g (ev F x) = x :=
    singleton_union j (fun _ k => ⟨q _ k _ j,by rintro rfl; rfl⟩)
  have l (i : Z) : g i ∈ L := by
    by_cases b : ∃ x ∈ A, ev F x = i
    · obtain ⟨x,j,rfl⟩ := b
      rw [e _ j]
      exact (mem_sep.mp j).1
    have z : g i = ∅ := by
      apply (eq_empty _).mpr
      intro x v
      obtain ⟨y,h,_⟩ := mem_sUnion.mp v
      exact b ⟨y,(mem_sep.mp h).1,(mem_sep.mp h).2⟩
    rw [z]
    exact void_type u.2.1 ⟨_,u.2.2.1⟩
  obtain ⟨b,t,r⟩ := u.uncountable_cofinality m dc (graph_mem m m.omega_mem g') (by
    intro i j; rw [ev_graph j]; exact l i)
  obtain ⟨H,h,v,c⟩ := u.higher m dc ad t
  have j : H ∈ A := mem_sep.mpr ⟨h,c⟩
  have d := r _ (p _ j)
  rw [ev_graph (p _ j),e _ j] at d
  exact mem_irrefl _ (d v)

theorem LimitBase.below (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (u : LimitBase D L) (o : I.IsOrdinal) (e : Emb D (initials D I) omegaZ) : I ∈ L := by
  by_contra h
  have b := (o.notMem_iff_subset u.2.1).mp h
  apply u.many m dc ad
  exact e.down (fun _ y => mem_sep.mpr ⟨b (mem_sep.mp y).1,(mem_sep.mp y).2⟩)

end
end VerificationMaster.Goldberg
