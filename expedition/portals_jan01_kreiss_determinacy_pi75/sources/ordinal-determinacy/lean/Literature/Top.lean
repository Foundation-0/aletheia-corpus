import Literature.Restrict
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1200000
open Classical
namespace Coding

def raise (a F x : Z) := if x = a then natZ 0 else insert (ev F x) (ev F x)
def raised (a F : Z) := graphOn (insert a a) (raise a F)

theorem old (m : ModelsZF D) (k : OmegaOne D K) (ha : a ∈ K) (hf : F ∈ D) :
    raised a F ∈ D := by
  have a' := m.trans _ k.old ha
  have zero := natZ_mem m 0
  apply graph_mem m (m.trans _ k.old (k.next m ha))
  unfold raise
  uniform

theorem top : ev (raised a F) a = natZ 0 := by
  rw [raised,ev_graph (mem_insert _ _)]
  simp [raise]

theorem low (h : x ∈ a) :
    ev (raised a F) x = insert (ev F x) (ev F x) := by
  rw [raised,ev_graph (mem_insert_iff.mpr (.inr h))]
  unfold raise
  exact ite_eq_right (fun (e : x = a) => mem_irrefl a (e ▸ h))

theorem shifted (p : Presents D z a F) (h : x ∈ insert a a) (n : ℕ) :
    ev (raised a F) x = natZ (n+1) ↔ x ∈ a ∧ ev F x = natZ n := by
  rcases mem_insert_iff.mp h with rfl|u
  · simp [top,natZ_inj,mem_irrefl]
  obtain ⟨i,e⟩ := omegaZ_cases (p.1.1 x u)
  simp only [low u,← e,← natZ_step,natZ_inj,Nat.succ.injEq,u,true_and]

theorem is_top (p : Presents D z a F) (h : x ∈ insert a a) :
    ev (raised a F) x = natZ 0 ↔ x = a := by
  rcases mem_insert_iff.mp h with rfl|u
  · simp [top]
  obtain ⟨i,e⟩ := omegaZ_cases (p.1.1 x u)
  simp only [low u,← e,← natZ_step,natZ_inj,Nat.succ_ne_zero]
  exact iff_of_false id fun v => mem_irrefl a (v ▸ u)

theorem raised_inj (p : Presents D z a F) : Boundary.Injects (insert a a) omegaZ (raised a F) := by
  have val (x : Z) (h : x ∈ insert a a) : ev (raised a F) x ∈ omegaZ := by
    rcases mem_insert_iff.mp h with rfl|u
    · rw [top]; exact natZ_in_omega _
    obtain ⟨i,e⟩ := omegaZ_cases (p.1.1 x u)
    rw [low u,← e,← natZ_step]
    exact natZ_in_omega _
  refine ⟨val,?_⟩
  intro x h y u v
  obtain ⟨n,e⟩ := omegaZ_cases (val x h)
  cases n with
  | zero => exact ((is_top p h).mp e.symm).trans ((is_top p u).mp (e.trans v).symm).symm
  | succ n =>
    obtain ⟨d,j⟩ := (shifted p h n).mp e.symm
    obtain ⟨b,r⟩ := (shifted p u n).mp (e.trans v).symm
    exact p.1.2 _ d _ b (j.trans r.symm)

theorem larger (m : ModelsZF D) (p : Presents D z a F) (q : Presents D y (insert a a) (raised a F))
    (i j : ℕ) : natZ (Nat.pair (i+1) (j+1)) ∈ y ↔ natZ (Nat.pair i j) ∈ z := by
  rw [← num_eq m,← num_eq m,q.2 _ (natZ_in_omega _) _ (natZ_in_omega _),
    p.2 _ (natZ_in_omega _) _ (natZ_in_omega _)]
  constructor
  · rintro ⟨x,h,w,u,e,t,r⟩
    obtain ⟨l,g⟩ := (shifted p h i).mp e
    obtain ⟨b,d⟩ := (shifted p u j).mp t
    exact ⟨_,l,_,b,g,d,r⟩
  rintro ⟨x,h,w,u,e,t,r⟩
  have l : x ∈ insert a a := mem_insert_iff.mpr (.inr h)
  have b : w ∈ insert a a := mem_insert_iff.mpr (.inr u)
  exact ⟨_,l,_,b,(shifted p l i).mpr ⟨h,e⟩,(shifted p b j).mpr ⟨u,t⟩,r⟩

theorem final_col (m : ModelsZF D) (p : Presents D z a F) (q : Presents D y (insert a a) (raised a F))
    (i : ℕ) : natZ (Nat.pair (i+1) 0) ∈ y ↔ natZ (Nat.pair i i) ∈ z := by
  rw [← num_eq m,← num_eq m,q.2 _ (natZ_in_omega _) _ (natZ_in_omega _),
    p.2 _ (natZ_in_omega _) _ (natZ_in_omega _)]
  constructor
  · rintro ⟨x,h,_,_,e,_⟩
    obtain ⟨l,g⟩ := (shifted p h i).mp e
    exact ⟨_,l,_,l,g,g,.inr rfl⟩
  rintro ⟨x,h,_,_,e,_⟩
  have l : x ∈ insert a a := mem_insert_iff.mpr (.inr h)
  exact ⟨_,l,_,mem_insert _ _,(shifted p l i).mpr ⟨h,e⟩,top,.inl h⟩

theorem final_row (m : ModelsZF D) (p : Presents D z a F) (q : Presents D y (insert a a) (raised a F))
    (j : ℕ) : natZ (Nat.pair 0 j) ∈ y ↔ j = 0 := by
  rw [← num_eq m,q.2 _ (natZ_in_omega _) _ (natZ_in_omega _)]
  constructor
  · rintro ⟨x,h,w,u,e,t,r⟩
    obtain rfl := (is_top p h).mp e
    have eq : w = x := by
      rcases mem_insert_iff.mp u with b|b
      · exact b
      rcases r with v|v
      · exact (mem_asymm v b).elim
      exact v.symm
    subst w
    rw [top] at t
    exact natZ_inj.mp t.symm
  rintro rfl
  exact ⟨_,mem_insert _ _,_,mem_insert _ _,top,top,.inr rfl⟩

end Coding

end
end UniversalDet.Literature
