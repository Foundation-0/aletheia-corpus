import Cutoffs.Successor

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

/-- Zero steps give the starting cardinal. Each additional step takes
the least larger cardinal of D. -/
def FiniteNext (D : Z) (δ : Ord) : ℕ → Ord → Prop
  | 0, β => β = δ
  | n+1, β => ∃ κ, FiniteNext D δ n κ ∧ Next D κ β

theorem FiniteNext.mem {n : ℕ} (h : FiniteNext D δ n β) (hd : δ.toZFSet ∈ D) : β.toZFSet ∈ D := by
  cases n with
  | zero => rw [FiniteNext] at h; exact h.symm ▸ hd
  | succ n => obtain ⟨_,_,t⟩ := h; exact t.mem

theorem finite_exists (m : ModelsZF D) (hd : δ.toZFSet ∈ D) (n : ℕ) :
    ∃! β : Ord, FiniteNext D δ n β := by
  induction n with
  | zero => exact ⟨δ,rfl,fun _ e => e⟩
  | succ n ih =>
    obtain ⟨κ,h,k⟩ := ih
    have t := FiniteNext.mem h hd
    obtain ⟨β,b⟩ := next_exists m t
    refine ⟨β,⟨κ,h,b⟩,?_⟩
    rintro τ ⟨ν,a,c⟩
    obtain rfl := k ν a
    exact le_antisymm (upper m c (b.initial m t) (b.above m t))
      (upper m b (c.initial m t) (c.above m t))

def SuccessorGraph (D : Z) (δ : Ord) (N : Z) (β : Ord) :=
  N ∈ omegaZ ∧ ∃ F ∈ D, IsFunc (insert N N) (insert β.toZFSet β.toZFSet) F ∧
    ev F (natZ 0) = δ.toZFSet ∧ ev F N = β.toZFSet ∧
    ∀ i ∈ N, ∃ κ ν : Ord, ev F i = κ.toZFSet ∧ ev F (insert i i) = ν.toZFSet ∧
      CardinalIn D ν ∧ κ < ν ∧ ∀ τ : Ord, CardinalIn D τ → κ < τ → ν ≤ τ

theorem successor_graph (m : ModelsZF D) (hd : δ.toZFSet ∈ D) (n : ℕ) :
    FiniteNext D δ n β ↔ SuccessorGraph D δ (natZ n) β := by
  constructor
  · intro h
    induction n generalizing β with
    | zero =>
      rw [FiniteNext] at h
      subst β
      have a := natZ_mem m 0
      exact ⟨natZ_in_omega 0,_,graph_mem m (m.adjoin a a) (q := fun _ => δ.toZFSet)
        (Tm.const hd),graph_fn fun _ _ => mem_insert _ _,ev_graph (mem_insert _ _),
        ev_graph (mem_insert _ _),fun _ e => by simp [natZ] at e⟩
    | succ n ih =>
      obtain ⟨κ,k,b⟩ := h
      have t := FiniteNext.mem k hd
      obtain ⟨_,F,hf,f,u,v,x⟩ := ih k
      classical
      let N := natZ (n+1)
      have hn := natZ_mem m (n+1)
      have hb := b.mem
      let g (i : Z) := if i = N then β.toZFSet else ev F i
      have hg : Fn D g := by unfold g N; model
      have le : κ.toZFSet ∈ β.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (b.above m t)
      have map (i : Z) (a : i ∈ insert N N) : g i ∈ insert β.toZFSet β.toZFSet := by
        unfold g
        split
        · exact mem_insert _ _
        rename_i e
        have j := (mem_insert_iff.mp a).resolve_left e
        unfold N at j
        rw [natZ_step] at j
        rcases mem_insert_iff.mp (value f j) with z|z
        · rw [z]; exact mem_insert_of_mem _ le
        exact mem_insert_of_mem _ ((isOrdinal_toZFSet _).mem_trans z le)
      have old (i : Z) (a : i ∈ N) : ev (graphOn (insert N N) g) i = ev F i := by
        rw [ev_graph (mem_insert_of_mem N a)]
        exact ite_eq_right (fun e => mem_irrefl _ (e ▸ a))
      have last : ev (graphOn (insert N N) g) N = β.toZFSet := by
        rw [ev_graph (mem_insert N N)]; exact ite_eq_left rfl
      refine ⟨natZ_in_omega _,_,graph_mem m (m.adjoin hn hn) hg,graph_fn map,
        (old _ (natZ_lt.mpr (Nat.zero_lt_succ _))).trans u,last,?_⟩
      intro i a
      have c := old _ a
      rw [natZ_step] at a
      rcases mem_insert_iff.mp a with rfl|e
      · exact ⟨κ,β,c.trans v,by rw [← natZ_step n]; exact last,(next_iff m t).mp b⟩
      obtain ⟨j,l,rfl⟩ := natZ_cases e
      obtain ⟨η,τ,y,z,r⟩ := x _ e
      refine ⟨η,τ,c.trans y,?_,r⟩
      rw [← natZ_step j,old _ (natZ_lt.mpr (Nat.succ_lt_succ l)),natZ_step j]
      exact z
  rintro ⟨_,F,_,_,a,b,c⟩
  have step (j : ℕ) (l : j ≤ n) : ∃ κ : Ord, FiniteNext D δ j κ ∧ ev F (natZ j) = κ.toZFSet := by
    induction j with
    | zero => exact ⟨_,rfl,a⟩
    | succ j ih =>
      obtain ⟨κ,k,d⟩ := ih (by omega)
      obtain ⟨η,τ,t,v,r⟩ := c _ (natZ_lt.mpr (show j < n from l))
      obtain rfl := Ordinal.toZFSet_injective (d.symm.trans t)
      exact ⟨τ,⟨κ,k,(next_iff m (FiniteNext.mem k hd)).mpr r⟩,by rw [natZ_step]; exact v⟩
  obtain ⟨κ,k,t⟩ := step n le_rfl
  exact Ordinal.toZFSet_injective (t.symm.trans b) ▸ k

end
end UniversalDet.Cutoffs
