import MLBranch

/-! The branch meets dense sets from the extension by the remaining cells. -/
namespace UniversalDet.MitchellChoice.Cut
noncomputable section
open ZFSet Iteration Forcing Search.Code Search.Code.Collapse Tri TA
variable {M N I J X Y G H A U p q x y z i : Z} {κ δ : Ord}

def request (T A U : Z) := T.sep fun p => ∃ u ∈ U, ∃ v ∈ T, pair u v ∈ A ∧ ∀ t ∈ v, t ∈ p

theorem request_mem {S : Z} (m : ModelsZF M) (s : S ∈ M) (a : A ∈ M) (u : U ∈ M) :
    request S A U ∈ M := by
  have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ u ∈ v (some 2), ∃ b ∈ v (some 0), pair u b ∈ v (some 1) ∧ ∀ t ∈ b, t ∈ v none) := by
    firstOrder
  exact code.sep m s ![S,A,U] (by intro j; fin_cases j; exact s; exact a; exact u)

variable (r : Columns.Ready M κ δ)
include r

theorem alone (h : Generic M (R M κ δ) (reverse (R M κ δ)) H)
    (a : pair I X ∈ nodes M κ.toZFSet) : block I X ∈ T M κ δ H := by
  have o := isOrdinal_toZFSet κ
  obtain ⟨i,hx,_⟩ := (node o).mp a
  have b := block_condition r i hx
  have c := delete r (cells_mem r.model r.row) b
  obtain ⟨s,hs⟩ := h.nonempty
  apply (in_remnant r (cells_mem r.model r.row) h).mpr
  refine ⟨b,h.upward _ hs _ c (reverse_mem.mpr ⟨h.cond _ hs,c,?_⟩)⟩
  intro t j
  obtain ⟨l,f⟩ := mem_sdiff.mp j
  exact (f (block_sub r a l)).elim

theorem den (h : Generic M (R M κ δ) (reverse (R M κ δ)) H)
    (eq : nodes N κ.toZFSet = nodes M κ.toZFSet)
    (d : Dense (fun u => u ∈ nodes N κ.toZFSet) (relates (Tri.order N κ.toZFSet)) U)
    (hp : p ∈ T M κ δ H) :
    ∃ q ∈ request (T M κ δ H) (graph M κ δ) U,
      relates (Successor.induced (reverse (Q M κ δ)) (T M κ δ H)) q p := by
  have c := cells_mem r.model r.row
  obtain ⟨a,k⟩ := (in_remnant r c h).mp hp
  obtain ⟨I,X,l,s⟩ := finish r a
  have low : pair I X ∈ nodes N κ.toZFSet := eq.symm ▸ l
  obtain ⟨u,hu,t⟩ := d.2.1 _ low
  obtain ⟨J,Y,rfl⟩ := parts (d.1 _ hu)
  have high : pair J Y ∈ nodes M κ.toZFSet := eq ▸ d.1 _ hu
  have b := (linked (d.1 _ hu) low).mp t
  obtain ⟨good,same⟩ := combine r a high (fun _ j => b (s j))
  have z := (in_remnant r c h).mpr ⟨good,same.symm ▸ k⟩
  exact ⟨_,mem_sep.mpr ⟨z,_,hu,_,alone r h high,(at_graph r high).mpr rfl,
    fun _ j => mem_union.mpr (.inr j)⟩,Successor.imposed.mpr
    ⟨reverse_mem.mpr ⟨good,a,fun _ j => mem_union.mpr (.inl j)⟩,z,hp⟩⟩

theorem tree_generic (g : Generic M (Q M κ δ) (reverse (Q M κ δ)) G)
    (e : H = G ∩ R M κ δ)
    (eq : nodes (extension M H) κ.toZFSet = nodes M κ.toZFSet) :
    TreeGen (extension M H) κ.toZFSet (branch M G κ δ) := by
  let N := extension M H
  have c := cells_mem r.model r.row
  have a := base r c
  have h : Generic M (R M κ δ) (reverse (R M κ δ)) H := e.symm ▸ (factor r c g).1
  have t := Successor.tail_generic r.base a (proj r c) g h e
  have b := Successor.tail_base r.base a h
  have o := isOrdinal_toZFSet κ
  have sub : branch M G κ δ ⊆ nodes N κ.toZFSet := by unfold N; rw [eq]; exact sep_subset
  have top : pair ∅ ∅ ∈ nodes M κ.toZFSet := by
    have z : ∅ ∈ κ.toZFSet := by simpa using
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans r.infinite)
    exact (top_node r.model o z).1
  refine ⟨?_,fun _ k => sub k,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := g.nonempty
    have k := block_condition r ((node o).mp top).1 r.model.empty (X := ∅)
    refine ⟨_,(in_branch r).mpr ⟨top,g.upward _ hp _ k (reverse_mem.mpr ⟨g.cond _ hp,k,?_⟩)⟩⟩
    intro t l
    obtain ⟨i,u,_⟩ := block_form l
    exact (notMem_empty i u).elim
  · intro u hu v hv le
    obtain ⟨I,X,rfl⟩ := parts (sub hu)
    obtain ⟨J,Y,rfl⟩ := parts hv
    have v' := eq ▸ hv
    have k := block_condition r ((node o).mp v').1 ((node o).mp v').2.1
    have l := ((in_branch r).mp hu).2
    exact (in_branch r).mpr ⟨v',g.upward _ l _ k
      (reverse_mem.mpr ⟨g.cond _ l,k,(linked (sub hu) hv).mp le⟩)⟩
  · intro u hu v hv
    obtain ⟨I,X,rfl⟩ := parts (sub hu)
    obtain ⟨J,Y,rfl⟩ := parts (sub hv)
    obtain ⟨u',x⟩ := (in_branch r).mp hu
    obtain ⟨v',y⟩ := (in_branch r).mp hv
    obtain ⟨p,hp,l,k⟩ := g.directed _ x _ y
    have q := ground (a.zf h) (a.ground h r.row) o
    rcases comparable r u' v' (g.cond _ hp) (reverse_mem.mp l).2.2 (reverse_mem.mp k).2.2 with w|w
    · exact ⟨_,hv,(linked (sub hv) (sub hu)).mpr w,q.refl _ (sub hv)⟩
    exact ⟨_,hu,q.refl _ (sub hu),(linked (sub hu) (sub hv)).mpr w⟩
  intro U hd d
  obtain ⟨p,hp,w⟩ := b.meet t (request_mem (a.zf h) b.order.conditions
    (a.ground h (graph_mem r)) hd) (fun _ u => den r h eq d (t.cond _ u))
  obtain ⟨_,u,hu,v,hv,f,cov⟩ := mem_sep.mp w
  exact ⟨_,mem_sep.mpr ⟨eq ▸ d.1 _ hu,_,g.upward _ hp _ (sep_subset hv)
    (reverse_mem.mpr ⟨g.cond _ hp,sep_subset hv,cov⟩),f⟩,hu⟩

#print axioms tree_generic
end
end UniversalDet.MitchellChoice.Cut
