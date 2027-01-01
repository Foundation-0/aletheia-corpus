import MLQuotient

/-! Recover the full filter within the binary-tree extension.
    No choice of a family of deciding conditions is used. -/
namespace UniversalDet.MitchellChoice.Cut
noncomputable section
open ZFSet Iteration Forcing Search.Code Search.Code.Collapse Tri TA
variable {M N I J X Y P G H A B U p q x y z i : Z} {κ δ : Ord}

def recover (P H A B : Z) := P.sep fun p =>
  ∃ q ∈ H, ∃ u ∈ B, ∃ v ∈ P, pair u v ∈ A ∧ ∀ t ∈ p, t ∈ q ∨ t ∈ v

theorem recover_mem (m : ModelsZF N) (hp : P ∈ N) (h : H ∈ N) (a : A ∈ N) (b : B ∈ N) :
    recover P H A B ∈ N := by
  have e : Expressible (fun _ (w : Option (Fin 4) → Z) =>
      ∃ q ∈ w (some 1), ∃ u ∈ w (some 3), ∃ v ∈ w (some 0),
        pair u v ∈ w (some 2) ∧ ∀ t ∈ w none, t ∈ q ∨ t ∈ v) := by firstOrder
  exact e.sep m hp ![P,H,A,B] (by intro j; fin_cases j; exact hp; exact h; exact a; exact b)

variable (r : Columns.Ready M κ δ) (g : Generic M (Q M κ δ) (reverse (Q M κ δ)) G)
    (e : H = G ∩ R M κ δ)
include r g e

theorem recover_eq (t : TreeGen (extension M H) κ.toZFSet (branch M G κ δ)) :
    G = recover (Q M κ δ) H (graph M κ δ) (branch M G κ δ) := by
  have o := isOrdinal_toZFSet κ
  have c := cells_mem r.model r.row
  have h : Generic M (R M κ δ) (reverse (R M κ δ)) H := e.symm ▸ (factor r c g).1
  have b := base r c
  ext p
  constructor
  · intro hp
    have a := g.cond _ hp
    have d := delete r c a
    have del : p \ hole M κ δ ∈ H := e.symm ▸ mem_inter.mpr ⟨g.upward _ hp _
      (sep_subset d) (reverse_mem.mpr ⟨a,sep_subset d,fun _ k => (mem_sdiff.mp k).1⟩),d⟩
    obtain ⟨I,hi,upper⟩ := bound r a
    obtain ⟨J,Y,l,k⟩ := long (b.zf h) o (b.ground h r.row)
      (limit_tree r.cardinal r.model r.infinite.le) t hi
    obtain ⟨u,v⟩ := (in_branch r).mp l
    have inc := (o.mem ((node o).mp u).1).isTransitive _ k
    obtain ⟨q,hq,pq,vq⟩ := g.directed _ hp _ v
    refine mem_sep.mpr ⟨a,_,del,_,l,_,g.cond _ v,(at_graph r u).mpr rfl,?_⟩
    intro z hz
    by_cases j : z ∈ hole M κ δ
    · obtain ⟨x,y,w,_,rfl⟩ := mem_prod.mp j
      obtain ⟨i,_,s,hs,rfl⟩ := mem_prod.mp y
      obtain rfl := mem_singleton.mp hs
      have f := read_bit (X := Y) (inc (upper _ _ hz))
      have eq := (r.mem.mp (g.cond _ hq)).2.1 ((reverse_mem.mp pq).2.2 hz)
        ((reverse_mem.mp vq).2.2 f)
      exact .inr (eq.symm ▸ f)
    exact .inl (mem_sdiff.mpr ⟨hz,j⟩)
  intro hp
  obtain ⟨a,q,hq,u,l,v,_,f,cover⟩ := mem_sep.mp hp
  obtain ⟨I,X,rfl⟩ := parts (t.cond _ l)
  obtain ⟨s,j⟩ := (in_branch r).mp l
  have hv : v ∈ G := (at_graph r s).mp f ▸ j
  obtain ⟨z,hz,x,y⟩ := g.directed _ (mem_inter.mp (e ▸ hq : q ∈ G ∩ R M κ δ)).1 _ hv
  exact g.upward _ hz _ a (reverse_mem.mpr ⟨g.cond _ hz,a,fun t k =>
    (cover t k).elim (fun d => (reverse_mem.mp x).2.2 d) (fun d => (reverse_mem.mp y).2.2 d)⟩)

theorem binary_extension (t : TreeGen (extension M H) κ.toZFSet (branch M G κ δ)) :
    extension M G = extension (extension M H) (branch M G κ δ) := by
  have c := cells_mem r.model r.row
  have h : Generic M (R M κ δ) (reverse (R M κ δ)) H := e.symm ▸ (factor r c g).1
  have b := base r c
  have f : Base (extension M H) (nodes (extension M H) κ.toZFSet)
      (Tri.order (extension M H) κ.toZFSet) :=
    ⟨b.zf h,ground (b.zf h) (b.ground h r.row) (isOrdinal_toZFSet _)⟩
  have small := b.ground h
  have total := f.ground t
  have w := r.base.zf g
  have sub := r.base.ground g
  have gen := r.base.generic_mem g
  have low : extension M H ⊆ extension M G := evaluations_subset (eval_extension _ _) w sub
    (e.symm ▸ w.intersection gen (sub b.order.conditions))
  have hi : G ∈ extension (extension M H) (branch M G κ δ) := by
    conv => rhs; rw [recover_eq r g e t]
    exact recover_mem (f.zf t) (total (small r.internal)) (total (b.generic_mem h))
      (total (small (graph_mem r))) (f.generic_mem t)
  exact ZFSet.ext fun _ => ⟨fun z => evaluations_subset (eval_extension _ _) (f.zf t)
    (fun _ k => total (small k)) hi z,fun z => evaluations_subset (eval_extension _ _) w
      low (branch_mem r w sub gen) z⟩

theorem split (short : ∀ I ∈ κ.toZFSet, ∀ X ∈ extension M G, X ⊆ I → X ∈ M) :
    M ⊆ extension M H ∧ ModelsZF (extension M H) ∧
    TreeGen (extension M H) κ.toZFSet (branch M G κ δ) ∧
    extension M G = extension (extension M H) (branch M G κ δ) := by
  have c := cells_mem r.model r.row
  have h : Generic M (R M κ δ) (reverse (R M κ δ)) H := e.symm ▸ (factor r c g).1
  have b := base r c
  have w := r.base.zf g
  have sub := r.base.ground g
  have low : extension M H ⊆ extension M G := evaluations_subset (eval_extension _ _) w sub
    (e.symm ▸ w.intersection (r.base.generic_mem g) (sub b.order.conditions))
  have t := tree_generic r g e (old_nodes (b.ground h) (fun _ a _ l => short _ a _ (low l)))
  exact ⟨b.ground h,b.zf h,t,binary_extension r g e t⟩

#print axioms split
end
end UniversalDet.MitchellChoice.Cut
