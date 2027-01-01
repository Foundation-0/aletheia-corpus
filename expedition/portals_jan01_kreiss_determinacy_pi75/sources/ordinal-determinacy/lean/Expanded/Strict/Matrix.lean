import MLRecover

/-! Reconstruct a full matrix generic from an arbitrary residual
generic and a generic branch over its extension. The tree of
conditions must agree, but the branch need not be a given one. -/
namespace UniversalDet.Expanded.Matrix
noncomputable section
open ZFSet Iteration Forcing Search.Code Search.Code.Collapse TA
open MitchellChoice MitchellChoice.Tri MitchellChoice.Cut
variable {M N H g G P S A D B I J X Y u v p q : Z} {κ δ : Ord}

/-- In the residual extension, these nodes can meet a prescribed
ground dense set together with a condition in H. -/
def readyNodes (S P H A D : Z) :=
  S.sep fun u => ∃ v ∈ P, pair u v ∈ A ∧ ∃ q ∈ H, ∃ p ∈ D, ∀ t ∈ p, t ∈ q ∨ t ∈ v

/-- In the ground, fix the desired initial binary block B. -/
def readyRest (N S P A D B : Z) :=
  N.sep fun q => ∃ u ∈ S, ∃ v ∈ P, pair u v ∈ A ∧ (∀ z ∈ B, z ∈ v) ∧
    ∃ p ∈ D, ∀ t ∈ p, t ∈ q ∨ t ∈ v

theorem nodes_internal (m : ModelsZF M) (s : S ∈ M) (p : P ∈ M)
    (h : H ∈ M) (a : A ∈ M) (d : D ∈ M) : readyNodes S P H A D ∈ M := by
  have e : Expressible (fun _ (w : Option (Fin 4) → Z) =>
      ∃ v ∈ w (some 0), pair (w none) v ∈ w (some 2) ∧
      ∃ q ∈ w (some 1), ∃ p ∈ w (some 3), ∀ t ∈ p, t ∈ q ∨ t ∈ v) := by firstOrder
  exact e.sep m s ![P,H,A,D] (by intro j; fin_cases j; exact p; exact h; exact a; exact d)

theorem rest_internal (m : ModelsZF M) (n : N ∈ M) (s : S ∈ M) (p : P ∈ M)
    (a : A ∈ M) (d : D ∈ M) (b : B ∈ M) : readyRest N S P A D B ∈ M := by
  have e : Expressible (fun _ (w : Option (Fin 5) → Z) =>
      ∃ u ∈ w (some 0), ∃ v ∈ w (some 1), pair u v ∈ w (some 2) ∧ (∀ z ∈ w (some 4), z ∈ v) ∧
      ∃ p ∈ w (some 3), ∀ t ∈ p, t ∈ w none ∨ t ∈ v) := by firstOrder
  exact e.sep m n ![S,P,A,D,B] (by intro j; fin_cases j; exact s; exact p; exact a; exact d; exact b)

variable (r : Columns.Ready M κ δ)
include r

theorem merge (a : pair I X ∈ nodes M κ.toZFSet) (b : q ∈ R M κ δ) :
    q ∪ block I X ∈ Q M κ δ := by
  apply (combine r (sep_subset b) a ?_).1
  intro t h
  exact ((mem_sep.mp b).2 t (mem_inter.mp h).1 (mem_inter.mp h).2).elim

/-- Below each residual condition, preserve the specified initial
block and find a matrix meeting the ground dense set. -/
theorem rest_dense (d : Dense (fun p => p ∈ Q M κ δ) (relates (reverse (Q M κ δ))) D)
    (a : pair I X ∈ nodes M κ.toZFSet) (b : q ∈ R M κ δ) :
    ∃ z ∈ readyRest (R M κ δ) (nodes M κ.toZFSet) (Q M κ δ) (graph M κ δ) D (block I X),
      relates (reverse (R M κ δ)) z q := by
  obtain ⟨p,pd,le⟩ := d.2.1 _ (merge r a b)
  have hp := d.1 _ pd
  have ext := (reverse_mem.mp le).2.2
  obtain ⟨J,Y,t,sub⟩ := finish r hp
  have o := isOrdinal_toZFSet κ
  have hv := block_condition r ((node o).mp t).1 ((node o).mp t).2.1
  have k := delete r (cells_mem r.model r.row) hp
  refine ⟨_,mem_sep.mpr ⟨k,_,t,_,hv,(at_graph r t).mpr rfl,?_,_,pd,?_⟩,
    reverse_mem.mpr ⟨k,b,?_⟩⟩
  · intro x h
    exact sub (mem_inter.mpr ⟨ext (mem_union.mpr (.inr h)),block_sub r a h⟩)
  · intro x h
    by_cases i : x ∈ hole M κ δ
    · exact .inr (sub (mem_inter.mpr ⟨h,i⟩))
    exact .inl (mem_sdiff.mpr ⟨h,i⟩)
  · intro x h
    exact mem_sdiff.mpr ⟨ext (mem_union.mpr (.inl h)),(mem_sep.mp b).2 _ h⟩

variable (h : Generic M (R M κ δ) (reverse (R M κ δ)) H)
    (eq : nodes (extension M H) κ.toZFSet = nodes M κ.toZFSet)
include h eq

theorem nodes_dense (hd : D ∈ M)
    (d : Dense (fun p => p ∈ Q M κ δ) (relates (reverse (Q M κ δ))) D)
    (a : u ∈ nodes (extension M H) κ.toZFSet) :
    ∃ z ∈ readyNodes (nodes M κ.toZFSet) (Q M κ δ) H (graph M κ δ) D,
      relates (Tri.order (extension M H) κ.toZFSet) z u := by
  obtain ⟨I,X,rfl⟩ := parts a
  have t : pair I X ∈ nodes M κ.toZFSet := eq ▸ a
  have b := base r (cells_mem r.model r.row)
  have v := block_condition r ((node (isOrdinal_toZFSet κ)).mp t).1
    ((node (isOrdinal_toZFSet κ)).mp t).2.1
  obtain ⟨q,hq,z⟩ := b.meet h
    (rest_internal r.model b.order.conditions (nodes_mem r.model r.row) r.internal
      (graph_mem r) hd (r.model.trans _ r.internal v))
    (fun _ x => rest_dense r d t (h.cond _ x))
  obtain ⟨_,u,w,p,hp,f,sub,y⟩ := mem_sep.mp z
  obtain ⟨J,Y,rfl⟩ := parts w
  obtain rfl := (at_graph r w).mp f
  exact ⟨_,mem_sep.mpr ⟨w,_,hp,f,q,hq,y⟩,(linked (eq.symm ▸ w) a).mpr (fun _ k => sub _ k)⟩

variable (t : TreeGen (extension M H) κ.toZFSet g)
include t

omit h in
/-- Deleting any number of entries of a combined condition gives
a member of the recovered filter provided it is itself a condition. -/
theorem exact_form :
    p ∈ recover (Q M κ δ) H (graph M κ δ) g ↔
    p ∈ Q M κ δ ∧ ∃ q ∈ H, ∃ I X, pair I X ∈ g ∧ p ⊆ q ∪ block I X := by
  rw [recover,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q,k,u,l,v,_,f,s⟩
    obtain ⟨I,X,rfl⟩ := parts (t.cond _ l)
    have a : pair I X ∈ nodes M κ.toZFSet := eq ▸ t.cond _ l
    obtain rfl := (at_graph r a).mp f
    exact ⟨_,k,_,_,l,fun _ e => mem_union.mpr (s _ e)⟩
  rintro ⟨q,k,I,X,l,s⟩
  have a : pair I X ∈ nodes M κ.toZFSet := eq ▸ t.cond _ l
  obtain ⟨i,x,_⟩ := (node (isOrdinal_toZFSet κ)).mp a
  exact ⟨_,k,_,l,_,block_condition r i x,(at_graph r a).mpr rfl,fun _ e => mem_union.mp (s e)⟩

theorem full (k : q ∈ H) (l : pair I X ∈ g) :
    q ∪ block I X ∈ recover (Q M κ δ) H (graph M κ δ) g :=
  (exact_form r eq t).mpr ⟨merge r (eq ▸ t.cond _ l) (h.cond _ k),_,k,_,_,l,fun _ j => j⟩

theorem generic :
    Generic M (Q M κ δ) (reverse (Q M κ δ)) (recover (Q M κ δ) H (graph M κ δ) g) := by
  have dform := fun {p} => (exact_form r eq t (p := p)).mp
  refine ⟨?_,fun _ j => (dform j).1,?_,?_,?_⟩
  · obtain ⟨q,k⟩ := h.nonempty
    obtain ⟨u,l⟩ := t.nonempty
    obtain ⟨I,X,rfl⟩ := parts (t.cond _ l)
    exact ⟨_,full r h eq t k l⟩
  · intro p a q b le
    obtain ⟨_,u,k,I,X,l,s⟩ := dform a
    exact (exact_form r eq t).mpr ⟨b,_,k,_,_,l,fun _ e => s ((reverse_mem.mp le).2.2 e)⟩
  · intro p a q b
    obtain ⟨hp,u,k,I,X,l,s⟩ := dform a
    obtain ⟨hq,v,n,J,Y,j,e⟩ := dform b
    obtain ⟨w,hw,wu,wv⟩ := h.directed _ k _ n
    obtain ⟨z,hz,zi,zj⟩ := t.directed _ l _ j
    obtain ⟨K,Z',rfl⟩ := parts (t.cond _ hz)
    have i1 := (linked (t.cond _ hz) (t.cond _ l)).mp zi
    have i2 := (linked (t.cond _ hz) (t.cond _ j)).mp zj
    have m := full r h eq t hw hz
    have hm := (dform m).1
    refine ⟨_,m,reverse_mem.mpr ⟨hm,hp,?_⟩,reverse_mem.mpr ⟨hm,hq,?_⟩⟩
    · intro x y
      exact mem_union.mpr ((mem_union.mp (s y)).imp (fun j => (reverse_mem.mp wu).2.2 j)
        (fun j => i1 j))
    intro x y
    exact mem_union.mpr ((mem_union.mp (e y)).imp (fun j => (reverse_mem.mp wv).2.2 j)
      (fun j => i2 j))
  intro D hd d
  have b := base r (cells_mem r.model r.row)
  have f : Base (extension M H) (nodes (extension M H) κ.toZFSet)
      (Tri.order (extension M H) κ.toZFSet) :=
    ⟨b.zf h,ground (b.zf h) (b.ground h r.row) (isOrdinal_toZFSet _)⟩
  have inside := b.ground h
  obtain ⟨u,y,z⟩ := f.meet t (nodes_internal (b.zf h)
    (inside (nodes_mem r.model r.row)) (inside r.internal) (b.generic_mem h)
    (inside (graph_mem r)) (inside hd)) (fun _ l => nodes_dense r h eq hd d (t.cond _ l))
  obtain ⟨_,v,hv,k,q,hq,p,hp,s⟩ := mem_sep.mp z
  exact ⟨_,mem_sep.mpr ⟨d.1 _ hp,_,hq,_,y,_,hv,k,s⟩,hp⟩

theorem residual_eq :
    recover (Q M κ δ) H (graph M κ δ) g ∩ R M κ δ = H := by
  ext p
  rw [mem_inter,exact_form r eq t]
  constructor
  · rintro ⟨⟨_,q,k,I,X,l,s⟩,a⟩
    have z := block_sub r (eq ▸ t.cond _ l : pair I X ∈ nodes M κ.toZFSet)
    apply h.upward _ k _ a (reverse_mem.mpr ⟨h.cond _ k,a,?_⟩)
    intro i b
    exact (mem_union.mp (s b)).resolve_right fun e => (mem_sep.mp a).2 _ b (z e)
  intro k
  obtain ⟨u,l⟩ := t.nonempty
  obtain ⟨I,X,rfl⟩ := parts (t.cond _ l)
  exact ⟨⟨sep_subset (h.cond _ k),_,k,_,_,l,fun _ b => mem_union.mpr (.inl b)⟩,h.cond _ k⟩

theorem branch_eq :
    branch M (recover (Q M κ δ) H (graph M κ δ) g) κ δ = g := by
  ext u
  constructor
  · intro hu
    obtain ⟨I,X,rfl⟩ := parts (mem_sep.mp hu).1
    obtain ⟨a,b⟩ := (in_branch r).mp hu
    obtain ⟨_,q,k,J,Y,l,s⟩ := (exact_form r eq t).mp b
    have x : pair I X ∈ nodes (extension M H) κ.toZFSet := eq.symm ▸ a
    apply t.upward _ l _ x ((linked (t.cond _ l) x).mpr ?_)
    intro i e
    exact (mem_union.mp (s e)).resolve_left fun d =>
      (mem_sep.mp (h.cond _ k)).2 _ d (block_sub r a e)
  intro l
  obtain ⟨I,X,rfl⟩ := parts (t.cond _ l)
  have a : pair I X ∈ nodes M κ.toZFSet := eq ▸ t.cond _ l
  obtain ⟨i,x,_⟩ := (node (isOrdinal_toZFSet κ)).mp a
  obtain ⟨q,k⟩ := h.nonempty
  exact (in_branch r).mpr ⟨a,(exact_form r eq t).mpr
    ⟨block_condition r i x,_,k,_,_,l,fun _ e => mem_union.mpr (.inr e)⟩⟩

/-- A new tree generic, with the old residual generic kept fixed,
gives a matrix generic and exactly the iterated extension. -/
theorem reassemble :
    ∃ L, Generic M (Q M κ δ) (reverse (Q M κ δ)) L ∧
      L ∩ R M κ δ = H ∧ branch M L κ δ = g ∧
      extension M L = extension (extension M H) g := by
  have a := generic r h eq t
  have b := residual_eq r h eq t
  have e := branch_eq r h eq t
  refine ⟨_,a,b,e,?_⟩
  have z := binary_extension r a b.symm (e.symm ▸ t)
  rwa [e] at z

end
end UniversalDet.Expanded.Matrix
