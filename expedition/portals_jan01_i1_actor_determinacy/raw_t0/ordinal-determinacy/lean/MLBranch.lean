import MLBlocks

/-! The graph translating tree nodes to matrices belongs to the
    original ground. It gives a name-free presentation of the branch. -/
namespace UniversalDet.MitchellChoice.Cut
noncomputable section
open ZFSet Iteration Forcing Search.Code Search.Code.Collapse Tri TA
variable {M N I J X Y G H A p q x y z i : Z} {κ δ : Ord}

def Code (M K e b u p : Z) :=
  ∃ I ∈ K, ∃ X ∈ M, u = pair I X ∧
    (∀ i ∈ I, ∃ a ∈ M, a = pair i b ∧ ((i ∈ X ∧ pair a b ∈ p) ∨ (i ∉ X ∧ pair a e ∈ p))) ∧
    (∀ t ∈ p, ∃ i ∈ I, ∃ a ∈ M, a = pair i b ∧
      ((i ∈ X ∧ t = pair a b) ∨ (i ∉ X ∧ t = pair a e)))

theorem code_iff (m : ModelsZF M) (k : κ.toZFSet ∈ M)
    (a : pair I X ∈ nodes M κ.toZFSet) :
    Code M κ.toZFSet ∅ one (pair I X) p ↔ p = block I X := by
  have ⟨h,b,_⟩ := (node (isOrdinal_toZFSet κ)).mp a
  have loc (i) (j : i ∈ I) := loc_mem m (m.trans _ (m.trans _ k h) j)
  constructor
  · rintro ⟨_,_,_,_,e,u,v⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    ext t
    constructor
    · intro l
      obtain ⟨i,hi,_,_,rfl,w⟩ := v t l
      rcases w with ⟨f,rfl⟩|⟨f,rfl⟩ <;>
        simpa only [bit,f,ite_true,ite_false,not_false_eq_true,location] using
          (read_bit (X := X) hi)
    intro l
    obtain ⟨i,hi,rfl⟩ := block_form l
    obtain ⟨_,_,rfl,w⟩ := u i hi
    rcases w with ⟨f,q⟩|⟨f,q⟩ <;> simpa [bit,f,location] using q
  rintro rfl
  refine ⟨I,h,X,b,rfl,?_,?_⟩
  · intro i hi
    refine ⟨_,loc i hi,rfl,?_⟩
    by_cases f : i ∈ X
    · exact .inl ⟨f,by simpa [bit,f] using (read_bit (X := X) hi)⟩
    exact .inr ⟨f,by simpa [bit,f] using (read_bit (X := X) hi)⟩
  intro t l
  obtain ⟨i,hi,rfl⟩ := block_form l
  refine ⟨i,hi,_,loc i hi,rfl,?_⟩
  by_cases f : i ∈ X <;> simp [bit,f]

def graph (M : Z) (κ δ : Ord) := filterPairs (prod (nodes M κ.toZFSet) (Q M κ δ))
  (Code M κ.toZFSet ∅ one)

def branch (M G : Z) (κ δ : Ord) :=
  (nodes M κ.toZFSet).sep fun u => ∃ p ∈ G, pair u p ∈ graph M κ δ

variable (r : Columns.Ready M κ δ)
include r

theorem graph_mem : graph M κ δ ∈ M := by
  have e : Definable (α := Fin 3) (fun W v u p => Code W (v 0) (v 1) (v 2) u p) := by
    intro α f u p
    unfold Code
    firstOrder
  exact internal_pairs r.model (r.model.product (nodes_mem r.model r.row) r.internal) (@e)
    (v := ![κ.toZFSet,∅,one])
    (by intro i; fin_cases i; exact r.row; exact r.model.empty; exact unit_mem r.model)

theorem at_graph (a : pair I X ∈ nodes M κ.toZFSet) :
    pair (pair I X) p ∈ graph M κ δ ↔ p = block I X := by
  rw [graph,pair_filterPairs,pair_mem_prod,code_iff r.model r.row a]
  obtain ⟨h,b,_⟩ := (node (isOrdinal_toZFSet κ)).mp a
  exact ⟨And.right,by rintro rfl; exact ⟨⟨a,block_condition r h b⟩,rfl⟩⟩

theorem in_branch :
    pair I X ∈ branch M G κ δ ↔ pair I X ∈ nodes M κ.toZFSet ∧ block I X ∈ G := by
  rw [branch,mem_sep]
  apply and_congr_right
  intro a
  simp_rw [at_graph r a]
  simp

theorem branch_mem (m : ModelsZF N) (sub : M ⊆ N) (gen : G ∈ N) :
    branch M G κ δ ∈ N := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ p ∈ v (some 0), pair (v none) p ∈ v (some 1)) := by firstOrder
  exact e.sep m (sub (nodes_mem r.model r.row)) ![G,graph M κ δ]
    (by intro i; fin_cases i; exact gen; exact sub (graph_mem r))

omit r in
theorem old_nodes (sub : M ⊆ N) (short : ∀ I ∈ κ.toZFSet, ∀ X ∈ N, X ⊆ I → X ∈ M) :
    nodes N κ.toZFSet = nodes M κ.toZFSet := by
  have o := isOrdinal_toZFSet κ
  ext p
  constructor
  · intro h
    obtain ⟨I,X,rfl⟩ := parts h
    obtain ⟨u,v,d⟩ := (node o).mp h
    exact (node o).mpr ⟨u,short _ u _ v d,d⟩
  intro h
  obtain ⟨I,X,rfl⟩ := parts h
  obtain ⟨u,v,d⟩ := (node o).mp h
  exact (node o).mpr ⟨u,sub v,d⟩

omit r in
theorem linked (a : pair I X ∈ nodes N κ.toZFSet) (b : pair J Y ∈ nodes N κ.toZFSet) :
    relates (Tri.order N κ.toZFSet) (pair I X) (pair J Y) ↔ block J Y ⊆ block I X := by
  rw [relates,stepOrder (isOrdinal_toZFSet κ) a b,block_order]
  exact and_congr Iff.rfl ⟨fun e i h => (e i h).symm,fun e i h => (e i h).symm⟩

theorem comparable (a : pair I X ∈ nodes M κ.toZFSet) (b : pair J Y ∈ nodes M κ.toZFSet)
    (hp : p ∈ Q M κ δ) (c : block I X ⊆ p) (d : block J Y ⊆ p) :
    block I X ⊆ block J Y ∨ block J Y ⊆ block I X := by
  have o := isOrdinal_toZFSet κ
  have u := o.mem ((node o).mp a).1
  have v := o.mem ((node o).mp b).1
  have e (i) (h : i ∈ I) (l : i ∈ J) : i ∈ X ↔ i ∈ Y :=
    bit_eq.mp ((r.mem.mp hp).2.1 (c (read_bit h)) (d (read_bit l)))
  rcases u.mem_or_subset v with h|h
  · have sub := v.isTransitive _ h
    exact .inl (block_order.mpr ⟨sub,fun i l => e i l (sub l)⟩)
  exact .inr (block_order.mpr ⟨h,fun i l => (e i (h l) l).symm⟩)

#print axioms graph_mem
end
end UniversalDet.MitchellChoice.Cut
