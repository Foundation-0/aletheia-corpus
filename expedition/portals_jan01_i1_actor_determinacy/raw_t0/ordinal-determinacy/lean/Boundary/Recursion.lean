import Boundary.Uniform

/-! Uniform internal ordinal recursion. At i take the union of the
base ordinal and every earlier successor requirement. -/
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {K L : Z}

def jump (D K X : Z) := insert X X ∪ bound D (CountableIn D X) K
def rise (D K i F : Z) := K ∪ ⋃₀ (im i fun j => jump D K (ev F j))
def Run (D K i F : Z) := ∀ j ∈ i, ev F j = rise D K j F
def Stage (D K i X : Z) :=
  i.IsOrdinal ∧ ∃ F ∈ D, Run D K i F ∧ X = rise D K i F
def level (D K i : Z) := pickValue D (Stage D K i)

theorem rise_iff : x ∈ rise D K i F ↔ x ∈ K ∨ ∃ j ∈ i, x ∈ jump D K (ev F j) := by
  rw [rise,mem_union,mem_sUnion]
  apply or_congr Iff.rfl
  exact ⟨fun ⟨_,h,e⟩ => by obtain ⟨j,a,rfl⟩ := im_iff.mp h; exact ⟨j,a,e⟩,
    fun ⟨_,a,e⟩ => ⟨_,im_iff.mpr ⟨_,a,rfl⟩,e⟩⟩

theorem Run.unique (o : i.IsOrdinal) (a : Run D K i F) (b : Run D K i G) :
    rise D K i F = rise D K i G := by
  have k (j : Z) (t : j ∈ i) : ev F j = ev G j := by
    induction j using ZFSet.mem_wf.induction with
    | h j ih =>
      rw [a _ t,b _ t]
      ext z
      rw [rise_iff,rise_iff]
      apply or_congr Iff.rfl
      exact exists_congr fun y => and_congr_right fun h => by rw [ih y h (o.mem_trans h t)]
  ext x
  rw [rise_iff,rise_iff]
  exact or_congr Iff.rfl (exists_congr fun y => and_congr_right fun h => by rw [k y h])

theorem Stage.unique (a : Stage D K i X) (b : Stage D K i Y) : X = Y := by
  obtain ⟨o,_,_,k,rfl⟩ := a
  obtain ⟨_,_,_,t,rfl⟩ := b
  exact k.unique o t

theorem level_definable (m : ModelsZF D) (hk : K ∈ D) : Fn D (level D K) := by
  apply Tm.pickValueOf (p := fun v x => Stage D K (v ()) x) m
  · unfold Stage Run rise jump bound
    uniform
  · exact fun _ _ _ _ _ _ a b => a.unique b

theorem level_rec (m : ModelsZF D) (hk : K ∈ D) (hi : i ∈ D) (o : i.IsOrdinal) :
    level D K i = rise D K i (graphOn i (level D K)) := by
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    have hf := graph_mem (q := level D K) m hi (level_definable m hk)
    have old : rise D K i (graphOn i (level D K)) ∈ D := by
      unfold rise
      apply m.un hk
      apply m.union
      apply im_mem m hi
      unfold jump bound
      uniform
    have r : Run D K i (graphOn i (level D K)) := by
      intro j a
      rw [ev_graph a,ih j a (m.trans _ hi a) (o.mem a)]
      ext x
      rw [rise_iff,rise_iff]
      apply or_congr Iff.rfl
      exact exists_congr fun y => and_congr_right fun h => by
        rw [ev_graph h,ev_graph (o.mem_trans h a)]
    exact pickValue_eq (p := Stage D K i) (fun _ _ _ _ a b => a.unique b) old ⟨o,_,hf,r,rfl⟩

theorem level_iff (m : ModelsZF D) (hk : K ∈ D) (hi : i ∈ D) (o : i.IsOrdinal) :
    x ∈ level D K i ↔ x ∈ K ∨ ∃ j ∈ i, x ∈ jump D K (level D K j) := by
  rw [level_rec m hk hi o,rise_iff]
  apply or_congr Iff.rfl
  exact exists_congr fun y => and_congr_right fun h => by rw [ev_graph h]

theorem level_base (m : ModelsZF D) (hk : K ∈ D) : level D K ∅ = K := by
  ext x
  simp only [level_iff m hk m.empty isOrdinal_empty,notMem_empty,false_and,
    exists_const_iff,and_false,or_false]

theorem level_ge (m : ModelsZF D) (hk : K ∈ D) (hi : i ∈ D) (o : i.IsOrdinal) :
    K ⊆ level D K i := fun _ t => (level_iff m hk hi o).mpr (.inl t)

theorem jump_le (m : ModelsZF D) (hk : K ∈ D) (hi : i ∈ D) (o : i.IsOrdinal) (a : j ∈ i) :
    jump D K (level D K j) ⊆ level D K i :=
  fun _ t => (level_iff m hk hi o).mpr (.inr ⟨_,a,t⟩)

theorem strict (m : ModelsZF D) (hk : K ∈ D) (hi : i ∈ D) (o : i.IsOrdinal) (a : j ∈ i) :
    level D K j ∈ level D K i :=
  jump_le m hk hi o a (mem_union.mpr (.inl (mem_insert _ _)))

theorem bound_le (m : ModelsZF D) (hk : K ∈ D) (hi : i ∈ D) (o : i.IsOrdinal) (a : j ∈ i) :
    bound D (CountableIn D (level D K j)) K ⊆ level D K i :=
  fun _ t => jump_le m hk hi o a (mem_union.mpr (.inr t))

theorem join_ord (a : X.IsOrdinal) (b : Y.IsOrdinal) : (X ∪ Y).IsOrdinal := by
  apply Listing.ordinal_iff.mp
  intro i h j t
  rcases mem_union.mp h with l|l
  · exact ⟨mem_union.mpr (.inl (a.mem_trans t l)),fun _ z => (a.mem l).mem_trans z t⟩
  · exact ⟨mem_union.mpr (.inr (b.mem_trans t l)),fun _ z => (b.mem l).mem_trans z t⟩

theorem level_ord (m : ModelsZF D) (hk : K ∈ D) (ok : K.IsOrdinal)
    (hi : i ∈ D) (o : i.IsOrdinal) : (level D K i).IsOrdinal := by
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    rw [level_rec m hk hi o]
    apply join_ord ok
    apply union_ord
    intro X hx
    obtain ⟨j,hj,rfl⟩ := im_iff.mp hx
    rw [ev_graph hj]
    have b := m.trans _ hi hj
    exact join_ord (isOrdinal_succ (ih j hj b (o.mem hj)))
      (hart_spec m (m.product (m.power _ (countable_in m ((level_definable m hk).val b))) hk)).2.1

theorem level_succ (m : ModelsZF D) (hk : K ∈ D) (hi : i ∈ D) (o : i.IsOrdinal) :
    level D K (insert i i) = jump D K (level D K i) := by
  have e := m.adjoin hi hi
  have l := isOrdinal_succ o
  ext x
  refine ⟨fun t => ?_,fun t => jump_le m hk e l (mem_insert _ _) t⟩
  rcases (level_iff m hk e l).mp t with h|⟨j,a,h⟩
  · exact mem_union.mpr (.inl (mem_insert_of_mem _ (level_ge m hk hi o h)))
  rcases mem_insert_iff.mp a with rfl|b
  · exact h
  exact mem_union.mpr (.inl (mem_insert_of_mem _ (jump_le m hk hi o b h)))

theorem level_limit (m : ModelsZF D) (hk : K ∈ D) (hi : i ∈ D) (o : i.IsOrdinal)
    (ne : i.Nonempty) (lim : ∀ j ∈ i, ∃ z ∈ i, j ∈ z) :
    level D K i = ⋃₀ (im i (level D K)) := by
  ext x
  rw [level_iff m hk hi o,mem_sUnion]
  constructor
  · rintro (h|⟨j,a,h⟩)
    · obtain ⟨j,a⟩ := ne
      exact ⟨_,im_iff.mpr ⟨_,a,rfl⟩,level_ge m hk (m.trans _ hi a) (o.mem a) h⟩
    obtain ⟨z,b,c⟩ := lim j a
    exact ⟨_,im_iff.mpr ⟨_,b,rfl⟩,jump_le m hk (m.trans _ hi b) (o.mem b) c h⟩
  · rintro ⟨_,a,h⟩
    obtain ⟨j,b,rfl⟩ := im_iff.mp a
    exact .inr ⟨_,b,mem_union.mpr (.inl (mem_insert_of_mem _ h))⟩

theorem level_cofinal (m : ModelsZF D) (hk : K ∈ D) (ok : K.IsOrdinal)
    (hi : i ∈ D) (o : i.IsOrdinal) : i ⊆ level D K i := by
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro j a
    have t := m.trans _ hi a
    have z := (level_ord m hk ok t (o.mem a)).notMem_iff_subset (o.mem a)
    by_contra no
    exact z.mpr (ih _ a t (o.mem a))
      (((o.mem a).notMem_iff_subset (level_ord m hk ok hi o)).mp no (strict m hk hi o a))


end
end UniversalDet.Boundary

