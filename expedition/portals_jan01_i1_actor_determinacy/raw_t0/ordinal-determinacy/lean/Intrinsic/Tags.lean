import Intrinsic.TagNormal

/-! The canonical splitting law and agreement of the two independent constructions. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z l r s w : Z}


def Tagged (X Y : Z) := Tag.base ∅ {∅} X Y

def SplitTag (X Y : Z) := Tag.separate ∅ {∅} X Y

def JoinTag (D X Y : Z) := Tag.merge D ∅ {∅} X Y

theorem tag_ne : (∅ : Z) ≠ ({∅} : Z) := by
  intro e
  have h : (∅ : Z) ∈ ({∅} : Z) := mem_singleton.mpr rfl
  exact mem_irrefl _ (e.symm ▸ h)

theorem tag_bijection (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (hy : Y ∈ D) :
    let W := prod (CountableIn D X) (CountableIn D Y)
    let T := CountableIn D (Tagged X Y)
    graphOn W (JoinTag D X Y) ∈ D ∧ graphOn T (SplitTag X Y) ∈ D ∧
    IsFunc W T (graphOn W (JoinTag D X Y)) ∧ IsFunc T W (graphOn T (SplitTag X Y)) ∧
    (∀ w ∈ W, SplitTag X Y (JoinTag D X Y w) = w) ∧
    ∀ z ∈ T, JoinTag D X Y (SplitTag X Y z) = z := by
  have a := m.empty
  have b := m.sing a
  have c := m.product (countable_in m hx) (countable_in m hy)
  have d := countable_in m (Tag.base_mem m a b hx hy)
  exact ⟨graph_mem m c (Tag.merge_fn m a b hx hy),graph_mem m d (Tag.separate_fn m a b hx hy),
    graph_fn (fun _ h => Tag.merge_mem m dc a b hx hy h),
    graph_fn (fun _ h => Tag.separate_mem m a b hx hy h),
    fun _ h => Tag.separate_merge tag_ne h, fun _ h => Tag.merge_separate m a b hx hy h⟩

theorem tag_unique (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (law : TagLaw D X Y H) :
    H = push D (prod (CountableIn D X) (CountableIn D Y))
      (quasi D (Tagged X Y)) (SplitTag X Y) :=
  Tag.split_eq m dc ta m.empty (m.sing m.empty) tag_ne hx hy law

def transpose (I J E : Z) := filterPairs (prod J I) (fun t i => pair i t ∈ E)

theorem transpose_pair (hi : i ∈ I) (ht : t ∈ J) :
    pair t i ∈ transpose I J E ↔ pair i t ∈ E :=
  pair_filterPairs.trans (and_iff_right (pair_mem_prod.mpr ⟨ht,hi⟩))

theorem transpose_mem (m : ModelsZF D) (hi : I ∈ D) (hj : J ∈ D)
    (h : E ∈ powers D (prod I J)) : transpose I J E ∈ powers D (prod J I) := by
  have he := (mem_powers.mp h).1
  have e : transpose I J E =
      (prod J I).sep (fun w => ∃ t ∈ J, ∃ i ∈ I, w = pair t i ∧ pair i t ∈ E) := by
    ext w
    rw [transpose,filterPairs,mem_sep,mem_sep]
    apply and_congr_right
    intro a
    refine ⟨?_,fun ⟨t,_,i,_,eq,b⟩ => ⟨t,i,eq,b⟩⟩
    rintro ⟨t,i,rfl,b⟩
    exact ⟨_,(pair_mem_prod.mp a).1,_,(pair_mem_prod.mp a).2,rfl,b⟩
  rw [e]
  refine mem_powers.mpr ⟨Rel.sep m (m.product hj hi) ?_,sep_subset⟩
  model

theorem tag_swap (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (law : TagLaw D X Y H) (rev : TagLaw D Y X G)
    (h : E ∈ powers D (prod (CountableIn D X) (CountableIn D Y))) :
    E ∈ H ↔ transpose (CountableIn D X) (CountableIn D Y) E ∈ G := by
  have a := m.empty
  have b := m.sing a
  have k := transpose_mem m (countable_in m hx) (countable_in m hy) h
  have same : Tag.base {∅} ∅ Y X = Tag.base ∅ {∅} X Y := by
    ext z
    rw [Tag.element,Tag.element,or_comm]
  rw [Tag.split_eq m dc ta a b tag_ne hx hy law,Tag.split_eq m dc ta b a tag_ne.symm hy hx rev,
    same,push_iff h,push_iff k]
  apply AE.congr (quasi_ultra m dc ta (Tag.base_mem m a b hx hy)).measure
  intro w hw
  exact (transpose_pair (Tag.part_small m a hx hw) (Tag.part_small m b hy hw)).symm

end
end UniversalDet.Intrinsic
