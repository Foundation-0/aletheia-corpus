import Intrinsic.TagBasis

/-! Transport the two whole-law diagonals to the tagged base. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z l r s w : Z}

namespace Tag

theorem join_fine (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hl : l ∈ D) (hr : r ∈ D) (hx : X ∈ D) (hy : Y ∈ D) (law : TagLaw D X Y H) :
    Fine D (base l r X Y)
      (push D (CountableIn D (base l r X Y)) H (merge D l r X Y)) := by
  intro z hz
  obtain ⟨u,first,second,_⟩ := law
  apply (push_iff (mem_powers.mpr ⟨TA.cone_mem m (base_mem m hl hr hx hy) hz,sep_subset⟩)).mpr
  have h := fun w hw => merge_mem m dc hl hr hx hy (w := w) hw
  rcases element.mp hz with ⟨x,k,rfl⟩|⟨y,k,rfl⟩
  · have q := quasi_ultra m dc ta hx
    have a := q.fine _ k
    have b := (first _ (q.measure.onAlgebra a)).mpr a
    apply (AE.of_mem b).mono u
    intro w hw e
    refine mem_sep.mpr ⟨h _ hw,?_⟩
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_prod.mp hw
    rw [merge_at hs ht]
    exact element.mpr (.inl ⟨_,(mem_sep.mp (pair_mem_prod.mp e).1).2,rfl⟩)
  · have q := quasi_ultra m dc ta hy
    have a := q.fine _ k
    have b := (second _ (q.measure.onAlgebra a)).mpr a
    apply (AE.of_mem b).mono u
    intro w hw e
    refine mem_sep.mpr ⟨h _ hw,?_⟩
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_prod.mp hw
    rw [merge_at hs ht]
    exact element.mpr (.inr ⟨_,(mem_sep.mp (pair_mem_prod.mp e).2).2,rfl⟩)

def pull (I X E l : Z) (f : Z → Z) := graphOn X fun x =>
  I.sep (fun w => f w ∈ ev E (pair l x))

theorem pull_rule {f : Z → Z} (m : ModelsZF D) (u : IsMeasure D I H)
    (hl : l ∈ D) (hx : X ∈ D) (he : E ∈ D) (d : Fn D f)
    (large : ∀ x ∈ X, AE H (fun w => f w ∈ ev E (pair l x))) :
    pull I X E l f ∈ D ∧ IsFunc X H (pull I X E l f) := by
  have a := dom u
  constructor
  · apply graph_mem m hx
    model
  · apply graph_fn
    intro x k
    have b := m.trans _ hx k
    apply (large x k).to_sep u
    apply Rel.sep m a
    model

theorem join_normal (m : ModelsZF D) (dc : DC D)
    (hl : l ∈ D) (hr : r ∈ D) (hx : X ∈ D) (hy : Y ∈ D) (law : TagLaw D X Y H)
    (v : IsMeasure D (CountableIn D (base l r X Y))
      (push D (CountableIn D (base l r X Y)) H (merge D l r X Y))) :
    Normal D (base l r X Y)
      (push D (CountableIn D (base l r X Y)) H (merge D l r X Y)) := by
  intro E he fn
  obtain ⟨u,_,_,d₁,d₂⟩ := law
  have g := merge_fn m hl hr hx hy
  have p := pull_rule m u hl hx he g (fun x k =>
    (mem_sep.mp (value fn (element.mpr (.inl ⟨x,k,rfl⟩)))).2)
  have q := pull_rule m u hr hy he g (fun y k =>
    (mem_sep.mp (value fn (element.mpr (.inr ⟨y,k,rfl⟩)))).2)
  have a := d₁ _ p.1 p.2
  have b := d₂ _ q.1 q.2
  apply (push_iff (mem_powers.mpr ⟨diagonal_mem m (base_mem m hl hr hx hy) v.internal he,
    sep_subset⟩)).mpr
  apply (AE.of_mem (u.inter _ a _ b)).mono u
  intro w hw e
  have t₀ := merge_mem m dc hl hr hx hy hw
  refine mem_sep.mpr ⟨t₀,?_⟩
  intro z hz
  have z₀ := (countable_parts t₀).2 hz
  refine ⟨_,value fn z₀,entry fn z₀,?_⟩
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_prod.mp hw
  rw [merge_at hs ht] at hz
  rcases element.mp hz with ⟨x,k,rfl⟩|⟨y,k,rfl⟩
  · have l₀ := (pair_filterPairs.mp (mem_inter.mp e).1).2 x k
    rw [pull,ev_graph ((countable_parts hs).2 k)] at l₀
    exact (mem_sep.mp l₀).2
  · have r₀ := (pair_filterPairs.mp (mem_inter.mp e).2).2 y k
    rw [pull,ev_graph ((countable_parts ht).2 k)] at r₀
    exact (mem_sep.mp r₀).2

theorem join_eq (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hl : l ∈ D) (hr : r ∈ D) (hx : X ∈ D) (hy : Y ∈ D) (law : TagLaw D X Y H) :
    push D (CountableIn D (base l r X Y)) H (merge D l r X Y) = quasi D (base l r X Y) := by
  have a := base_mem m hl hr hx hy
  have v := push_measure m law.1 (countable_in m a) (merge_fn m hl hr hx hy)
    (AE.of_all law.1 (fun _ e => merge_mem m dc hl hr hx hy e))
  exact fine_eq_quasi m dc ta a ⟨v,join_fine m dc ta hl hr hx hy law,
    join_normal m dc hl hr hx hy law v⟩

theorem split_eq (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hl : l ∈ D) (hr : r ∈ D) (ne : l ≠ r)
    (hx : X ∈ D) (hy : Y ∈ D) (law : TagLaw D X Y H) :
    H = push D (prod (CountableIn D X) (CountableIn D Y))
      (quasi D (base l r X Y)) (separate l r X Y) := by
  have a := base_mem m hl hr hx hy
  have q := (quasi_ultra m dc ta a).measure
  have v := push_measure m q (dom law.1) (separate_fn m hl hr hx hy)
    (AE.of_all q (fun _ e => separate_mem m hl hr hx hy e))
  apply agree m law.1 v
  intro E k
  have h := law.1.onAlgebra k
  have b := (mem_powers.mp h).1
  apply (push_iff h).mpr
  rw [← join_eq m dc ta hl hr hx hy law]
  apply (push_event m law.1 (countable_in m a) (merge_fn m hl hr hx hy)
    (AE.of_all law.1 (fun _ e => merge_mem m dc hl hr hx hy e))
    (p := fun w => separate l r X Y w ∈ E)
    ((separate_fn m hl hr hx hy).mem (Tm.const b))).mpr
  exact (AE.of_mem k).mono law.1 (fun _ hw e => by rwa [separate_merge ne hw])

end Tag

end
end UniversalDet.Intrinsic
