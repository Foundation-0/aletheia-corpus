import Erdos1183.TreeFoot

/-! Moving between a finite subset with its induced order and its image
in the original weighted poset. Descendants keep the original elements. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {A B U : Finset α} {X Y : Finset ↥A}

def extend {A : Finset α} (X : Finset ↥A) := X.image (fun x => x.val)

def restrict (A U : Finset α) := univ.filter fun x : ↥A => x.val ∈ U

omit [PartialOrder α] [Fintype α] in
@[simp] theorem mem_extend {x : ↥A} : x.val ∈ extend X ↔ x ∈ X := by
  rw [extend,mem_image]
  exact ⟨by rintro ⟨y,hy,he⟩; exact Subtype.ext he ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

omit [PartialOrder α] [Fintype α] in
@[simp] theorem mem_restrict {x : ↥A} : x ∈ restrict A U ↔ x.val ∈ U := by
  simp [restrict]

omit [PartialOrder α] [Fintype α] in
theorem extend_sub (X : Finset ↥A) : extend X ⊆ A := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact y.property

omit [PartialOrder α] [Fintype α] in
theorem extend_mono (h : X ⊆ Y) : extend X ⊆ extend Y := image_mono _ h

omit [PartialOrder α] [Fintype α] in
@[simp] theorem restrict_extend (X : Finset ↥A) : restrict A (extend X) = X := by
  ext
  simp

omit [PartialOrder α] [Fintype α] in
theorem extend_restrict (h : U ⊆ A) : extend (restrict A U) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_restrict.mp hy
  · intro hx
    exact mem_image.mpr ⟨⟨x,h hx⟩,mem_restrict.mpr hx,rfl⟩

omit [PartialOrder α] [Fintype α] in
@[simp] theorem extend_full (A : Finset α) : extend (univ : Finset ↥A) = A := by
  apply Subset.antisymm (extend_sub _)
  exact fun x hx => mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩

omit [PartialOrder α] [Fintype α] in
theorem extend_weight (wt : α → ℕ) (X : Finset ↥A) :
    weight wt (extend X) = weight (fun x : ↥A => wt x.val) X := by
  exact sum_image (fun _ _ _ _ h => Subtype.ext h)

omit [PartialOrder α] [Fintype α] in
theorem extend_weight_full (wt : α → ℕ) (A : Finset α) :
    weight (fun x : ↥A => wt x.val) univ = weight wt A := by
  rw [← extend_weight,extend_full]

theorem extend_trace (h : X ∈ traces Y) : extend X ∈ traces (extend Y) := by
  obtain ⟨hs,hi⟩ := mem_traces.mp h
  refine mem_traces.mpr ⟨extend_mono hs,?_⟩
  intro x y hx hy hxy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact mem_extend.mpr (hi ha hb hxy)

theorem restrict_trace (h : U ∈ traces (extend Y)) : restrict A U ∈ traces Y := by
  obtain ⟨hs,hi⟩ := mem_traces.mp h
  refine mem_traces.mpr ⟨fun _ hx => mem_extend.mp (hs (mem_restrict.mp hx)),?_⟩
  intro a b ha hb hab
  exact mem_restrict.mpr (hi (mem_extend.mpr ha) (mem_restrict.mp hb) hab)

theorem extend_trace_eq (h : U ∈ traces (extend Y)) : extend (restrict A U) = U :=
  extend_restrict ((mem_traces.mp h).1.trans (extend_sub _))

theorem trace_univ (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] :
    traces (univ : Finset α) = ideals α := by
  ext X
  rw [mem_traces,mem_ideals]
  exact ⟨fun h _ _ hxy hy => h.2 (mem_univ _) hy hxy,
         fun h => ⟨subset_univ _,fun _ _ _ hy hxy => h hxy hy⟩⟩

theorem extend_ideal (h : IsIdeal X) : extend X ∈ traces A := by
  have h1 : X ∈ traces (univ : Finset ↥A) := by rw [trace_univ]; exact mem_ideals.mpr h
  simpa only [extend_full] using extend_trace h1

theorem card_traces_extend (X : Finset ↥A) :
    (traces (extend X)).card = (traces X).card :=
  card_nbij' (restrict A) extend
    (fun _ h => restrict_trace h) (fun _ h => extend_trace h)
    (fun _ h => extend_trace_eq h) (fun _ _ => restrict_extend _)

theorem card_traces_ideals (A : Finset α) : (traces A).card = (ideals ↥A).card := by
  simpa only [trace_univ,extend_full] using card_traces_extend (univ : Finset ↥A)

omit [Fintype α] in
theorem Apart.extend (h : Apart X Y) : Apart (Tree.extend X) (Tree.extend Y) := by
  intro x y hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact h ha hb

omit [DecidableEq α] [Fintype α] in
theorem Apart.restrict_right (h : Apart A B) (hu : U ⊆ B) : Apart A U :=
  fun _ _ hx hy => h hx (hu hy)



theorem restrict_ideal (h : U ∈ traces A) : IsIdeal (restrict A U) := by
  have h1 : U ∈ traces (extend (univ : Finset ↥A)) := by rwa [extend_full]
  have h2 := restrict_trace h1
  rw [trace_univ,mem_ideals] at h2
  exact h2

theorem split_extend {Z : Finset α} (h : Z ∈ traces (B ∪ extend X)) :
    Z ∩ B ∈ traces B ∧ restrict A (Z ∩ extend X) ∈ traces X ∧
      Z ∩ B ∪ extend (restrict A (Z ∩ extend X)) = Z := by
  have hb := trace_restrict subset_union_left h
  have hx := trace_restrict subset_union_right h
  exact ⟨hb,restrict_trace hx,by rw [extend_trace_eq hx]; exact trace_pair_split h⟩

theorem sum_pair_extend (h : Apart B (extend X)) (f : Finset α → ℝ) :
    (∑ Z ∈ traces (B ∪ extend X), f Z) =
      ∑ p ∈ traces B ×ˢ traces X, f (p.1 ∪ extend p.2) := by
  symm
  apply sum_nbij' (fun p => p.1 ∪ extend p.2) (fun Z => (Z ∩ B, restrict A (Z ∩ extend X)))
  · intro p hp
    exact h.trace_pair (mem_product.mp hp).1 (extend_trace (mem_product.mp hp).2)
  · intro Z hz
    exact mem_product.mpr ⟨(split_extend hz).1,(split_extend hz).2.1⟩
  · intro p hp
    obtain ⟨hb,hx⟩ := mem_product.mp hp
    exact Prod.ext (h.trace_pair_left hb (extend_trace hx))
      (by rw [h.trace_pair_right hb (extend_trace hx),restrict_extend])
  · exact fun _ hz => (split_extend hz).2.2
  · exact fun _ _ => rfl

theorem pair_weight {V : Finset α} (h : Apart B (extend X)) (wt : α → ℕ)
    (hv : V ∈ traces B) (hy : Y ∈ traces X) :
    weight wt (V ∪ extend Y) = weight wt V + weight (fun x : ↥A => wt x.val) Y := by
  rw [← extend_weight]
  exact sum_union (h.disjoint.mono (mem_traces.mp hv).1 (extend_mono (mem_traces.mp hy).1))

end Erdos1183.Tree

