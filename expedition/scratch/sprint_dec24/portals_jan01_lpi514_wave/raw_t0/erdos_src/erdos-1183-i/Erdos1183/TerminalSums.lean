import Erdos1183.TerminalGrowth
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite sumsets of independent normalized factors. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {A : α → Finset ℕ} {X Y Z : Finset α} {x : α} {u v : ℕ}

def maxVal (A : α → Finset ℕ) (x : α) : ℕ := (A x).sup id

omit [DecidableEq α] in
theorem le_maxVal (hx : u ∈ A x) : u ≤ maxVal A x := le_sup (f := id) hx

omit [DecidableEq α] in
theorem maxVal_mem (hn : (A x).Nonempty) : maxVal A x ∈ A x := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (A x) hn id
  exact (show maxVal A x = i from he).symm ▸ hi

def Normalized (A : α → Finset ℕ) (X : Finset α) : Prop :=
  ∀ x ∈ X, 0 ∈ A x ∧ ∃ w ∈ A x, 0 < w

omit [DecidableEq α] in
theorem Normalized.sub (h : Normalized A X) (hy : Y ⊆ X) : Normalized A Y :=
  fun x hx => h x (hy hx)

omit [DecidableEq α] in
theorem Normalized.maximum (h : Normalized A X) (hx : x ∈ X) : maxVal A x ∈ A x :=
  maxVal_mem ⟨_,(h x hx).1⟩

noncomputable def sums (A : α → Finset ℕ) (X : Finset α) : Finset ℕ :=
  (range (weight (maxVal A) X + 1)).filter fun z =>
    ∃ f : α → ℕ, (∀ x ∈ X, f x ∈ A x) ∧ weight f X = z

omit [DecidableEq α] in
@[simp] theorem mem_sums : u ∈ sums A X ↔
    ∃ f : α → ℕ, (∀ x ∈ X, f x ∈ A x) ∧ weight f X = u := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨f,hf,rfl⟩ := h
  exact mem_range.mpr (Nat.lt_succ_of_le (sum_le_sum fun x hx => le_maxVal (hf x hx)))

omit [DecidableEq α] in
theorem sums_zero (h : ∀ x ∈ X, 0 ∈ A x) : 0 ∈ sums A X :=
  mem_sums.mpr ⟨fun _ => 0,h,by simp [weight]⟩

theorem sums_add (hd : Disjoint X Y) (hx : u ∈ sums A X) (hy : v ∈ sums A Y) :
    u+v ∈ sums A (X ∪ Y) := by
  obtain ⟨f,hf,rfl⟩ := mem_sums.mp hx
  obtain ⟨g,hg,rfl⟩ := mem_sums.mp hy
  let k := fun x => if x ∈ X then f x else g x
  have hX : ∀ x ∈ X, k x = f x := fun _ hx => ite_eq_left hx
  have hY : ∀ x ∈ Y, k x = g x :=
    fun _ hy => ite_eq_right (fun hx => disjoint_left.mp hd hx hy)
  refine mem_sums.mpr ⟨k,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h | h
    · rw [hX x h]
      exact hf x h
    · rw [hY x h]
      exact hg x h
  · rw [weight,sum_union hd,sum_congr rfl hX,sum_congr rfl hY]
    rfl

theorem sums_mono (h : ∀ x ∈ Y, 0 ∈ A x) (hx : X ⊆ Y) : sums A X ⊆ sums A Y := by
  intro z hz
  have hu : 0 ∈ sums A (Y \ X) := sums_zero fun _ h' => h _ (sdiff_subset h')
  have hs := sums_add sdiff_disjoint hu hz
  rwa [Nat.zero_add,sdiff_union_of_subset hx] at hs

omit [DecidableEq α] in
theorem sums_single (hx : u ∈ A x) : u ∈ sums A {x} := by
  exact mem_sums.mpr ⟨fun _ => u,by simpa using hx,by simp [weight]⟩

theorem sums_insert (hi : x ∉ Y) (hx : v ∈ A x) (hy : u ∈ sums A Y) :
    u+v ∈ sums A (insert x Y) := by
  have hd : Disjoint Y {x} := disjoint_singleton_right.mpr hi
  simpa [union_comm] using sums_add hd hy (sums_single hx)

theorem sum_shifts (h : ∀ x ∈ X, 0 ∈ A x)
    {w : α → ℕ} (hw : ∀ x ∈ X, w x ∈ A x) : Shifts (sums A) X w := by
  refine ⟨⟨0,sums_zero (by simp)⟩,?_,?_⟩
  · exact fun _ _ hy hz => sums_mono (fun _ hx => h _ (hz hx)) hy
  · exact fun _ _ _ hx hn _ hu => sums_insert hn (hw _ hx) hu

/-- Pick a prescribed sort of direction from a block of eligible
summands. Every selected block is disjoint from its complement. -/
theorem block_row (P : α → ℕ → Prop) {T D : ℕ} (hT : 0 < T)
    (h : Normalized A X) (hc : (sums A X).card ≤ 2^D)
    (hy : Y ⊆ X) (hk : (D+1)*T ≤ Y.card)
    (hp : ∀ x ∈ Y, ∃ w ∈ A x, P x w) :
    ∃ Z ⊆ Y, Z.card = (D+1)*T ∧ ∃ i ∈ Z, ∃ w ∈ A i, P i w ∧
      ∃ a, row a w T ⊆ sums A Z := by
  obtain ⟨Z,hz,hz'⟩ := exists_subset_card_eq hk
  choose! f hf hf' using hp
  have hx := hz.trans hy
  have hm : sums A Z ⊆ sums A X := sums_mono (fun _ hx => (h _ hx).1) hx
  have hs := sum_shifts (X := Z) (fun _ hi => (h _ (hx hi)).1)
    (w := f) (fun _ hi => hf _ (hz hi))
  obtain ⟨i,hi,a,ha⟩ := hs.ap hT hz'.ge ((card_le_card hm).trans hc)
  exact ⟨Z,hz,hz',i,hi,f i,hf i (hz hi),hf' i (hz hi),a,ha⟩

end Erdos1183.Terminal
