import Erdos1183.Track

/-! Simultaneous parity partition of any rank-one system of integer lifts. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


def OnLine (s : Finset α) (h f : α → ℤ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, h i * f j = h j * f i

variable {f g h : α → ℤ}

omit [LinearOrder α] in
theorem OnLine.restrict {r : Finset α} (hf : OnLine s h f) (hr : r ⊆ s) :
    OnLine r h f := fun i hi j hj => hf i (hr hi) j (hr hj)

omit [LinearOrder α] in
theorem OnLine.det (hf : OnLine s h f) (hg : OnLine s h g)
    (hp : ∀ i ∈ s, h i ≠ 0) (i : α) (hi : i ∈ s) (j : α) (hj : j ∈ s) :
    f i * g j = f j * g i := by
  apply mul_left_cancel₀ (hp i hi)
  calc
    _ = f i * (h i * g j) := by ring
    _ = g i * (h j * f i) := by rw [hg i hi j hj]; ring
    _ = _ := by rw [← hf i hi j hj]; ring

omit [LinearOrder α] in
/-- Any coordinate with an odd value serves as pivot, simultaneously for
every proportional vector. Even if the family of vectors is infinite. -/
theorem common_parity (hp : ∀ i ∈ s, h i ≠ 0) :
    ∃ tag : α → Bool, ∀ f, OnLine s h f →
      ∀ i ∈ s, ∀ j ∈ s, tag i = tag j → f i % 2 = f j % 2 := by
  by_cases ex : ∃ g, OnLine s h g ∧ ∃ a ∈ s, g a % 2 = 1
  · obtain ⟨g,hg,a,ha,ho⟩ := ex
    refine ⟨fun i => decide (g i % 2 = 0),?_⟩
    intro f hf i hi j hj he
    have hh : g i % 2 = g j % 2 := by
      simp only [decide_eq_decide] at he
      omega
    have hu := congrArg (· % 2) (hf.det hg hp i hi a ha)
    have hv := congrArg (· % 2) (hf.det hg hp j hj a ha)
    rw [Int.mul_emod,ho,mul_one,Int.emod_emod,Int.mul_emod (f a),hh] at hu
    rw [Int.mul_emod,ho,mul_one,Int.emod_emod,Int.mul_emod (f a)] at hv
    exact hu.trans hv.symm
  · push Not at ex
    exact ⟨fun _ => false,fun f hf i hi j hj _ => by
      have := ex f hf i hi
      have := ex f hf j hj
      omega⟩

def FlatOn (s r : Finset α) (h : α → ℤ) : Prop :=
  r ⊆ s ∧ ∀ f, OnLine s h f →
      ∀ i ∈ r, ∀ j ∈ r, f i % 2 = f j % 2

omit [LinearOrder α] in
theorem parity_count [DecidableEq β] {F : α → β}
    (hp : ∀ i ∈ s, h i ≠ 0)
    (hh : ∀ r, FlatOn s r h → (r.image F).card ≤ k) :
    (s.image F).card ≤ 2*k := by
  obtain ⟨tag,ht⟩ := common_parity hp
  have hc : ∀ b, ((s.filter (fun i => tag i = b)).image F).card ≤ k := by
    intro b
    apply hh
    exact ⟨filter_subset _ _,fun f hf i hi j hj =>
      ht f hf i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)⟩
  calc
    _ ≤ ((s.filter (fun i => tag i = false)).image F ∪
         (s.filter (fun i => tag i = true)).image F).card := by
      apply card_le_card
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      cases he : tag i
      · exact mem_union_left _ (mem_image_of_mem F (mem_filter.mpr ⟨hi,he⟩))
      · exact mem_union_right _ (mem_image_of_mem F (mem_filter.mpr ⟨hi,he⟩))
    _ ≤ _ := by rw [two_mul]; exact (card_union_le _ _).trans (Nat.add_le_add (hc _) (hc _))

theorem paired_count [DecidableEq β] {F : α → β}
    (hp : ∀ i ∈ s, h i ≠ 0)
    (hh : ∀ r t, FlatOn s r h → FlatOn r t h → Track t F k) :
    (s.image F).card ≤ 4*(k+1) := by
  rw [show 4*(k+1) = 2*(2*(k+1)) by ring]
  apply parity_count hp
  intro r hr
  exact parity_count (h := h) (fun i hi => hp i (hr.1 hi))
    (fun t ht => (hh r t hr ht).card)

end
end Erdos1183.Row
