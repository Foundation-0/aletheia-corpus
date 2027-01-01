import Erdos1183.TerminalGiantAligned

/-! Monotone scalar batches for the first-site estimate. Group
the leader weights dyadically after capping at the node length.
All active candidates above the lower endpoint are then frozen
together. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {V : Window α} {s t u v B T M H N q : ℕ}
variable {wt : α → ℕ} {cw : β → ℕ} {J : Tree.Extension α}
variable {G : Finset α} {x : α}

def coarse (wt : α → ℕ) (T B : ℕ) := Tree.heavy wt (max T (B-1))

omit [PartialOrder α] [DecidableEq α] in
theorem mem_coarse (hB : 0 < B) :
    x ∈ coarse wt T B ↔ T < wt x ∧ B ≤ wt x := by
  simp [coarse,Tree.heavy]
  omega

omit [PartialOrder α] [DecidableEq α] in
theorem coarse_sub (wt : α → ℕ) (T B : ℕ) :
    coarse wt T B ⊆ Tree.heavy wt T := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(le_max_left _ _).trans_lt (mem_filter.mp hx).2⟩

def size (N q B : ℕ) := 2*(N/B+q)+N/B+1

theorem size_cost (q : ℕ) (hn : B ≤ N) : size N q B * B ≤ (2*q+4)*N := by
  have h1 := Nat.div_mul_le_self N B
  have h2 := Nat.mul_le_mul_left q hn
  unfold size
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.add_mul,one_mul,Nat.add_mul,Nat.mul_assoc]
  omega

omit [PartialOrder α] [PartialOrder β] [DecidableEq α] [DecidableEq β] in
theorem coarse_count (hB : 0 < B) (hn : weight wt univ ≤ N) (hq : Fintype.card β ≤ q) :
    (coarse (combined wt cw) T B).card ≤ N/B + q := by
  have hs : coarse (combined wt cw) T B ⊆ (Tree.heavy wt (B-1)).disjSum univ := by
    rintro (x|x) hx
    · have hh : B ≤ wt x := ((mem_coarse hB).mp hx).2
      exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    · exact inr_mem_disjSum.mpr (mem_univ _)
  have he := Tree.heavy_count wt (B-1)
  rw [Nat.sub_add_cancel hB] at he
  have hh := card_le_card hs
  rw [card_disjSum,card_univ] at hh
  exact hh.trans (Nat.add_le_add ((Nat.le_div_iff_mul_le hB).mpr (he.trans hn)) hq)

def lane (V : Window α) (wt : α → ℕ) (J : ℕ → Finset α) (G : Finset α) (B t : ℕ) :=
  V.mask G t + weight wt (J t \ G)/B

omit [Fintype α] in
theorem lane_ordered {R : ℕ → Finset α} (hr : Monotone R)
    (hle : s ≤ t) (he : lane V wt R G B s = lane V wt R G B t) :
    V.mask G s = V.mask G t ∧ weight wt (R s \ G)/B = weight wt (R t \ G)/B := by
  have h₁ : V.entered G s ⊆ V.entered G t := fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans hle⟩
  have h₂ : V.expired G s ⊆ V.expired G t := fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le hle⟩
  have hh := Nat.add_le_add (card_le_card h₁) (card_le_card h₂)
  have hq : weight wt (R s \ G)/B ≤ weight wt (R t \ G)/B :=
    Nat.div_le_div_right (weight_mono wt (sdiff_subset_sdiff (hr hle) Subset.rfl))
  unfold lane Window.mask at he
  unfold Window.mask
  omega

omit [Fintype α] in
theorem lane_eq {R : ℕ → Finset α} (hr : Monotone R)
    (he : lane V wt R G B s = lane V wt R G B t) :
    V.mask G s = V.mask G t ∧ weight wt (R s \ G)/B = weight wt (R t \ G)/B := by
  rcases le_total s t with h | h
  · exact lane_ordered hr h he
  · have := lane_ordered hr h he.symm
    exact ⟨this.1.symm,this.2.symm⟩

noncomputable def route (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ) (T B v : ℕ) :=
  lane (clock α β) (combined wt cw) (trail J β) (coarse (combined wt cw) T B) B v

omit [DecidableEq α] [DecidableEq β] [Fintype β] [PartialOrder β] in
theorem trail_mono (J : Tree.Extension α) (β : Type*) : Monotone (trail J β) :=
  fun _ _ h => disjSum_mono (J.inc h) Subset.rfl

theorem route_lt (hB : 0 < B) (hn : weight wt univ ≤ N) (hq : Fintype.card β ≤ q) :
    route J wt cw T B v < size N q B := by
  let G := coarse (combined wt cw) T B
  have h₁ := ((clock α β).mask_le G v).trans
    (Nat.mul_le_mul_left _ (coarse_count hB hn hq))
  have h₂ : weight (combined wt cw) (trail J β v \ G) ≤ N := by
    refine (weight_mono _ sdiff_subset).trans ?_
    rw [trail,lift_weight]
    exact (weight_mono wt (subset_univ _)).trans hn
  exact Nat.lt_succ_of_le (Nat.add_le_add h₁ (Nat.div_le_div_right h₂))

end Erdos1183.Terminal.Giant
