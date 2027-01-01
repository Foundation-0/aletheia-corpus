import Erdos1183.TerminalConsequences

/-! Subset sums as a normalized binary system and exposed antichains. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {A : α → Finset ℕ} {X Y : Finset α} {wt : α → ℕ}
variable {z a T M B L D i C : ℕ} {S : Finset ℕ}

def binary (wt : α → ℕ) (x : α) : Finset ℕ := {0,wt x}

omit [DecidableEq α] in
@[simp] theorem mem_binary {x : α} : z ∈ binary wt x ↔ z = 0 ∨ z = wt x := by
  simp [binary]

omit [DecidableEq α] in
theorem binary_norm (hw : ∀ x ∈ X, 0 < wt x) : Normalized (binary wt) X :=
  fun x hx => ⟨by simp,wt x,by simp,hw x hx⟩

omit [DecidableEq α] in
@[simp] theorem max_binary (wt : α → ℕ) (x : α) : maxVal (binary wt) x = wt x := by
  have h := maxVal_mem (A := binary wt) (x := x) ⟨0,by simp⟩
  have hu := le_maxVal (A := binary wt) (x := x) (u := wt x) (by simp)
  rcases mem_binary.mp h with h | h <;> omega

theorem binary_to_sums (hx : X ⊆ Y) (hz : ∀ x ∈ Y, 0 ∈ A x)
    (hw : ∀ x ∈ X, wt x ∈ A x) : weight wt X ∈ sums A Y := by
  exact sums_mono hz hx (mem_sums.mpr ⟨wt,hw,rfl⟩)

theorem binary_sums : z ∈ sums (binary wt) X ↔ ∃ Y ⊆ X, weight wt Y = z := by
  constructor
  · intro hz
    obtain ⟨f,hf,rfl⟩ := mem_sums.mp hz
    refine ⟨X.filter (fun x => f x ≠ 0),filter_subset _ _,?_⟩
    rw [weight,sum_filter,weight]
    apply sum_congr rfl
    intro x hx
    rcases mem_binary.mp (hf x hx) with h | h
    · simp [h]
    · by_cases h0 : f x = 0
      · simp [h0]
      · rw [ite_eq_left h0,h]
  · rintro ⟨Y,hy,rfl⟩
    exact binary_to_sums hy (by simp) (by simp)

theorem binary_shifts (wt : α → ℕ) (X : Finset α) :
    Shifts (sums (binary wt)) X wt := sum_shifts (by simp) (by simp)

variable [PartialOrder α] [Fintype α]

theorem Anti.expose (ha : Anti X) (h : ∀ I, IsIdeal I → a+weight wt I ∈ S) :
    ∀ z ∈ sums (binary wt) X, (a+weight wt (predSet X))+z ∈ S := by
  have hf : Flat (fun _ => 0) 0 X := ⟨fun _ _ => rfl,ha⟩
  have hc := hf.pred_cube
  intro z hz
  obtain ⟨Y,hy,rfl⟩ := binary_sums.mp hz
  have hi := hc.ideal (J := predSet X ∪ Y) subset_union_left (union_subset_union_right hy)
  have hs := h _ hi
  rw [weight,sum_union (hc.disj.mono_right hy),← Nat.add_assoc] at hs
  exact hs

theorem Anti.grid_width (ha : Anti X) (hw : ∀ x ∈ X, 0 < wt x)
    (h : ∀ I, IsIdeal I → a+weight wt I ∈ S) (hc : (sums (binary wt) X).card ≤ 2^D)
    (htest : GridTests S M T L)
    (ht : 0 < T) (hm : 4*M ≤ T) (hb : L ≤ T*B) (hb' : B ≤ T) (hi : L < 2^i) :
    X.card ≤ L + gridLoss i D T := by
  have hh := Terminal.grid_width (b := 1) (binary_norm hw) hc
    (htest.shift (ha.expose h)) ht hm hb hb' hi (fun x hx => by
      rw [binary,card_insert_of_notMem,card_singleton]
      simp [ne_of_lt (hw x hx)])
  omega

theorem Anti.grid_frequency (ha : Anti X) (hw : ∀ x ∈ X, 0 < wt x)
    (h : ∀ I, IsIdeal I → a+weight wt I ∈ S) (hc : (sums (binary wt) X).card ≤ 2^D)
    (htest : GridTests S M T L)
    (ht : 0 < T) (hm : 4*M ≤ T) (hb : L ≤ T*B) (hb' : B ≤ T) (hi : L < 2^i)
    (hC : 0 < C) (hx : gridLoss i D T < X.card)
    (hL : 2*L ≤ (X.card-gridLoss i D T)*C) :
    ∃ d, 0 < d ∧ ∃ Z ⊆ X, Flat wt d Z ∧ X.card ≤ 2*(C*Z.card)+gridLoss i D T := by
  obtain ⟨d,hd,Z,hz,he,hsize⟩ := Terminal.grid_frequency (binary_norm hw) hc
    (htest.shift (ha.expose h)) ht hm hb hb' hi hC hx hL
  exact ⟨d,hd,Z,hz,⟨fun x hx => by simpa using he x hx,ha.sub hz⟩,hsize⟩

end Erdos1183.Terminal
