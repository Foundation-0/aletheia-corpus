import Erdos1183.TerminalStructure

/-! Consequences of GRID for the number of summands and for
repeated maximal elements of the summands. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {A : α → Finset ℕ} {X U Y : Finset α} {wt : α → ℕ}
variable {a e N T M B L D i b C : ℕ} {S V : Finset ℕ}

theorem row_shift (hs : ∀ z ∈ V, b+z ∈ S) (hr : row a e N ⊆ V) :
    row (b+a) e N ⊆ S := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_row.mp hz
  rw [Nat.add_assoc]
  exact hs _ (hr (mem_row.mpr ⟨j,hj,rfl⟩))

theorem GridTests.shift (h : GridTests S M T L) (hs : ∀ z ∈ V, b+z ∈ S) :
    GridTests V M T L := by
  refine ⟨fun _ he _ _ hr => h.cap _ he (row_shift hs hr),?_⟩
  intro a e y he hy hr
  apply h.collide (b+a) _ _ he hy
  intro j hj
  rw [Nat.add_assoc]
  exact row_shift hs (hr _ hj)

def gridLoss (i D T : ℕ) := (2*i+1)*blockSize D T

theorem grid_width (h : Normalized A X) (hc : (sums A X).card ≤ 2^D)
    (htest : GridTests (sums A X) M T L)
    (ht : 0 < T) (hm : 4*M ≤ T) (hb : L ≤ T*B) (hb' : B ≤ T) (hi : L < 2^i)
    (hcard : ∀ x ∈ X, b+1 ≤ (A x).card) :
    (X.card-gridLoss i D T)*b ≤ L := by
  obtain ⟨Y,e,⟨hYX,_,hg,hl⟩,hle⟩ := grid_structure h hc htest ht hm hb hb' hi
  have hlb := hg.sum_lower (b := b) (fun x hx => hcard x (hYX hx))
  exact (Nat.mul_le_mul_right b (show X.card-gridLoss i D T ≤ Y.card by
    unfold gridLoss; omega)).trans (hlb.trans hl)

theorem grid_low (h : Normalized A X) (hc : (sums A X).card ≤ 2^D)
    (htest : GridTests (sums A X) M T L)
    (ht : 0 < T) (hm : 4*M ≤ T) (hb : L ≤ T*B) (hb' : B ≤ T) (hi : L < 2^i)
    (hcard : ∀ x ∈ X, b+1 ≤ (A x).card) (hx : 2*gridLoss i D T ≤ X.card) :
    X.card*b ≤ 2*L := by
  calc
    X.card*b ≤ (2*(X.card-gridLoss i D T))*b := Nat.mul_le_mul_right b (by omega)
    _ = 2*((X.card-gridLoss i D T)*b) := Nat.mul_assoc _ _ _
    _ ≤ 2*L := Nat.mul_le_mul_left _ (grid_width h hc htest ht hm hb hb' hi hcard)

theorem frequent_value (hw : ∀ x ∈ Y, 0 < wt x) (hc : 0 < C)
    (hy : 0 < Y.card) (hl : 2*weight wt Y ≤ Y.card*C) :
    ∃ j ≤ C, 0 < j ∧ ∃ Z ⊆ Y, (∀ x ∈ Z, wt x = j) ∧ Y.card ≤ 2*(C*Z.card) := by
  let U := Y.filter (fun x => wt x ≤ C)
  have hu : U ⊆ Y := filter_subset _ _
  have hsum : (Y \ U).card*C ≤ weight wt Y := by
    calc
      (Y \ U).card*C = ∑ _x ∈ Y \ U, C := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ x ∈ Y \ U, wt x := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hy,hn⟩ := mem_sdiff.mp hx
        exact le_of_not_ge fun h => hn (mem_filter.mpr ⟨hy,h⟩)
      _ ≤ weight wt Y := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.zero_le _
  have h2 : 2*(Y \ U).card ≤ Y.card := by
    apply Nat.le_of_mul_le_mul_right _ hc
    rw [Nat.mul_assoc]
    omega
  have hu' := card_sdiff_add_card_eq_card hu
  let F := fun j => Y.filter (fun x => wt x = j+1)
  have hcov : ∀ x ∈ U, ∃ j ∈ range C, x ∈ F j := by
    intro x hx
    obtain ⟨hy,hle⟩ := mem_filter.mp hx
    have hpos := hw x hy
    exact ⟨wt x - 1,mem_range.mpr (by omega),mem_filter.mpr ⟨hy,by omega⟩⟩
  obtain ⟨j,hj,_,hbound⟩ := large_branch U _ _ (card_pos.mp (by omega)) hcov
  rw [card_range] at hbound
  exact ⟨j+1,mem_range.mp hj,Nat.succ_pos _,F j,filter_subset _ _,
    fun _ hx => (mem_filter.mp hx).2,by omega⟩

theorem grid_frequency (h : Normalized A X) (hc : (sums A X).card ≤ 2^D)
    (htest : GridTests (sums A X) M T L)
    (ht : 0 < T) (hm : 4*M ≤ T) (hb : L ≤ T*B) (hb' : B ≤ T) (hi : L < 2^i)
    (hC : 0 < C) (hx : gridLoss i D T < X.card)
    (hL : 2*L ≤ (X.card-gridLoss i D T)*C) :
    ∃ d, 0 < d ∧ ∃ Z ⊆ X, (∀ x ∈ Z, maxVal A x = d) ∧
      X.card ≤ 2*(C*Z.card) + gridLoss i D T := by
  obtain ⟨Y,e,⟨hYX,he,hg,hl⟩,hle⟩ := grid_structure h hc htest ht hm hb hb' hi
  change X.card ≤ Y.card + gridLoss i D T at hle
  have hly := Nat.mul_le_mul_right C (show X.card-gridLoss i D T ≤ Y.card by omega)
  have htop := fun x hx => hg.top (h.sub hYX) he (x := x) hx
  obtain ⟨j,_,hj,Z,hz,hz',hsize⟩ := frequent_value (wt := units A e)
    (fun x hx => (htop x hx).2.1) hC (by omega) (by omega)
  refine ⟨j*e,Nat.mul_pos hj he,Z,hz.trans hYX,?_,by omega⟩
  exact fun x hx => by rw [(htop x (hz hx)).1,hz' x hx]

end Erdos1183.Terminal
