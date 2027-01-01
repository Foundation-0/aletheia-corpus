import Erdos1183.TerminalProduct

/-! GRID by successively selecting blocks with bad directions.
At every successful step the new axis has at least 3/2 as many gaps.
A uniform progression cap therefore bounds the number of discarded
blocks. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {A : α → Finset ℕ} {X U Y : Finset α}
variable {a e N N' T M B L D j : ℕ}

/-- Number of unused summands sufficient for a prescribed direction
in a T-gap row, for log support size at most D. -/
def blockSize (D T : ℕ) := (D+1)*T

def regularPart (A : α → Finset ℕ) (X Y : Finset α) (e B L : ℕ) : Prop :=
  Y ⊆ X ∧ 0 < e ∧ GoodPart A Y e B ∧ weight (units A e) Y ≤ L

theorem step_budget (h : 2^(j+1)*L < 3^(j+1)*N) (hg : 3*N ≤ 2*N') :
    2^j*L < 3^j*N' := by
  apply Nat.lt_of_mul_lt_mul_left (show 2*(2^j*L)<2*(3^j*N') from ?_)
  calc 2*(2^j*L)=2^(j+1)*L := by rw [Nat.pow_succ]; ac_rfl
    _ <3^(j+1)*N := h
    _ =3^j*(3*N) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤3^j*(2*N') := Nat.mul_le_mul_left _ hg
    _ =2*(3^j*N') := by ac_rfl

theorem grid_budget {i : ℕ} (h : L < 2^i) (ht : 0 < T) :
    2^(2*i)*L < 3^(2*i)*T := by
  calc
    2^(2*i)*L < 2^(2*i)*2^i := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
    _ = (2^2*2)^i := by rw [Nat.pow_mul,Nat.mul_pow]
    _ ≤ (3^2)^i := Nat.pow_le_pow_left (by decide) i
    _ = 3^(2*i) := (Nat.pow_mul _ _ _).symm
    _ ≤ 3^(2*i)*T := Nat.le_mul_of_pos_right _ ht

theorem grid_from_row (j : ℕ) (h : Normalized A X) (hc : (sums A X).card ≤ 2^D)
    (htest : GridTests (sums A X) M T L)
    (ht : 0 < T) (hm : 4*M ≤ T) (hb : L ≤ T*B) (hb' : B ≤ T)
    (hu : U ⊆ X) (he : 0 < e) (hn : T ≤ N) (hr : row a e N ⊆ sums A U)
    (hj : 2^j*L < 3^j*N) :
    ∃ Y e, regularPart A X Y e B L ∧ X.card ≤ Y.card + U.card + j*blockSize D T := by
  induction j generalizing U a e N with
  | zero =>
    have hsub := sums_mono (fun _ hx => (h _ hx).1) hu
    have hle := htest.cap e he (hr.trans hsub)
    simp at hj
    omega
  | succ j ih =>
    let bad := (X \ U).filter fun i => ∃ w ∈ A i, ¬GoodDirection e B w
    have hbad : bad ⊆ X \ U := filter_subset _ _
    have hbx : bad ⊆ X := hbad.trans sdiff_subset
    by_cases hmany : blockSize D T ≤ bad.card
    · let P := fun (_ : α) (w : ℕ) => ¬GoodDirection e B w
      obtain ⟨Z,hz,hsize,i,_,y,_,hy,b,hrow⟩ := block_row P ht h hc hbx hmany
        (fun _ hi => (mem_filter.mp hi).2)
      have hy' : 0 < y := by
        by_contra! h0
        exact hy ⟨by rw [Nat.eq_zero_of_le_zero h0]; exact dvd_zero _,by omega⟩
      have hd : Disjoint U Z := disjoint_sdiff.mono_right (hz.trans hbad)
      have hs := union_subset hu (hz.trans hbx)
      have hu' := sums_mono (fun _ hx => (h _ hx).1) hs
      have hgrid := independent_rectangle hd hr hrow
      obtain ⟨a',e',N',he',-,hg,hr'⟩ :=
        (htest.sub hu').refine he hy' ht hm hn hb hy hgrid
      obtain ⟨Y,d,hY,hbound⟩ := ih hs he' (by omega : T ≤ N') hr' (step_budget hj hg)
      rw [card_union_of_disjoint hd,hsize] at hbound
      refine ⟨Y,d,hY,?_⟩
      rw [Nat.succ_mul]
      unfold blockSize at *
      omega
    · let Y := (X \ U) \ bad
      have hy : Y ⊆ X \ U := sdiff_subset
      have hy' := hy.trans sdiff_subset
      have hd : Disjoint U Y := disjoint_sdiff.mono_right hy
      have hs := union_subset hu hy'
      have hsum := sums_mono (fun _ hx => (h _ hx).1) hs
      have hgood : GoodPart A Y e B := by
        intro i hi w hw
        by_contra hn
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hy hi,w,hw,hn⟩)
      have hl := hgood.capped (h.sub hy') he (hb'.trans hn) hd hr (htest.sub hsum)
      refine ⟨Y,e,⟨hy',he,hgood,by omega⟩,?_⟩
      have h1 := card_sdiff_add_card_eq_card hu
      have h2 := card_sdiff_add_card_eq_card hbad
      rw [Nat.succ_mul]
      dsimp [Y]
      omega

/-- The deterministic product theorem of GRID with a concrete loss.
All entries of every retained factor are multiples of e at most B*e,
and the normalized maxima sum to at most L. -/
theorem grid_structure {i : ℕ} (h : Normalized A X) (hc : (sums A X).card ≤ 2^D)
    (htest : GridTests (sums A X) M T L)
    (ht : 0 < T) (hm : 4*M ≤ T) (hb : L ≤ T*B) (hb' : B ≤ T) (hi : L < 2^i) :
    ∃ Y e, regularPart A X Y e B L ∧
      X.card ≤ Y.card + (2*i+1)*blockSize D T := by
  by_cases hx : blockSize D T ≤ X.card
  · obtain ⟨U,hu,hsize,_,_,e,_,he,a,hr⟩ := block_row (fun _ w => 0 < w)
      ht h hc (Subset.refl X) hx (fun _ hx => (h _ hx).2)
    obtain ⟨Y,d,hY,hh⟩ := grid_from_row (2*i) h hc htest ht hm hb hb'
      hu he (le_refl T) hr (grid_budget hi ht)
    change U.card = blockSize D T at hsize
    rw [hsize] at hh
    refine ⟨Y,d,hY,?_⟩
    rw [Nat.succ_mul]
    omega
  · refine ⟨∅,1,⟨empty_subset _,by decide,?_,?_⟩,?_⟩
    · intro x hy
      exact (notMem_empty _ hy).elim
    · simp [weight]
    · rw [Nat.succ_mul]
      omega

end Erdos1183.Terminal
