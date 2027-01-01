import Erdos1183.TerminalBatch
import Erdos1183.TerminalSupport

/-! GRID in terms of the forbidden configurations on physical sites.
No cardinality assumption on the actual support is needed. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {A : α → Finset ℕ} {X Y : Finset α} {wt : α → ℕ} {S : Finset ℕ}
variable {a b T M B L D i C p K r N : ℕ}

structure ProductTests (S : Finset ℕ) (p M T L : ℕ) : Prop where
  cube : CubeFree S p
  grid : GridTests S M T L

structure GridScale (M T L B i : ℕ) : Prop where
  pos : 0 < T
  small : 4*M ≤ T
  cover : L ≤ T*B
  unit : B ≤ T
  budget : L < 2^i

def ProductBound (K r p D : ℕ) : Prop := K^p*(2*r+1)^p ≤ 2^D

theorem ProductBound.lower (h : ProductBound K r p D) {u : ℕ} (hu : u ≤ r) :
    ProductBound K u p D :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2*u+1 ≤ 2*r+1) _)).trans h

theorem ProductBound.of_bits {k j : ℕ} (hk : K ≤ 2^k) (hj : 2*r+1 ≤ 2^j)
    (hd : (k+j)*p ≤ D) : ProductBound K r p D := by
  unfold ProductBound
  calc
    _ ≤ (2^k)^p*(2^j)^p := Nat.mul_le_mul (Nat.pow_le_pow_left hk _) (Nat.pow_le_pow_left hj _)
    _ = 2^((k+j)*p) := by rw [Nat.pow_mul,Nat.pow_add,Nat.mul_pow]
    _ ≤ 2^D := Nat.pow_le_pow_right (by decide) hd

theorem ProductTests.structure (h : ProductTests S p M T L) (hsc : GridScale M T L B i)
    (hbound : ProductBound K X.card p D) (hK : 0 < K) (hA : Normalized A X)
    (hk : ∀ x ∈ X, (A x).card ≤ K) (hs : ∀ z ∈ sums A X, a+z ∈ S) :
    ∃ Y e, regularPart A X Y e B L ∧ X.card ≤ Y.card + gridLoss i D T :=
  grid_structure hA ((cube_support hA hK hk h.cube hs).trans hbound) (h.grid.shift hs)
    hsc.pos hsc.small hsc.cover hsc.unit hsc.budget

theorem ProductTests.low (h : ProductTests S p M T L) (hsc : GridScale M T L B i)
    (hbound : ProductBound K X.card p D) (hK : 0 < K) (hA : Normalized A X)
    (hk : ∀ x ∈ X, (A x).card ≤ K) (hs : ∀ z ∈ sums A X, a+z ∈ S)
    (hb : ∀ x ∈ X, b+1 ≤ (A x).card) (hx : 2*gridLoss i D T ≤ X.card) :
    X.card*b ≤ 2*L :=
  grid_low hA ((cube_support hA hK hk h.cube hs).trans hbound) (h.grid.shift hs)
    hsc.pos hsc.small hsc.cover hsc.unit hsc.budget hb hx

omit [DecidableEq α] in
theorem binary_card (wt : α → ℕ) (x : α) : (binary wt x).card ≤ 2 := by
  exact (card_insert_le 0 {wt x}).trans (by simp)

/-- Capping only the chosen steps suffices to force an edit or a cube
in a large batch. Neither collisions nor other AP caps are assumed. -/
theorem clean_batch (hc : CubeFree S p)
    (hbound : ProductBound 2 (X.card*N) p D) (hw : ∀ x ∈ X, 0 < wt x)
    (hr : ∀ x ∈ X, row 0 (wt x) N ⊆ A x) (hs : ∀ z ∈ sums A X, a+z ∈ S)
    (ha : ∀ x ∈ X, RowBound S (wt x) L) :
    X.card*N < (D+1)*(L+1) := by
  let Z := X ×ˢ range N
  have hu := batch_inclusion hr
  have hcard : Z.card = X.card*N := by rw [card_product,card_range]
  have hnorm : Normalized (binary (blockWt wt)) Z :=
    binary_norm fun _ hx => hw _ (mem_product.mp hx).1
  have hb : (sums (binary (blockWt wt)) Z).card ≤ 2^D := by
    rw [← hcard] at hbound
    exact (cube_support hnorm (by decide : 0 < 2) (fun _ _ => binary_card _ _) hc
      (fun _ hz => hs _ (hu hz))).trans hbound
  by_contra! hbig
  obtain ⟨x,hx,_,hrow⟩ := (binary_shifts (blockWt wt) Z).ap (Nat.succ_pos _)
    (show (D+1)*(L+1) ≤ Z.card by omega) hb
  have := ha x.1 (mem_product.mp hx).1 (row_shift hs (hrow.trans hu))
  omega

variable [PartialOrder α] [Fintype α]

/-- The entropy bound is only checked at the proposed extremal width.
There is no hidden dependence on the unknown width of the poset. -/
theorem ProductTests.width (h : ProductTests S p M T L) (hsc : GridScale M T L B i)
    (hbound : ProductBound 2 (L+gridLoss i D T+1) p D)
    (hs : ∀ I, IsIdeal I → a + weight wt I ∈ S)
    (ha : Anti X) (hw : ∀ x ∈ X, 0 < wt x) :
    X.card ≤ L+gridLoss i D T := by
  by_contra! hn
  obtain ⟨Y,hy,hsize⟩ := exists_subset_card_eq hn
  have hyw : ∀ x ∈ Y, 0 < wt x := fun _ hx => hw _ (hy hx)
  have hu : (sums (binary wt) Y).card ≤ 2^D := by
    exact (cube_support (binary_norm hyw) (by decide : 0 < 2)
      (fun _ _ => binary_card _ _) h.cube ((ha.sub hy).expose hs)).trans (hbound.lower (by omega))
  have := (ha.sub hy).grid_width hyw hs hu h.grid hsc.pos hsc.small hsc.cover
    hsc.unit hsc.budget
  omega

theorem ProductTests.frequency (h : ProductTests S p M T L) (hsc : GridScale M T L B i)
    (hbound : ProductBound 2 (L+gridLoss i D T+1) p D)
    (hs : ∀ I, IsIdeal I → a + weight wt I ∈ S)
    (ha : Anti X) (hw : ∀ x ∈ X, 0 < wt x)
    (hC : 0 < C) (hx : gridLoss i D T < X.card)
    (hL : 2*L ≤ (X.card-gridLoss i D T)*C) :
    ∃ d, 0 < d ∧ ∃ Z ⊆ X, Flat wt d Z ∧ X.card ≤ 2*(C*Z.card)+gridLoss i D T := by
  have hle := h.width hsc hbound hs ha hw
  have hu : (sums (binary wt) X).card ≤ 2^D :=
    (cube_support (binary_norm hw) (by decide : 0 < 2)
      (fun _ _ => binary_card _ _) h.cube (ha.expose hs)).trans (hbound.lower (by omega))
  exact ha.grid_frequency hw hs hu h.grid hsc.pos hsc.small hsc.cover hsc.unit hsc.budget
    hC hx hL

end Erdos1183.Terminal
