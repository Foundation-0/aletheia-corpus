import Erdos1183.TerminalBinary

/-! Independent AP batching for SMALL-STEPS. A single designated
direction per factor supplies as many binary choices as it has gaps. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {wt : α → ℕ} {X : Finset α}
variable {A : α → Finset ℕ} {S : Finset ℕ} {N L D z b : ℕ}

def blockWt (wt : α → ℕ) (u : α × ℕ) := wt u.1

omit [DecidableEq α] in
theorem constant_binary {w : ℕ} (h : z ∈ sums (binary (fun _ => w)) (range N)) :
    z ∈ row 0 w N := by
  obtain ⟨Y,hy,rfl⟩ := binary_sums.mp h
  exact mem_row.mpr ⟨Y.card,by simpa using card_le_card hy,by
    rw [weight,sum_const,Nat.nsmul_eq_mul,Nat.zero_add]⟩

omit [DecidableEq α] in
theorem batch_inclusion (hr : ∀ x ∈ X, row 0 (wt x) N ⊆ A x) :
    sums (binary (blockWt wt)) (X ×ˢ range N) ⊆ sums A X := by
  intro z hz
  obtain ⟨f,hf,rfl⟩ := mem_sums.mp hz
  let g := fun x => weight (fun j => f (x,j)) (range N)
  refine mem_sums.mpr ⟨g,?_,?_⟩
  · intro x hx
    exact hr x hx (constant_binary (mem_sums.mpr
      ⟨fun j => f (x,j),fun j hj => hf _ (mem_product.mpr ⟨hx,hj⟩),rfl⟩))
  · rw [weight,weight,sum_product]
    rfl

/-- A product bounded in log cardinality and capped only at its
declared directions cannot consist of many independent APs. -/
theorem batch_bound (hr : ∀ x ∈ X, row 0 (wt x) N ⊆ A x)
    (hc : (sums A X).card ≤ 2^D) (hs : ∀ z ∈ sums A X, b+z ∈ S)
    (ha : ∀ x ∈ X, RowBound S (wt x) L) :
    X.card*N < (D+1)*(L+1) := by
  by_contra! hmany
  have hu := batch_inclusion hr
  have hsize : (D+1)*(L+1) ≤ (X ×ˢ range N).card := by
    rwa [card_product,card_range]
  obtain ⟨x,hx,_,hrow⟩ := (binary_shifts (blockWt wt) _).ap (Nat.succ_pos _) hsize
    ((card_le_card hu).trans hc)
  have hlim := ha x.1 (mem_product.mp hx).1 (row_shift hs (hrow.trans hu))
  omega

end Erdos1183.Terminal
