import Erdos1183.TreePieceRate

/-! Disjoint AP tails for fixed progressions give uniform packing
rates without any independence between different steps. -/

namespace Erdos1183.Tree.Pieces
open Finset Growth Terminal Erdos1183.Tree.Dyadic Compare.Clock
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {w : Ω → ℕ → Bool}
    {x a B g d n m i k N L : ℕ} {S : Finset ℕ}

def flagged (g : ℕ) (S : Finset ℕ) :=
  ∃ y d, 0 < d ∧ 32*(lg d+1) ≤ g ∧ row y d g ⊆ S

theorem Room.brief (hr : Room a B n) (hc : 64*a ≤ m)
    (hs : ¬ flagged (lg n/a) S) :
    Many.SmallFree S (lg n/a) (2^(lg n/m)) := by
  intro d hd y hy
  by_contra! he
  exact hs ⟨y,d,hd,hr.small hc hd he,hy⟩

theorem Room.ceiling (hr : Room a B n) (hh : S ⊆ interval x n)
    (hs : ¬ flagged (B*lg n) S) :
    ∀ d, 0 < d → RowBound S d (B*lg n) := by
  intro d hd y t hrow
  by_contra! he
  have hl := Profile.fits_step (hrow.trans hh) (lt_of_le_of_lt (Nat.zero_le _) he)
  exact hs ⟨y,d,hd,hr.long hl,(row_sub he.le).trans hrow⟩

theorem Room.row_price (hr : Room a B n) (hp : DisjointTail μ w a N L)
    (hL : L ≤ n) (hx : x+n ≤ N+1) (b : Bool) (hk : 0 < k) (hg : lg n/a ≤ g) :
    μ.P {ω | Packed (flagged g) (colour (w ω) b x n) k} * n^(quota B n*k) ≤ 1 := by
  let W := interval x n
  let V := (W ×ˢ range n).filter fun p =>
    0 < p.2 ∧ 32*(lg p.2+1) ≤ g ∧ row p.1 p.2 g ⊆ W
  have hv : V.card ≤ 2^((lg n+1)+(lg n+1)) := by
    apply (card_filter_le _ _).trans
    rw [card_product,card_range,interval_card]
    exact ((show Bits n (lg n+1) from (lg_hi _).le).mul (lg_hi _).le).le
  apply using_names (W := W) (fun _ => colour_sub _ _ _ _) V
    (fun p => row p.1 p.2 g) hv
  · rintro S hs ⟨y,d,hd,hy,he⟩
    have ht := he.trans hs
    have hv := Profile.fits_step ht (by omega)
    exact ⟨(y,d),mem_filter.mpr ⟨mem_product.mpr ⟨ht row_first,mem_range.mpr hv⟩,hd,hy,ht⟩,he⟩
  intro f hf hsep
  refine le_trans ?_ (hp n hL x hx b k hk g hg (fun i => (f i).1) (fun i => (f i).2)
    (fun i => (mem_filter.mp (hf i)).2) hsep)
  apply mul_le_mul_of_nonneg_left _ (μ.P_nn _)
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  exact (Nat.mul_le_mul_right k (hr.rows hg)).trans (le_of_eq (by rw [Nat.mul_comm _ k,← Nat.mul_assoc];rfl))

end
end Erdos1183.Tree.Pieces



