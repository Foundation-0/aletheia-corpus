import Erdos1183.TreePieceRows

/-! For the square cost only a fixed set of k b² distinct physical
sites is ever tested. The larger padded test is a separate event. -/

namespace Erdos1183.Tree.Pieces
open Finset Growth Terminal Erdos1183.Tree.Dyadic Compare.Clock
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {w : Ω → ℕ → Bool}
    {x a B g d n m i k N L : ℕ} {S : Finset ℕ}

def LocalSets (μ : Law Ω) (w : Ω → ℕ → Bool) (N L : ℕ) :=
  ∀ n ≥ L, ∀ x, x+n ≤ N+1 → ∀ b : Bool, ∀ k : ℕ, 0 < k → k ≤ n →
    ∀ Y ⊆ interval x n, Y.card = k*(Rect.side (idx n+1)*Rect.side (idx n+1)) →
      μ.P {ω | Y ⊆ colour (w ω) b x n} * 2^(Rect.cost (idx n+1)*k) ≤ 1

theorem Room.square_price (hr : Room a B n) (hp : LocalSets μ w N L)
    (hL : L ≤ n) (hx : x+n ≤ N+1) (b : Bool) (hk : 0 < k) (hk' : k ≤ n) :
    μ.P {ω | Packed (fun Y => ¬RectangleFree Y (square (idx n+1)))
      (colour (w ω) b x n) k} * n^(quota B n*k) ≤ 1 := by
  let W := interval x n
  let t := idx n+1
  let u := Rect.side t
  let V := (Rect.names W u).filter fun q =>
    (Rect.sites q).card = u*u ∧ Rect.sites q ⊆ W
  have hw : W.card ≤ 2^(lg n+1) := by rw [interval_card];exact (lg_hi _).le
  have hv : V.card ≤ 2^((lg n+1)*(1+(u+u))) :=
    (card_filter_le _ _).trans (Rect.names_size hw _)
  apply using_names (W := W) (fun _ => colour_sub _ _ _ _) V Rect.sites hv
  · intro S hs h
    obtain ⟨q,hq,he,hy⟩ := Rect.named (show 0 < u from Nat.pow_pos (by decide))
      (Rect.side_fit t) hs h
    exact ⟨q,mem_filter.mpr ⟨hq,he,hy.trans hs⟩,hy⟩
  intro f hf hsep
  let Y := fun i => Rect.sites (f i)
  have hs : univ.biUnion Y ⊆ W :=
    biUnion_subset_iff_forall_subset.mpr fun i _ => (mem_filter.mp (hf i)).2.2
  have hc : (univ.biUnion Y).card = k*(u*u) := by
    rw [card_biUnion (fun i _ j _ hij => hsep i j hij)]
    simp only [fun i => (mem_filter.mp (hf i)).2.1,sum_const,card_univ,
      Fintype.card_fin,Nat.nsmul_eq_mul]
  refine le_trans ?_ (hp n hL x hx b k hk hk' _ hs hc)
  refine mul_le_mul (μ.P_mono ?_) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_right k hr.squares)) (by positivity) (μ.P_nn _)
  exact fun ω hw => biUnion_subset_iff_forall_subset.mpr fun i _ => hw i

end
end Erdos1183.Tree.Pieces


