import Erdos1183.TreeRectangle

/-! A support estimate only on predetermined sets of exactly b²
physical sites suffices to exclude all sum rectangles in a patch. -/

namespace Erdos1183.Tree.Rect
open Finset Word Terminal Growth Growth.Design
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω}
  {W : Finset ℕ} {S : Ω → Finset ℕ} {b K d i x n D H m : ℕ} {v : Kit H}

theorem risk (hb : 0 < b) (hk : b^3 ≤ K+1) (hs : ∀ ω, S ω ⊆ W)
    (hW : W.card ≤ 2^i)
    (hμ : ∀ Y ⊆ W, Y.card = b*b →
      μ.P {ω | Y ⊆ S ω} * 2^(d+i*(1+(b+b))) ≤ 1) :
    μ.P {ω | ¬RectangleFree (S ω) K} * 2^d ≤ 1 := by
  let T := (names W b).filter fun q => (sites q).card = b*b ∧ sites q ⊆ W
  have hh : (T.card:ℝ) ≤ 2^(i*(1+(b+b))) := by
    exact_mod_cast ((card_filter_le _ _).trans (names_size hW b) :
      T.card ≤ 2^(i*(1+(b+b))))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(i*(1+(b+b))))
  rw [mul_assoc,← pow_add,one_mul]
  refine (Many.union_bits T (fun q => {ω | sites q ⊆ S ω}) (q:=1)
    ?_ ?_).trans (by rw [mul_one];exact hh)
  · intro ω h
    obtain ⟨q,hq,hc,hy⟩ := named hb hk (hs ω) h
    exact ⟨q,mem_filter.mpr ⟨hq,hc,hy.trans (hs ω)⟩,hy⟩
  intro q hq
  obtain ⟨_,hc,hy⟩ := mem_filter.mp hq
  exact hμ _ hy hc

def patch (N x n D : ℕ) :=
  (range (N+1)).filter fun y : ℕ => |(y:ℤ)-x| ≤ (D:ℤ)+n

theorem patch_card (N x n D : ℕ) : (patch N x n D).card ≤ 2*(D+n)+1 := by
  rw [← card_range (2*(D+n)+1)]
  apply card_le_card_of_injOn (fun y => y+D+n-x)
  · intro y hy
    have := abs_le.mp (mem_filter.mp hy).2
    exact mem_range.mpr (by dsimp;omega)
  intro y hy z hz he
  dsimp at he
  have := abs_le.mp (mem_filter.mp hy).2
  have := abs_le.mp (mem_filter.mp hz).2
  omega

theorem patch_bound (N x : ℕ) (hd : 0 < d) (hn : n ≤ v.book.D d) :
    (patch N x n (v.book.D d)).card ≤ 2^(2^d+4) := by
  apply (patch_card ..).trans
  have hh := (v.place hd).2
  rw [pow_add] at hh ⊢
  omega

end
end Erdos1183.Tree.Rect


