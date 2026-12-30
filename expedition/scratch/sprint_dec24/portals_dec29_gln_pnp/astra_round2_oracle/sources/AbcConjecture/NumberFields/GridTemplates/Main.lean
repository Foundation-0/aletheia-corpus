import AbcConjecture.NumberFields.GridTemplates.CalculusOfTemplates
import AbcConjecture.NumberFields.GridTemplates.SizeBounds
import AbcConjecture.NumberFields.Calculus.GridVanishing

namespace AbcNumberFields.BlockC.Gridded

theorem span_min (a : ℕ) (h : Elimination.SpanWith Elimination.gridBound) : @C2 (smallSize a) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (Elimination.gridBound d n M) (gridSizeBound d n M) with hle | hle
  · simpa only [Size.grid, min_eq_left hle] using h d n M
  · simpa only [Size.grid, min_eq_right hle] using c2 d n M

theorem localOf_of (h : LargeOf) : Three.LocalOf := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := smallSize a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine calcQ_of_large (span_min a hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (TemplateTower ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end AbcNumberFields.BlockC.Gridded
