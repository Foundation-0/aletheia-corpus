/- Reading edition
Bounds heights of signed coordinate selections and flattened matrices, then combines these
estimates with polynomial hypotheses to establish the quartic duplication result.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.H.HomogeneousFunctionsAndQuarticDuplication
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace CanonicalHeights2.P.QuarticDuplication
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sub2 (hk : ProjectiveHeightLaws) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem matrix_height_le_card_mul_row_bound2 (hk : ProjectiveHeightLaws) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (one2 (G i)) ≤ B) : ht (one2 fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (one2 fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (sub2 hk (x := tensorPower 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [one2, tensorPower])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (sub2 hk (x := one2 (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [one2, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [one2, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

end CanonicalHeights2.P.QuarticDuplication

theorem CanonicalHeights2.P.pairedWordEquiv (hTower9 : CanonicalHeights2.TowerGrowthBounds) (hk : CanonicalHeights2.ProjectiveHeightLaws) (lin : CanonicalHeights2.GaloisAnnihilatorHeightBound) (finite_span_of_slot_degree_bounds : CanonicalHeights2.EffectiveHomogeneousNullstellensatz) : CanonicalHeights2.QuarticDoublingAndModelBound :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ m => CanonicalHeights2.P.QuarticDuplication.exists_bounded_quartic_duplication_model hTower9 hk lin finite_span_of_slot_degree_bounds (fun _ _ _ _ G _ => CanonicalHeights2.P.QuarticDuplication.matrix_height_le_card_mul_row_bound2 hk G) m
