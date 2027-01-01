import Erdos1183.CleanTinyDamage
import Erdos1183.CleanTinyPrice
import Erdos1183.TreeTiny

/-!
The forced changes on one physical progression suffice to pay the
full exponential cost of that row, with the same per-site price on
its matched physical sites.
-/
namespace Erdos1183.World.Lid.Tiny
open Finset Growth Growth.Time Terminal Tree.Many
open scoped Classical
noncomputable section

variable {P : World} {n g d s j V a : ℕ} {r : Record} {level : ℕ → ℕ}

def struck (P : World) (V j : ℕ) (r : Record) (x : ℕ) : Prop :=
  ∃ u ∈ times P V (start j), r.super u x = true

theorem Plan.credit (h : Plan P n g d s j) (hd : 0 < d)
    (hl : ∀ x ∈ row a d g, level x = j)
    (hf : ∀ v, row v (s*d) (2*pad j) ⊆ row a d g →
      ∃ x ∈ row v (s*d) (2*pad j), struck P V j r x) :
    g+1 + g*target n ≤ ∑ x ∈ row a d g, earned P V (start ∘ level) (fee ∘ level) r x := by
  let Y := (row a d g).filter fun x => ¬struck P V j r x
  have hm : g+1 ≤ 2*(2*pad j+1)*(row a d g \ Y).card := by
    apply edits_half hd h.positive h.fits
    intro v hv he
    obtain ⟨x,hx,hh⟩ := hf v hv
    exact (mem_filter.mp (he hx)).2 hh
  let Z := row a d g \ Y
  have hs : Z ⊆ row a d g := sdiff_subset
  calc
    _ ≤ (g+1)*(target n+1) := by nlinarith
    _ ≤ 2*(2*pad j+1)*Z.card*(target n+1) := Nat.mul_le_mul_right _ hm
    _ = Z.card*(2*(2*pad j+1)*(target n+1)) := by ring
    _ ≤ Z.card*fee j := Nat.mul_le_mul_left _ h.pay
    _ = ∑ _ ∈ Z, fee j := by rw [sum_const,smul_eq_mul]
    _ = ∑ x ∈ Z, earned P V (start ∘ level) (fee ∘ level) r x := by
      apply sum_congr rfl
      intro x hx
      have hh : struck P V j r x := by
        by_contra hu
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hs hx,hu⟩)
      simp only [earned,Function.comp_apply,hl x (hs hx)]
      exact (ite_eq_left hh).symm
    _ ≤ _ := sum_le_sum_of_subset hs

end
end Erdos1183.World.Lid.Tiny
