import Erdos1183.CleanTinyPack
import Erdos1183.CleanTinyPolicy

/-!
A physical word satisfying the accelerated cap on the undamaged
sites inherits the disjoint row bound for every interval length
past one fixed threshold.
-/
namespace Erdos1183.World.Lid.Tiny
open Finset Growth Growth.Time Terminal Law Tree.Dyadic Filter
open scoped Classical
noncomputable section

variable {P : World} {n g k x A D U V N L B : ℕ} {S : Finset ℕ}
    {Ω : Type} [Fintype Ω] {R : Ω → Record} {μ : Law Ω} {c : ℝ}

theorem windows {a d : ℕ} (hr : row a d g ⊆ interval x n) (hg : 1 ≤ g) : d ≤ n := by
  have hd := diameter x n (a+1*d) (hr (mem_row.mpr ⟨1,hg,rfl⟩)) a (hr row_first)
  rw [one_mul] at hd
  omega

theorem physical (m : P.Model S A (P.B+1) D U V R μ c) (hc : c ≤ 3)
    (ha : 0 < B) (hl : ∀ n ≥ L, Room B P.B n) (hs : range (N+1) ⊆ S)
    (w : Ω → ℕ → Bool)
    (hp : ∀ z, 0 < μ.mass z → ∀ j, P.B < j → j ≤ lg (lg (N+1)) →
      ∀ e : ℕ, P.book.Band j e → ∀ v, row v e (2*pad j) ⊆ S →
      ∀ b, (∀ x ∈ row v e (2*pad j), w z x = b) →
      ∃ x ∈ row v e (2*pad j), struck P V j (R z) x) :
    DisjointTail μ w B N L := by
  intro n hn x hx b k _ g hg a d hw hd
  have hS : interval x n ⊆ S := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hi
    exact hs (mem_range.mpr (by omega))
  have hv (i) := plan (hl n hn) ha hg (hw i).1
    (windows (hw i).2.2 (by have := (hw i).2.1; omega)) (hw i).2.1
  choose s j hj using hv
  refine pack m hc hj (fun i => (hw i).1) (fun i => (hw i).2.2.trans hS) ?_ hd ?_
  · intro i y hy l t ht
    have h₁ := diameter x n y ((hw i).2.2 hy) t ((hw l).2.2 ht)
    have h₂ := diameter x n t ((hw l).2.2 ht) y ((hw i).2.2 hy)
    have h₃ := enough P n
    rw [abs_lt]
    constructor <;> omega
  intro z hz he i v hrow
  have hu := (hj i).upper.trans (lg_mono (lg_mono (show n ≤ N+1 by omega)))
  refine hp z hz _ (hj i).active hu _ (hj i).step _ (hrow.trans ((hw i).2.2.trans hS))
    b (fun y hy => (mem_filter.mp (he i (hrow hy))).2)

end
end Erdos1183.World.Lid.Tiny
