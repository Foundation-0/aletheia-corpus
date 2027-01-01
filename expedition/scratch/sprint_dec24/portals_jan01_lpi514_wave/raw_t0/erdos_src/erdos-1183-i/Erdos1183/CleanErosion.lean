import Erdos1183.CleanProxy
import Erdos1183.CleanWindow

/-!
Each protected side spends a telescoping share of the row's budget.
The finite sequence may contain arbitrary gaps and end at any epoch.
This argument applies both to cap rows and to auxiliary witness sets.
-/
namespace Erdos1183.Near.Remote
open Finset
open scoped Classical
noncomputable section

variable {s : ℕ} {b : ℝ} {E : Finset ℕ} {Y : ℕ → Sites s}

def quota (b : ℝ) (n : ℕ) := b/(64*((n:ℝ)+1)*((n:ℝ)+2))

theorem quota_nn (hb : 0 ≤ b) (n : ℕ) : 0 ≤ quota b n := by unfold quota; positivity

theorem quota_sum (hb : 0 ≤ b) (E : Finset ℕ) :
    ∑ n ∈ E, quota b n ≤ b/64 := by
  let f := fun n : ℕ => -b/(64*((n:ℝ)+1))
  have hs (n : ℕ) : quota b n = f (n+1) - f n := by
    unfold f quota
    push_cast
    field_simp
    ring
  let N := E.sup id + 1
  have hu : E ⊆ range N := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
  refine (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => quota_nn hb _)).trans ?_
  simp only [hs,sum_range_sub]
  have hn : f N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hb]) (by positivity)
  have he : f 0 = -b/64 := by simp [f]
  linarith only [hn,he]

theorem spent (hb : 0 ≤ b) (h : ∀ n ∈ E, ((Y n).card:ℝ) ≤ quota b n) :
    ((E.biUnion Y).card:ℝ) ≤ b/64 :=
  le_trans (show ((E.biUnion Y).card:ℝ) ≤ ∑ n ∈ E, ((Y n).card:ℝ) by
    exact_mod_cast (card_biUnion_le (s := E) (t := Y))) ((sum_le_sum h).trans (quota_sum hb E))

theorem survives {x y z : Word s} {L R : ℕ → Sites s}
    (hb : 0 ≤ b) (hs : b ≤ ((errors x z).card:ℝ)) (hp : 0 < b)
    (hl : ∀ n ∈ E, ((L n).card:ℝ) ≤ quota b n)
    (hr : ∀ n ∈ E, ((R n).card:ℝ) ≤ quota b n)
    (h : ∀ i, x i ≠ y i → ∃ n ∈ E, i ∈ L n ∨ i ∈ R n) :
    b/2 < ((errors y z).card:ℝ) := by
  have hu : errors x z ⊆ errors y z ∪ (E.biUnion L ∪ E.biUnion R) := by
    intro i hi
    by_cases he : x i = y i
    · exact mem_union_left _ (mem_errors.mpr (he ▸ mem_errors.mp hi))
    obtain ⟨n,hn,hh⟩ := h _ he
    exact mem_union_right _ (mem_union.mpr
      (hh.imp (fun h => mem_biUnion.mpr ⟨n,hn,h⟩) (fun h => mem_biUnion.mpr ⟨n,hn,h⟩)))
  have he : ((errors x z).card:ℝ) ≤ ((errors y z).card:ℝ) +
      (((E.biUnion L).card:ℝ)+(E.biUnion R).card) := by
    exact_mod_cast (card_le_card hu).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  linarith only [he,hs,hp,spent hb hl,spent hb hr]

end
end Erdos1183.Near.Remote
