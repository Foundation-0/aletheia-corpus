import Erdos1183.TreeFlow
import Erdos1183.TreeBranch

/-! Edges are computed directly from the mean number of selected tiles.
Vertex labels may retain history, origin, and index. -/

namespace Erdos1183.Tree.Grid
open Finset
open scoped Classical BigOperators

variable {α V : Type*} [PartialOrder α] [Fintype α] (g : Grid α)
    (label : ℕ → ℕ → Tile → V)

noncomputable def offspring (w : V) : ℝ :=
  𝔼 o ∈ g.origins, 𝔼 k ∈ range g.R, ∑ T ∈ g.chosen o k,
    if label o k T = w then 1 else 0

theorem offspring_nn (w : V) : 0 ≤ g.offspring label w := by
  refine expect_nonneg fun _ _ => expect_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split <;> simp

theorem witness (w : V) (h : 0 < g.offspring label w) :
    ∃ o ∈ g.origins, ∃ k ∈ range g.R, ∃ T ∈ g.chosen o k, label o k T = w := by
  by_contra hn
  have hz : g.offspring label w = 0 := by
    calc
      _ = 𝔼 _o ∈ g.origins, 𝔼 _k ∈ range g.R, (0 : ℝ) := by
        refine expect_congr rfl fun o ho => expect_congr rfl fun k hk =>
          sum_eq_zero fun T ht => ite_eq_right ?_
        exact fun he => hn ⟨o,ho,k,hk,T,ht,he⟩
      _ = _ := by simp
  exact h.ne hz.symm

variable [Fintype V]

theorem offspring_eq (f : V → ℝ) :
    (∑ w, g.offspring label w * f w) =
      𝔼 o ∈ g.origins, 𝔼 k ∈ range g.R, ∑ T ∈ g.chosen o k, f (label o k T) := by
  simp only [offspring,expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun o _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun k _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  simp

theorem offspring_mean {f : V → ℝ} {a : Tile → ℝ}
    (he : ∀ o ∈ g.origins, ∀ k ∈ range g.R, ∀ T ∈ g.chosen o k, f (label o k T) = a T) :
    (∑ w, g.offspring label w * f w) = g.mean a := by
  rw [offspring_eq]
  exact expect_congr rfl fun o ho => expect_congr rfl fun k hk => sum_congr rfl (he o ho k hk)

theorem offspring_cover {f : V → ℝ} {a : Tile → ℝ} {stop : V → Prop}
    {H : ℕ → ℕ → Finset Tile} (ha : ∀ T, 0 ≤ a T)
    (he : ∀ o ∈ g.origins, ∀ k ∈ range g.R, ∀ T ∈ g.chosen o k, f (label o k T) = a T)
    (hc : ∀ o ∈ g.origins, ∀ k ∈ range g.R, ∀ T ∈ g.chosen o k,
      ¬stop (label o k T) → T ∈ H o k) :
    (∑ w, g.offspring label w * Flow.ongoing stop f w) ≤
      𝔼 o ∈ g.origins, 𝔼 k ∈ range g.R, ∑ T ∈ H o k, a T := by
  rw [offspring_eq]
  refine expect_le_expect fun o ho => expect_le_expect fun k hk => ?_
  let C := (g.chosen o k).filter fun T => ¬ stop (label o k T)
  have hs : C ⊆ H o k :=
    fun T ht => hc _ ho _ hk T (mem_filter.mp ht).1 (mem_filter.mp ht).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun T _ _ => ha T))
  dsimp [C]
  rw [sum_filter]
  refine sum_le_sum fun T ht => ?_
  rw [Flow.ongoing,he o ho k hk T ht]
  split <;> simp_all

end Erdos1183.Tree.Grid
