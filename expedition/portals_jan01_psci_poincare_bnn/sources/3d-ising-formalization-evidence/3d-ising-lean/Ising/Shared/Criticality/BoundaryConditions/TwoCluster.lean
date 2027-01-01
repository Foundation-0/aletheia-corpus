import Ising.Shared.Criticality.BoundaryConditions.Graph

/-!
# FV-ADCS, combinatorial layer: at most two boundary clusters through a core

Notes L7 / N9, the step that replaces the 0-1 law (proved here). If no three points of `Y`
that are pairwise disconnected in `η` are connected to the core `D`, then at most two clusters
of `η` meet the set `W = adcsReach η Y D` of the points of `D` connected to `Y`, so the number
`|S|` of connected ordered pairs of points of `W` is at least `|W|² / 2`.

The statement is free of currents and analysis.
-/

open Finset

namespace Ising3D

variable {V : Type*}

/-- **L7** (square form). If `adcsTri η Y D` fails, then `|W|² ≤ 2 |S|`, where
`W = adcsReach η Y D` and `S = adcsPairs η Y D`.

Proof (referee §2, L7): if three clusters of `η` met `W`, say at `w₁, w₂, w₃`, then points
`b₁, b₂, b₃ ∈ Y` with `w_k` connected to `b_k` would witness `adcsTri η Y D`. So
`W = A₁ ⊔ A₂` with `A₁`, `A₂` (possibly empty) the traces of two clusters, `S ⊇ A₁² ⊔ A₂²`,
and `|A₁|² + |A₂|² ≥ (|A₁| + |A₂|)² / 2`. -/
theorem adcs_card_reach_sq_le (η : Finset (Sym2 V)) (Y D : Finset V) (h : ¬ adcsTri η Y D) :
    #(adcsReach η Y D) ^ 2 ≤ 2 * #(adcsPairs η Y D) := by
  classical
  set W := adcsReach η Y D with hW
  rcases W.eq_empty_or_nonempty with hWe | ⟨w₁, hw₁⟩
  · rw [hWe]
    simp
  -- the points of `W` connected to `w₁`, and the others
  set A := W.filter fun y ↦ adcsConn η w₁ y with hA
  set B := W.filter fun y ↦ ¬ adcsConn η w₁ y with hB
  have hcard : #W = #A + #B := (Finset.card_filter_add_card_filter_not _).symm
  -- the others form one cluster: otherwise three boundary clusters reach the core
  have hBB : ∀ y ∈ B, ∀ z ∈ B, adcsConn η y z := by
    intro y hy z hz
    by_contra hyz
    obtain ⟨hyW, hy1⟩ := Finset.mem_filter.1 hy
    obtain ⟨hzW, hz1⟩ := Finset.mem_filter.1 hz
    obtain ⟨hw₁D, b₁, hb₁, hwb₁⟩ := adcsReach_mem_iff.1 hw₁
    obtain ⟨hyD, b₂, hb₂, hyb₂⟩ := adcsReach_mem_iff.1 hyW
    obtain ⟨hzD, b₃, hb₃, hzb₃⟩ := adcsReach_mem_iff.1 hzW
    refine h ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, ?_, ?_, ?_, ⟨w₁, hw₁D, adcsConn_symm hwb₁⟩,
      ⟨y, hyD, adcsConn_symm hyb₂⟩, ⟨z, hzD, adcsConn_symm hzb₃⟩⟩
    · exact fun h12 ↦ hy1 (adcsConn_trans hwb₁ (adcsConn_trans h12 (adcsConn_symm hyb₂)))
    · exact fun h13 ↦ hz1 (adcsConn_trans hwb₁ (adcsConn_trans h13 (adcsConn_symm hzb₃)))
    · exact fun h23 ↦ hyz (adcsConn_trans hyb₂ (adcsConn_trans h23 (adcsConn_symm hzb₃)))
  have hsub : A ×ˢ A ∪ B ×ˢ B ⊆ adcsPairs η Y D := by
    intro p hp
    rw [adcsPairs_mem_iff]
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨h1W, h1c⟩ := Finset.mem_filter.1 h1
      obtain ⟨h2W, h2c⟩ := Finset.mem_filter.1 h2
      exact ⟨h1W, h2W, adcsConn_trans (adcsConn_symm h1c) h2c⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      exact ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1, hBB _ h1 _ h2⟩
  have hdisj : Disjoint (A ×ˢ A) (B ×ˢ B) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_filter.1 (Finset.mem_product.1 hp').1).2
      (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
  have hS : #A * #A + #B * #B ≤ #(adcsPairs η Y D) := by
    rw [← Finset.card_product, ← Finset.card_product, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have h2 : (2 * #A * #B : ℤ) ≤ #A * #A + #B * #B := by
    nlinarith [sq_nonneg ((#A : ℤ) - #B)]
  have h3 : 2 * #A * #B ≤ #A * #A + #B * #B := by exact_mod_cast h2
  rw [hcard]
  nlinarith

end Ising3D
