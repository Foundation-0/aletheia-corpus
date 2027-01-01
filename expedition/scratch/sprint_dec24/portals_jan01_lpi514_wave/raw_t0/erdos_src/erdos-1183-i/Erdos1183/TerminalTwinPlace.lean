import Erdos1183.TerminalTwinSafe
import Erdos1183.TerminalTwinMass
import Erdos1183.TerminalGiantMarks

/-! The same local coordinate in both incoming copies. It lies in
the actual active interval even when the light offset is not a rank. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical
noncomputable section

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {I : Finset α} {R : Finset β}
variable {J : Tree.Extension α} {σ : Scope} {ok : ℕ → Prop}
variable {s T t j a r b u v : ℕ}

def place (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ) (I : Finset α)
    (u v T a j : ℕ) :=
  offset J wt cw u v a + mass wt T (body α u v ∩ I) + j

theorem place_inside (hs : Band J wt σ.H σ.M s u v)
    (hj : j ≤ weight wt (light J u v)) :
    a ≤ place J wt cw I u v T a j ∧
    place J wt cw I u v T a j ≤ a+weight wt univ := by
  have hp := clock_patch (β := β) J hs.ordered hs.bound
  have hh := hp.weight (combined wt cw) univ (Tree.trace_full _)
  have hsub : lift (anchor J β u v) (univ : Finset ↥(largeBlock α β u v))
      (liftBlock (light J u v) β) ⊆ (univ : Finset α).disjSum (univ : Finset β) := by
    rintro (x|y) _
    · exact inl_mem_disjSum.mpr (mem_univ _)
    · exact inr_mem_disjSum.mpr (mem_univ _)
  have hi := weight_mono (combined wt cw) hsub
  have he : weight (inducedWeight (combined wt cw) (largeBlock α β u v)) univ =
      weight wt (body α u v) + weight cw univ :=
    (Tree.extend_weight_full (combined wt cw) _).trans (weight_combined _ _ _ _)
  rw [hh,he,lift_weight,weight_combined] at hi
  have hsub' : mass wt T (body α u v ∩ I) ≤ weight wt (body α u v) :=
    weight_mono _ (inter_subset_right.trans inter_subset_left)
  unfold place offset
  omega

structure Sided (σ : Scope) (wt : α → ℕ) (cw : β → ℕ)
    (I : Finset α) (u v : ℕ) (ok : ℕ → Prop) (r b : ℕ) where
  row : Side (inducedWeight (combined wt cw) (largeBlock α β u v))
  chosen : ok row.step
  long : r ≤ row.movers.card
  projected : mass (inducedWeight (combined wt cw) (largeBlock α β u v)) σ.T row.base =
    mass wt σ.T (body α u v ∩ I) + b

theorem sided (hs : safe (combined wt cw) (largeBlock α β u v) ok s (I.disjSum R))
    (hg : ∀ e, ok e → Legal (combined wt cw) σ.T σ.h σ.p e)
    (hr : r ≤ s) (hR : R ∈ bucket cw σ.T b) :
    Nonempty (Sided σ wt cw I u v ok r b) := by
  obtain ⟨e,he,K,G,hc,hg',h₁,h₂⟩ := hs
  let p : Side (inducedWeight (combined wt cw) (largeBlock α β u v)) := ⟨e,K,G,hc⟩
  have hh : Contains p (Tree.restrict (largeBlock α β u v) (I.disjSum R)) := ⟨h₁,h₂⟩
  refine ⟨p,he,hr.trans hg',?_⟩
  have h := hh.fixed (hg e he).small (empty_subset _)
  rw [union_empty,mass_block,(mem_filter.mp hR).2] at h
  exact h

namespace Sided

variable (p : Sided σ wt cw I u v ok r b)

def display (J : Tree.Extension α) (a : ℕ) :=
  p.row.display (offset J wt cw u v a)

theorem temporal (hb : Suitable σ wt β) (hs : Band J wt σ.H σ.M s u v)
    (hg : ∀ e, ok e → Legal (combined wt cw) σ.T σ.h σ.p e)
    (ht : t ≤ p.row.movers.card) (a j : ℕ) :
    place J wt cw I u v σ.T a j + b ≤ Angle.point (p.display J a) j t ∧
    Angle.point (p.display J a) j t ≤ place J wt cw I u v σ.T a j + b + σ.E := by
  have hh : Contains p.row p.row.base := ⟨Subset.rfl,subset_union_left⟩
  have hc : Fintype.card ↥(largeBlock α β u v) ≤ σ.q := by
    rw [Fintype.card_coe]
    exact (card_le_card (persistent hs.ordered le_rfl hs.bound)).trans (hb.clock _)
  have h := hh.temporal (hg _ p.chosen).small hc ht (offset J wt cw u v a) j
  rw [p.projected] at h
  unfold place display Scope.E
  omega

end Sided
end
end Erdos1183.Terminal.Giant
