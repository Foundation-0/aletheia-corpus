import Erdos1183.TerminalGiantTrail

/-! The actual angular event may be measured in full coordinates
or in any projection within a uniformly bounded error. Distinct
labels give disjoint reference windows. -/

namespace Erdos1183.Terminal.Giant
open Finset Run Window
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {J : Tree.Extension α}
variable {H M L T a z ε h p g q : ℕ} {F : Finset ℕ}

structure Scale (g p q : ℕ) : Prop where
  positive : 0 < g
  size : pool p q ≤ 2^g
  list : pool p q*(2*q)*2 < 2^g

theorem overlap_at (hb : (clock α β).Bound q) (hg : Scale g p q)
    (hT : H ≤ T) (hm : 0 < M) (hl : 0 < L)
    (hf : ∀ s ∈ F, ∃ u v, Band J wt H M s u v ∧ L ≤ weight wt (light J u v) ∧
      ObservedAt (clock α β) (combined wt cw) T h p u v a z ε) :
    F.card ≤ spreadCost g p q T (2*ε) M L := by
  choose! l f hs hsize ho using hf
  let k := index J wt H M
  let lo t := l (k t)
  let E := F.image f
  have hleft : ∀ s ∈ F, k (f s) = s := fun s hs' => (hs s hs').label
  have he : E.card = F.card :=
    card_image_of_injOn fun s hs t ht hst => (hleft s hs).symm.trans
      ((congrArg k hst).trans (hleft t ht))
  have hrep : ∀ t ∈ E, k t ∈ F ∧ f (k t) = t := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    rw [hleft s hs]
    exact ⟨hs,rfl⟩
  have hbd : ∀ t ∈ E, Band J wt H M (k t) (lo t) t := by
    intro t ht
    have hh := hs _ (hrep t ht).1
    rwa [(hrep t ht).2] at hh
  have hres : ∀ t ∈ E, ∃ I U, (clock α β).Between (lo t) t I ∧
      (clock α β).Sample (Tree.heavy (combined wt cw) T) h p t I U ∧
      a + weight (combined wt cw) I ≤ z+ε ∧ z ≤ a + weight (combined wt cw) I+ε := by
    intro t ht
    have hh := ho _ (hrep t ht).1
    rw [(hrep t ht).2] at hh
    obtain ⟨I,⟨hi,U,hu⟩,h₁,h₂⟩ := hh
    exact ⟨I,U,hi,hu,h₁,h₂⟩
  choose! I U hi hu h₁ h₂ using hres
  rw [← he]
  refine bounded_overlap (J := trail J β) (wt := combined wt cw)
    hb hg.positive hg.size hg.list hu
    (fun x hx => le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)) hi
    (fun t ht => ⟨ref_between J ((hbd t ht).ordered.trans (hbd t ht).bound),
      ref_between J (hbd t ht).bound⟩) hl ?_ ?_ ?_
  · intro t ht u hu' htu
    have hn : k t ≠ k u := fun h => htu.ne ((hrep t ht).2.symm.trans
      ((congrArg f h).trans (hrep u hu').2))
    have hgap := (hbd t ht).before (hbd u hu') hn htu
    have hL := hsize _ (hrep t ht).1
    rw [(hrep t ht).2] at hL
    exact (Nat.add_le_add_left hL _).trans
      (trail_lower (hbd t ht).toStable hT hgap.le)
  · exact fun t ht => trail_upper (hbd t ht).toStable hm
  · intro t ht u hu'
    have := h₁ _ hu'
    have := h₂ _ ht
    omega

end Erdos1183.Terminal.Giant
