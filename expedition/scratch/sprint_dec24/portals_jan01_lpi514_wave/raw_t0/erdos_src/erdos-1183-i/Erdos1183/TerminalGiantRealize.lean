import Erdos1183.TerminalGiantAligned

/-! Lift the two ordered sides to actual witnesses with common
mandatory and horizontal traces. The selected temporal movers can
never contribute to a giant change. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {u v t e a h p T q z w j r m i : ℕ}
variable {F Y D Z : Finset α} {wt : α → ℕ} {ok : ℕ → Prop}

omit [Fintype α] in
theorem lift_giant {x : α} (P Q : Side (inducedWeight wt F))
    {U U' : Finset ↥F} (hu : U ⊆ P.movers) (ht : P.step ≤ T)
    (hx : T < wt x) (hm : x ∈ lift D (P.base ∪ U) Z \ lift D (Q.base ∪ U') Z) :
    ∃ y : ↥F, y.val = x ∧ T < inducedWeight wt F y ∧ y ∈ P.base \ Q.base := by
  obtain ⟨y,rfl,hy,hn⟩ := lift_diff hm
  have hwt : T < inducedWeight wt F y := hx
  have hno : y ∉ U := fun h => hwt.not_ge ((P.cube.equal _ (hu h)).le.trans ht)
  exact ⟨y,rfl,hwt,mem_sdiff.mpr ⟨(mem_union.mp hy).resolve_right hno,
    fun h => hn (mem_union_left _ h)⟩⟩

theorem Pair.realized (P : Pair (inducedWeight wt F) ok r m T)
    (hh : Patch V u v F Y D)
    (hc : Constant V (Tree.heavy wt T) u v) (hf : F ⊆ V.active v)
    (hl : ∀ e, ok e → Legal wt T h p e)
    {U U' : Finset ↥F} (hu : U ⊆ P.p.movers) (hu' : U' ⊆ P.q.movers)
    (ht : 2*h ≤ U.card) (ht' : 2*h ≤ U'.card) (hz : Z ∈ Tree.traces Y) :
    Aligned V wt T h p u v (lift D (P.p.base ∪ U) Z) (lift D (P.q.base ∪ U') Z) := by
  have hl₁ := hl _ P.left
  have hl₂ := hl _ P.right
  refine ⟨site_observed hh hc hf P.p hl₁ hu ht hz,site_observed hh hc hf P.q hl₂ hu' ht' hz,
    ?_,lift_move.trans hf,lift_move.trans hf,?_⟩
  · intro x hx h₁
    by_contra hn
    obtain ⟨y,-,hwt,hm⟩ := lift_giant P.p P.q hu hl₁.small hx (mem_sdiff.mpr ⟨h₁,hn⟩)
    exact (mem_sdiff.mp hm).2 (P.directed _ hwt (mem_sdiff.mp hm).1)
  · intro x hx y hy
    obtain ⟨x',rfl,hx',hx''⟩ := lift_giant P.q P.p hu' hl₂.small
      (mem_changes.mp hx).1 (mem_inter.mp hx).2
    obtain ⟨y',rfl,hy',hy''⟩ := lift_giant P.q P.p hu' hl₂.small
      (mem_changes.mp hy).1 (mem_inter.mp hy).2
    obtain ⟨z,hz₁,hz₂⟩ := P.linked x' hx' hx'' y' hy' hy''
    exact ⟨z.val,hf z.property,hz₁,hz₂⟩

theorem anchor_point (hh : Patch V u v F Y D)
    (P : Side (inducedWeight wt F)) {U : Finset ↥F} (hu : U ⊆ P.movers) (a j : ℕ) :
    Angle.point (P.display (a+weight wt D)) j U.card =
      a + weight wt (lift D (P.base ∪ U) ∅) + j := by
  have hh' := hh.point P hu a (Tree.trace_empty Y)
  rw [show weight wt ∅ = 0 by simp [weight]] at hh'
  unfold Angle.point at hh' ⊢
  omega

theorem Pair.aligned (P : Pair (inducedWeight wt F) ok r m T)
    (hh : Patch V u v F Y D)
    (hc : Constant V (Tree.heavy wt T) u v) (hf : F ⊆ V.active v)
    (hl : ∀ e, ok e → Legal wt T h p e)
    (ht : 2*h ≤ t) (ht' : t ≤ P.p.movers.card)
    (hi : 2*h ≤ i) (hi' : i ≤ P.q.movers.card) (a j : ℕ) :
    ∃ I J, Aligned V wt T h p u v I J ∧
      Angle.point (P.p.display (a+weight wt D)) j t = a+weight wt I+j ∧
      Angle.point (P.q.display (a+weight wt D)) j i = a+weight wt J+j := by
  obtain ⟨U,hu,rfl⟩ := exists_subset_card_eq ht'
  obtain ⟨U',hu',rfl⟩ := exists_subset_card_eq hi'
  exact ⟨_,_,P.realized hh hc hf hl hu hu' ht hi (Tree.trace_empty Y),
    anchor_point hh P.p hu a j,anchor_point hh P.q hu' a j⟩

end Erdos1183.Terminal.Giant
