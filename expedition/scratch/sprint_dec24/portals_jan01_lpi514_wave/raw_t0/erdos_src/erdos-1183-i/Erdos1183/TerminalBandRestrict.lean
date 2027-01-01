import Erdos1183.TerminalPlanRestrict
import Erdos1183.TerminalBandInputs

/-! Restrict the incoming factor to an arbitrary interval of its
ideal lattice. The base takes up precisely the fixed lower weight. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {σ : Scope} {R : Plan} {S : Finset ℕ}
variable {a h i A : ℕ} {C : Cuts} {B V : Finset β}

def carryInclusion (α : Type*) (V : Finset β) : α ⊕ ↥V → α ⊕ β :=
  Sum.map id Subtype.val

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem preserves_carry (wt : α → ℕ) (cw : β → ℕ) (V : Finset β) :
    Preserves (combined wt (inducedWeight cw V)) (combined wt cw) (carryInclusion α V) := by
  constructor
  · rintro (x|x) (y|y)
    · change (Sum.inl x : α ⊕ β) ≤ Sum.inl y ↔ (Sum.inl x : α ⊕ ↥V) ≤ Sum.inl y
      rw [Sum.inl_le_inl_iff,Sum.inl_le_inl_iff]
    · exact iff_of_false (fun h => Sum.not_inl_le_inr h) (fun h => Sum.not_inl_le_inr h)
    · exact iff_of_false (fun h => Sum.not_inr_le_inl h) (fun h => Sum.not_inr_le_inl h)
    · change (Sum.inr x.val : α ⊕ β) ≤ Sum.inr y.val ↔ (Sum.inr x : α ⊕ ↥V) ≤ Sum.inr y
      rw [Sum.inr_le_inr_iff,Sum.inr_le_inr_iff]
      rfl
  · rintro (x|x) <;> rfl

omit [DecidableEq β] in
theorem restrict_clock (h : Suitable σ wt β) (V : Finset β) :
    Suitable σ wt ↥V := by
  have hc : Fintype.card ↥V ≤ Fintype.card β := by rw [Fintype.card_coe]; exact card_le_univ _
  refine ⟨?_,hc.trans h.ext,h.len⟩
  intro t
  by_cases ht : t ≤ Fintype.card α
  · have hh := h.clock t
    rw [clock_active ht,largeBlock,card_disjSum,card_univ] at hh ⊢
    exact (Nat.add_le_add_left hc _).trans hh
  · have he : (clock α ↥V).active t = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro (x|x) h
      · exact ht ((Window.mem_active.mp h).2.trans (Tree.last_lt x))
      · exact ht (Window.mem_active.mp h).2
    rw [he,card_empty]
    exact Nat.zero_le _

theorem BandInputs.restrict (H : BandInputs R σ C i h wt cw U S a A) (hv : Valid B V) :
    BandInputs R σ C i h wt (inducedWeight cw (V \ B)) U S (a + weight cw B) A := by
  refine ⟨H.link,H.valid,restrict_clock H.small _,H.tests,(preserves_carry _ _ _).inputs H.data,
    ?_,H.cap,?_⟩
  · refine disj_support ?_
    intro I K hi hk
    have hv' := Tree.trace_box hv.lo hv.hi hv.sub (Tree.extend_ideal hk)
    have hw := H.support _ (disj_ideal hi (Tree.mem_box.mp hv').1)
    have hd : Disjoint B (Tree.extend K) :=
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (Tree.extend_sub K hy)).2 hx)
    rw [weight_combined,weight_union cw hd,Tree.extend_weight] at hw
    change a+weight cw B+weight (fun x : ↥(V \ B) => cw x.val) K+weight wt I ∈ S
    rwa [show a+weight cw B+weight (fun x : ↥(V \ B) => cw x.val) K+weight wt I =
      a+(weight wt I+(weight cw B+weight (fun x : ↥(V \ B) => cw x.val) K)) by ring]
  · rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_right 2 (Nat.add_le_add_left (card_le_univ _) _)).trans_lt H.room

end
end Erdos1183.Terminal.Run
