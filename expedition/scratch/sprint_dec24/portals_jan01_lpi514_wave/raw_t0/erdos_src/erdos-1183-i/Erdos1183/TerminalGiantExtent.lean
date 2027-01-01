import Erdos1183.TerminalGiantCodes

/-! First sites at fixed route and code lie in a controlled
interval. Their large shift is exact. Each unknown part costs
at most one list of items of weight bounded by the coarse
threshold, plus the horizontal cutoff. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {J : Tree.Extension α} {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {a B : ℕ}

theorem Scope.pad_le (σ : Scope) (B : ℕ) : 2*B ≤ σ.pad*B :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

namespace Ticket
variable (e : Ticket σ J wt cw) {f : Ticket σ J wt cw}

noncomputable def past (B : ℕ) :=
  weight (combined wt cw) (trail J β e.v \ coarse (combined wt cw) σ.T B)

def bulk (B : ℕ) :=
  weight (combined wt cw) (coarse (combined wt cw) σ.T B ∩ e.I)

theorem locate (hb : Suitable σ wt β) (a B : ℕ) :
    e.first a ≤ a + e.bulk B + e.past B + σ.q*max σ.T (B-1) + σ.M ∧
    a + e.bulk B + e.past B ≤ e.first a + σ.q*max σ.T (B-1) + σ.M := by
  let G := coarse (combined wt cw) σ.T B
  have ht : ∀ x ∉ G, combined wt cw x ≤ max σ.T (B-1) :=
    fun x hx => le_of_not_gt fun he => hx (mem_filter.mpr ⟨mem_univ _,he⟩)
  have hi := e.aligned.left.inside
  have h₁ := hi.bound (ref_between J e.stable.bound) hb.clock ht
  have h₂ := (ref_between J (e.stable.ordered.trans e.stable.bound)).bound hi hb.clock ht
  have h₃ := trail_upper (G := G) (cw := cw) e.stable σ.width
  have h₄ := split_weight (combined wt cw) e.I G
  have h₅ := e.shift
  unfold first bulk past
  unfold trail at h₃ ⊢
  unfold G at *
  omega

theorem past_gap (hB : 0 < B) (he : e.laneAt B = f.laneAt B) :
    e.past B < f.past B + B := by
  have hh : e.past B / B = f.past B / B := (lane_eq (V := clock α β)
    (wt := combined wt cw) (G := coarse (combined wt cw) σ.T B) (B := B)
    (s := e.v) (t := f.v) (trail_mono J β) he).2
  have h1 := Nat.lt_mul_div_succ (e.past B) hB
  rw [hh,Nat.mul_succ] at h1
  exact h1.trans_le (Nat.add_le_add_right (Nat.mul_div_le _ _) _)

theorem extent (hb : Suitable σ wt β) (hB : 0 < B) (hn : e.Narrow B)
    (he : e.laneAt B = f.laneAt B) (hc : e.code B = f.code B) (a : ℕ) :
    e.first a < f.first a + σ.pad*B := by
  have h₁ := (e.locate hb a B).1
  have h₂ := (f.locate hb a B).2
  have h₃ := e.past_gap hB he
  have h₄ : e.bulk B = f.bulk B := congrArg (weight _) (e.same_shift he hc)
  have h₅ := e.narrow_bound hn
  have h₆ := σ.coarse.trans h₅
  have h₇ : B ≤ 2*σ.K*B :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) σ.positive)
  have h₈ := Nat.mul_le_mul_left σ.q
    (show max σ.T (B-1) ≤ 2*σ.K*B by omega)
  rw [show σ.pad*B = 2*B + 2*(σ.q*(2*σ.K*B)+(2*σ.K*B)) by unfold Scope.pad; ring]
  omega

end Ticket
end Erdos1183.Terminal.Giant
