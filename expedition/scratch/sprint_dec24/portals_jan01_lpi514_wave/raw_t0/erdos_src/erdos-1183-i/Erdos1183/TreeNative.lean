import Erdos1183.TreePadded

/-! The ordinary window tests already bound the active width.
A sharper optional bound can be obtained from the padded test at
the zero incoming shift, even at a stop without a live window. -/

namespace Erdos1183.Tree.Remote
open Finset Terminal
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Stage α} {e₀ : ℕ → ℕ}
    {L d K g Q w : ℕ} {P : Node α} {wt : α → ℕ}

def activeBound (B n : ℕ) := 2*(B*Nat.log 2 n)

theorem active_width (hp : R.Pending e₀ L s) :
    WidthLE ↥s.P.active (activeBound R.B (s.P.length R.wt)) := by
  let h₀ := s.P.shift_zero R.wt
  obtain ⟨⟨G,hG,_⟩,_⟩ := hp.tested 0 h₀
  intro X ha
  unfold activeBound
  have hh := G.full_scale.width_le G.tests (s.P.subwt_pos R.pos)
    (hp.reached.feasible.all_shifts h₀) X ha
  exact hh.trans (Nat.mul_le_mul_left _ (by rw [← hG.ratio];exact G.bound))

theorem Padded.cap (ha : Padded P wt d K) (hw : ∀ x, 0 < wt x)
    (hwidth : WidthLE ↥P.active w) : Cap ↥P.active (w*K) := by
  have h₀ := P.shift_zero wt
  refine (ha _ h₀).optional_cap hwidth (P.subwt_pos hw) (a := P.base+0) ?_
  intro I hi
  have hx := Node.level_mem (P := P) (wt := wt) I hi
  have hy := Node.level_lt hx
  refine mem_filter.mpr ⟨Node.place h₀ hx,?_⟩
  rw [abs_le]
  omega

theorem active_cap (hp : R.Pending e₀ L s)
    (ha : Padded s.P R.wt d K) :
    Cap ↥s.P.active (activeBound R.B (s.P.length R.wt)*K) :=
  ha.cap R.pos (active_width hp)

theorem items_le (hw : ∀ i, 0 < wt i) (hr : (P.shifts wt).card ≤ Q) :
    Fintype.card ↥P.carry ≤ Q :=
  (Nat.le_succ _).trans ((P.carry_le hw).trans hr)

theorem incoming_levels (hr : (P.shifts wt).card ≤ 2^g) :
    ((ideals ↥P.carry).image (weight (P.carrywt wt))).card ≤ 2^(g+2) := by
  have hs : (ideals ↥P.carry).image (weight (P.carrywt wt)) ⊆ P.shifts wt := by
    intro x hx
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
    exact Node.carry_mem I (mem_ideals.mp hi)
  exact ((card_le_card hs).trans hr).trans (Dyadic.two_mono (by omega))

end
end Erdos1183.Tree.Remote

