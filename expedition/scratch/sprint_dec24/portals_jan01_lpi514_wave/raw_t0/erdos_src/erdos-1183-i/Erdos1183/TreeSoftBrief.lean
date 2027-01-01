import Erdos1183.TreePieceCases
import Erdos1183.TreeGridPanel

/-! Common constants for the first (unpriced) stage of a
decomposition. Each threshold depends only on the local length. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Terminal Terminal.Run Growth Growth.Design Word
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {B H n τ x : ℕ} {F : Profile B} {A : Setup F}
    {e₀ : ℕ → ℕ} {S : Finset ℕ}

def dirty (A : Setup F) := Pieces.dirty A.denomPeak B
def legal (A : Setup F) : Prop := 64 ≤ B ∧ 64*A.denomPeak ≤ A.denom

def panel (n : ℕ) (S : Finset ℕ) :=
  physical S (side (uAt n) (lg n)) (columns (uAt n))

structure Open (A : Setup F) (H τ n : ℕ) : Prop extends A.Scales H n where
  legal : A.legal
  cubes : 2*((padAt n)^2+1) ≤ uAt n
  localCap : 2*((idx n+1)^2+1) ≤ uAt n
  room : Pieces.Room A.denomPeak B n
  early : Reach (seedExact τ (idx n)) (gridReach (idx n))
  long : 2 ≤ n

theorem denom_pos (A : Setup F) : 0 < A.denomPeak :=
  A.light.threshold.trans_le (le_max_left _ _)

theorem opens (ha : A.legal) (H τ : ℕ) : ∀ᶠ n in atTop, A.Open H τ n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [A.scales H,cube_large,hi.eventually (Recipe.Tuning.parameter_large 4 2),
    hi.eventually (eventually_ge_atTop (2^16+B+A.denomPeak)),
    lg_large.eventually (eventually_ge_atTop A.denomPeak),hi.eventually (seed_reach τ),
    eventually_ge_atTop 2] with n hs hc ht hb hm he hn
  have hh : 0 < (idx n+1)^2 := by positivity
  exact ⟨hs,ha,hc,le_trans (by omega) ht,
    ⟨by omega,ha.1,by omega,by omega,A.denom_pos,hm⟩,he,hn⟩

theorem Open.brief (h : A.Open H τ n) (hc : ¬A.dirty n S) : A.Brief n S :=
  h.room.brief h.legal.2 (Pieces.clean hc).1

theorem Open.native (h : A.Open H τ n) (hc : ¬A.dirty n S)
    (hp : panel n S) (hx : S ⊆ interval x n)
    (he : e₀ n ≤ 2^(A.lower n)) : F.Native e₀ n S := by
  obtain ⟨_,hr,hs⟩ := Pieces.clean hc
  have hl : columns (uAt n) ≤ side (uAt n) (lg n) :=
    le_trans (Nat.le_succ _) ((Nat.le_self_pow (by decide : (9:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide)).trans (side_room h.light)))
  have ht : side (uAt n) (lg n) ≤ depth (uAt n) (lg n) :=
    Nat.le_mul_of_pos_left _ (by decide)
  have hh := physical.grid hp ht hl (h.room.ceiling hx hr)
  have hq : (idx n+1)^2 ≤ uAt n := by have := h.localCap;omega
  refine Clock.native h.light A.ratio h.branch h.basis h.toScales.depth h.localCap
    (Nat.pow_le_pow_right (by decide) hq) ⟨?_,?_⟩ hs ((h.brief hc).old he)
  · exact cube hs (d := (idx n+1)^2+1) le_rfl
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [A.ratio]
  exact hh

end
end Erdos1183.Tree.Compare.Clock.Setup

