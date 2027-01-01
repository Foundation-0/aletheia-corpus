import Erdos1183.TerminalTuningValid
import Erdos1183.TerminalRecipeGrid

/-! The incompatible-item count, the active cube factor and the
allowed grid all fit simultaneously. -/

namespace Erdos1183.Terminal.Run.Recipe.Tuning.Large
open scoped Classical
noncomputable section

variable {R : Tuning} {n u w l K E k : ℕ}
variable (h : R.Large n u w l)
include h

theorem grid_length (hk : K ≤ u) : 2^32*(K+1)^9 ≤ Nat.log 2 n/R.A/128 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
  have hs : K+1 ≤ u^2 :=
    (show K+1 ≤ 2*u by have := h.pos;omega).trans
      (by rw [sq]; exact Nat.mul_le_mul_right _ (le_trans (by decide) h.big))
  calc
    _ ≤ u*(u^2)^9*u := Nat.mul_le_mul (Nat.mul_le_mul h.big
      (Nat.pow_le_pow_left hs _)) (le_trans (by decide) h.big)
    _ = u^20 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right h.pos (by decide : 20 ≤ 64)).trans h.flat_size

theorem grid_margin :
    R.Q*R.Q*(Nat.log 2 n/R.A/128/2) ≤ R.V*(Nat.log 2 n/R.A/R.H) := by
  let b := Nat.log 2 n/R.A
  have hb : b ≤ R.H*(2*(b/R.H)) := twice_floor R.height_pos (h.H.trans h.floor)
  calc
    _ ≤ R.Q*R.Q*(R.H*(2*(b/R.H))) :=
      Nat.mul_le_mul_left _ ((Nat.div_le_self (b/128) 2).trans ((Nat.div_le_self b 128).trans hb))
    _ = _ := by unfold Tuning.V; dsimp [b];ring

theorem grid_room : let s := Nat.log 2 n/R.A/128
    R.B*Nat.log 2 n < (s-s/2)*(R.C+1) := by
  let b := Nat.log 2 n/R.A
  let s := b/128
  have hb : 128 ≤ b := (le_trans (by decide) h.big).trans h.floor
  have hs : 0 < s := Nat.div_pos hb (by decide)
  have ht : 1024*R.A*R.B ≤ R.C :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 8192))).trans R.room
  have hh : b ≤ 512*(s-s/2) := by dsimp [s];omega
  calc
    _ ≤ R.B*(R.A*(2*(512*(s-s/2)))) :=
      Nat.mul_le_mul_left _ (h.approx.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)))
    _ = (s-s/2)*(1024*R.A*R.B) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le ht) (by omega)

theorem grid_count (he : E ≤ u) (hk : K ≤ u) :
    (u^3+E+1)*(R.V*K) ≤ u^7+1 := by
  have hu : 2 ≤ u := le_trans (by decide) h.big
  have hh : Within u (u^3) 3 := le_rfl
  have hv := (hh.add (Within.unit he) hu).add (Within.unit (by omega : 1 ≤ u)) hu
  exact Nat.le_trans (hv.mul ((Within.unit h.V).mul (Within.unit hk))) (Nat.le_succ _)

theorem grid_cube (hk : k ≤ u) : ProductBound 2 (u^7+1) k (u^3) := by
  have ha : 2*(u^7+1)+1 ≤ 2^(8*u+2) := by
    rw [pow_add]
    have := h.places
    omega
  refine ProductBound.of_bits (by decide : 2 ≤ 2^1) ha ?_
  have hb : 1+(8*u+2) ≤ u^2 := by
    have hc : 11*u ≤ u^2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ (le_trans (by decide) h.big)
    have := h.pos;omega
  exact (Nat.mul_le_mul hb hk).trans (by rw [← pow_succ])

theorem grid (hp : 0 < K) (hk : K ≤ u) (he : E ≤ u) (hc : k ≤ u) :
    (R.atSize n u w l).GridBudget K R.V R.C (u^3) E k :=
  ⟨hp,R.stride_pos,h.grid_length hk,R.period,h.grid_margin,h.grid_room,
    h.grid_count he hk,h.grid_cube hc⟩

end
end Erdos1183.Terminal.Run.Recipe.Tuning.Large
