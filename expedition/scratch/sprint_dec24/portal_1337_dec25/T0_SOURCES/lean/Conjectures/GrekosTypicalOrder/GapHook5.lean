import Conjectures.GrekosTypicalOrder.GapHook4
import Conjectures.GrekosTypicalOrder.GapBundle3

/-!
# The hook
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O : Finset ℕ) (b c q : ℕ)

theorem O_sub_Fnat (xv : Var → ℕ)
    {p : ℕ} (hp : p ∈ O) : p ∈ Fnat O b c q xv := by
  have hy : RL.y (Sum.inl p) ∈ Rset O b c q := Rset_y O b c q (by simp [Dy, hp])
  have := val_mem O b c q xv (Rset_Isel O b c q hy)
  have e : val b xv (FItem.r (Sum.inl (RL.y (Sum.inl p)))) = p := by
    simp [val, FItem.form, Item.form, RL.form, Y.form, evalV_const]
  rwa [e] at this

theorem Nbig' {xv : Var → ℕ} {J K W : ℕ} (hw : Win O b c q xv J K W) :
    denF O b c q * (W + 4 * Sg O b c q xv) ≤ xv Var.n := by
  refine le_trans ?_ hw.hn
  have h1 : 4 * Sg O b c q xv ≤ W * Sg O b c q xv := Nat.mul_le_mul_right _ (by have := hw.hW; omega)
  calc _ ≤ denF O b c q * (W * (1 + Sg O b c q xv)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

end

end GapForms

end GrekosTypicalOrder
