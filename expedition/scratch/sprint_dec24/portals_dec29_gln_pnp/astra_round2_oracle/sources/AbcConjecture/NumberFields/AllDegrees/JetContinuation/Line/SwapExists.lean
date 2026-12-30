import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.JetTheory

namespace SwapExists

def swapMap (p m i : ℕ) : AA p m ≃ₗ[ZMod (p ^ (m + 1))] AA p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem swapMap_single (p m i l : ℕ) : swapMap p m i (eA l) = eA (Equiv.swap 0 i l) := by
  simp [swapMap, eA]

theorem swapMap_mem (p m i : ℕ) : swapMap p m i ∈ FinitaryGLZModPow p m := by
  show ∀ᶠ n in atTop, swapMap p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := swapMap_single p m i n
  simpa [eA, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end SwapExists

open SwapExists in
theorem swapExists : SwapExists := fun p _ m i =>
  ⟨⟨swapMap p m i, swapMap_mem p m i⟩, fun l => swapMap_single p m i l⟩

end AbcNumberFields.DegreeFree.Continued.Line
