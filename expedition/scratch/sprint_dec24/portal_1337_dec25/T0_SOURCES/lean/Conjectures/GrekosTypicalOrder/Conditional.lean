import Conjectures.GrekosTypicalOrder.GapAssembly

/-!
# `S 3 = 5` conditional on the finite labels
-/

namespace GrekosTypicalOrder

theorem S_three_eq_five_of_labels (hL : GapLabelsStatement) :
    S 3 = 5 ∧ ∃ A : Set ℕ, order A ≤ 3 ∧ typicalOrder A = 5 :=
  Architecture.S_three_eq_five_of_steps 76 (Architecture.InvK 76 2) (Architecture.InvK 76 1)
    (Architecture.addMarkK 76) (gapStatement_of_labels hL 76) (fun _ h => Architecture.InvK.mark_le h)
    (fun _ h => Architecture.InvK.mark_le h) ⟨Architecture.initStateK, Architecture.InvK_init 76, rfl⟩

end GrekosTypicalOrder
