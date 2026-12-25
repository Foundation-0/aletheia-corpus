import Conjectures.GrekosTypicalOrder.GapFinal4

/-!
# Cardinality bound and `O ⊆ Fnat`
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O : Finset ℕ) (b c q : ℕ)

theorem Fnat_card (xv : Var → ℕ) : (Fnat O b c q xv).card ≤ (FIall O b c q).card :=
  (Finset.card_image_le).trans (Finset.card_le_card (Isel_sub O b c q))

end

end GapForms

end GrekosTypicalOrder
