module

public import AbcConjecture.Foundations.HadamardValuedLattices.GradingLaws.PreservedSubobjects
public import AbcConjecture.Foundations.HadamardValuedLattices.GradingLaws.MonotoneImages

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.GradingLaws
open HCone
variable {L : Type*} [RkLat L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem val_inf_resMap (T : Icc b a) (U : L) : val (T ⊓ resMap b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := ValLat.modular b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem product_ind_res (T : Icc b a) (x : Fil L) : ip (ind T) (res b a x) = ip (ind T.1) x - ip (ind b) x := by
  simp only [inner_indicator_eq_integral]
  rw [← integral_sub (integrable_val_inf_step _ x) (integrable_val_inf_step _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := val_inf_resMap T (x.step c)
  have h' := RkLat.val_icc T
  dsimp only
  rw [show (res b a x).step c = resMap b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem mean_res (x : Fil L) : (res b a x).mean = ip (ind a) x - ip (ind b) x := by
  rw [← inner_indicator_top₂, product_ind_res]
  rfl

variable {x x' : Fil L}

end Icc

end AbcFoundations.Fil.GradingLaws
