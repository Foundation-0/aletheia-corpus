/- Reading edition
Provides boundedness instances for sums, products and function types, and bounds integer
matrices and weight matrices by entry sizes, including a cubic bound on weight inner sums.
-/

import P.SpecialPoints.Q.QuantitativeReductionSizeBounds

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2 PureShimuraBounds2.Y
variable [TenVarPoly] {S : KernelTestBounds} {i n l b : ℕ} {α β : Type} [Fintype α] [Fintype β]
instance [Control S (Condition (Fintype.card α + Fintype.card β)) i] : Control S (Condition (Fintype.card (α ⊕ β))) i :=
  .of_imp2 (T := Condition (Fintype.card α + Fintype.card β)) fun _ h => Fintype.card_sum.trans_le h
instance [Control S (Condition (Fintype.card α * Fintype.card β)) i] : Control S (Condition (Fintype.card (α × β))) i :=
  .of_imp2 (T := Condition (Fintype.card α * Fintype.card β)) fun _ h => (Fintype.card_prod _ _).trans_le h
instance [DecidableEq α] [Control S (Condition (Fintype.card β ^ Fintype.card α)) i] : Control S (Condition (Fintype.card (α → β))) i :=
  .of_imp2 (T := Condition (Fintype.card β ^ Fintype.card α)) fun _ h => Fintype.card_fun.trans_le h
omit [Fintype α] [Fintype β] in
theorem matrix_bounded_of_entry_natAbs {M : Matrix α β ℤ} (h : ∀ i j, (M i j).natAbs ≤ b) : FieldInequalityAt (Condition b) (Condition M) 0 := ⟨fun _ e i j => (h i j).trans e⟩
theorem weight_matrix_bounded {H : Transfer4.WeightedLieData n l} (σ : FiniteGrowthAlgebra.Std H) : FieldInequalityAt (Condition n) (Condition H.wt) 0 := ⟨fun _ e i j => ((FiniteGrowthAlgebra.height_bound3 σ i).2 j).le.trans e⟩
theorem upperBound_of_finite_family {j : ℕ} {α : Type 1} [HasSizeBound2 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, Control S (Condition a) i)
    [h : ∀ a, Control (S.conj2 (Condition a)) (Condition (c a)) j] : ExponentVector S (Nat.add j i) Condition fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (le_ack_iterate2 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (port_index_add2 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem stageChoice {k : ℕ} {β : Type 1} {F : β → KernelTestBounds} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, ScaleAtLeast65536 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : ExponentVector S k F P :=
  .of_dist_le2 o fun R s => (h _ (bigCell_decomposition_of_unit_lead R) (S.mono s (le_ack_iterate2 2 R))).imp fun c h => ⟨(F c).mono h.1 ((iterate_le_shifted_bound j R).trans (monotone_A Le.le le_rfl)), h.2⟩
omit [TenVarPoly] in
theorem weight_inner_sum_le_cube {H : Transfer4.WeightedLieData n l} (σ : FiniteGrowthAlgebra.Std H) (k k') : (∑ a, H.wt a k * H.wt a k').natAbs ≤ n * (n * n) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n * n) fun a _ => (Int.natAbs_mul _ _).trans_le
    (Nat.mul_le_mul ((FiniteGrowthAlgebra.height_bound3 σ a).2 k).le ((FiniteGrowthAlgebra.height_bound3 σ a).2 k').le)).trans_eq (by simp))
end PureShimuraBounds2.QuantitativeReduction
