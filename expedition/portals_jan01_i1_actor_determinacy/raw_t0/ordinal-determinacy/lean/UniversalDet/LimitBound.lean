import UniversalDet.LimitFormula

/-!
# Exterior bounds for existential witnesses

Under an inaccessible height, close one ordinal under witness selection
in fewer than that many structures. Saturation, definability of the
structures, and satisfaction of any axioms by them are unnecessary.
-/

namespace UniversalDet.Limit
noncomputable section
open ZFSet Cardinal Comparison.Hull
open scoped Cardinal

variable {Ω : Cardinal.{0}} (hΩ : Ω.IsInaccessible) {β a : Ord}
include hΩ

theorem rank_small (hβ : β < Ω.ord) :
    #(vonNeumann β) < Cardinal.lift.{1} Ω := by
  rw [cardinalMk_coe_sort, card_vonNeumann, lift_lt]
  exact (preBeth_lt_preBeth.mpr hβ).trans_eq hΩ.preBeth_ord

theorem tuples_small (hβ : β < Ω.ord) (n : ℕ) :
    #(Fin n → vonNeumann β) < Cardinal.lift.{1} Ω := by
  rw [mk_arrow, lift_mk_fin, lift_uzero]
  apply power_nat_le_max.trans_lt
  exact max_lt (rank_small hΩ hβ) (by simpa using Cardinal.lift_lt.{0,1}.mpr hΩ.aleph0_lt)

theorem stages_small (ha : a < Ω.ord) :
    #(Set.Iio (a + 1)) < Cardinal.lift.{1} Ω := by
  rw [Ordinal.cardinalMk_Iio, lift_lt, ← Cardinal.lt_ord]
  exact (isSuccLimit_ord hΩ.aleph0_lt.le).succ_lt ha

theorem countable_small {ι : Type 1} [Countable ι] :
    #ι < Cardinal.lift.{1} Ω :=
  mk_le_aleph0.trans_lt (by simpa using Cardinal.lift_lt.{0,1}.mpr hΩ.aleph0_lt)

theorem sup_small {ι : Type 1} (hi : #ι < Cardinal.lift.{1} Ω)
    {f : ι → Ord} (hf : ∀ i, f i < Ω.ord) : (⨆ i, f i + 1) < Ω.ord := by
  apply Ordinal.lift_iSup_add_one_lt_of_lt_cof _ hf
  rwa [lift_uzero, ← Ordinal.lift_cof, hΩ.isRegular.cof_ord]

theorem countable_sup_small {ι : Type} [Countable ι]
    {f : ι → Ord} (hf : ∀ i, f i < Ω.ord) : (⨆ i, f i + 1) < Ω.ord :=
  Ordinal.iSup_add_one_lt_of_lt_cof
    (mk_le_aleph0.trans_lt (hΩ.aleph0_lt.trans_le hΩ.le_cof_ord)) hf

theorem pick_small {W : Z} (hW : W ⊆ vonNeumann Ω.ord) {α : Type}
    (S : Z → Prop) (p : Form (Option α)) (v : α → Z) :
    (pick W S p v).rank < Ω.ord := by
  by_cases h : ∃ x ∈ W, p.sat W S (bindVar x v)
  · exact mem_vonNeumann.mp (hW (pick_spec h).1)
  · rw [pick, dite_eq_right h, rank_empty]
    exact Cardinal.ord_pos.mpr hΩ.pos

/-- The bound for every tuple and formula in one fixed domain. -/
theorem witnesses_bound {W : Z} (hW : W ⊆ vonNeumann Ω.ord)
    (S : Z → Prop) (hβ : β < Ω.ord) :
    ∃ γ < Ω.ord, ∀ (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → Z),
      InModel (vonNeumann β) v → (pick W S p v).rank < γ := by
  let val (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → vonNeumann β) :=
    (pick W S p (fun i => (v i).val)).rank
  let clause (n : ℕ) (p : Form (Option (Fin n))) := ⨆ v, val n p v + 1
  let arity (n : ℕ) := ⨆ p, clause n p + 1
  refine ⟨_, countable_sup_small hΩ (f := arity) ?_, ?_⟩
  · intro n
    let := formula_countable (Option (Fin n))
    exact sup_small hΩ (countable_small hΩ) (f := clause n) fun p =>
      sup_small hΩ (tuples_small hΩ hβ n) (f := val n p) fun _ => pick_small hΩ hW _ _ _
  · intro n p v hv
    let := formula_countable (Option (Fin n))
    let w : Fin n → vonNeumann β := fun i => ⟨v i, hv i⟩
    exact (Ordinal.lt_iSup_add_one (val n p) w).trans
      ((Ordinal.lt_iSup_add_one (clause n) p).trans (Ordinal.lt_iSup_add_one arity n))

/-- One bound for all the indicated structures at once. -/
theorem simultaneous_bound {D : Ord → Z} (ha : a < Ω.ord)
    (small : ∀ t ≤ a, D t ⊆ vonNeumann Ω.ord) (S : Ord → Z → Prop) (hβ : β < Ω.ord) :
    ∃ γ < Ω.ord, ∀ t ≤ a, ∀ (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → Z),
      InModel (vonNeumann β) v → (pick (D t) (S t) p v).rank < γ := by
  have aux (i : Set.Iio (a+1)) :=
    witnesses_bound hΩ (small _ (Order.lt_succ_iff.mp i.property)) (S i.val) hβ
  let f (i : Set.Iio (a+1)) := (aux i).choose
  refine ⟨_, sup_small hΩ (stages_small hΩ ha) (f := f) (fun i => (aux i).choose_spec.1), ?_⟩
  intro t ht n p v hv
  let i : Set.Iio (a+1) := ⟨t, Order.lt_succ_iff.mpr ht⟩
  exact ((aux i).choose_spec.2 n p v hv).trans (Ordinal.lt_iSup_add_one f i)

end
end UniversalDet.Limit
