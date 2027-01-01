import Expanded.Named.Normalization

/-! The abstract's assertion for every normal measure on a cardinal
does not need a separate hypothesis that the cardinal is uncountable. -/
namespace UniversalDet.Expanded.Normalize
noncomputable section
open ZFSet Forcing TA Measure Boundary Search.Code Search.Code.Small
variable {W U : Z} {κ : Ord}

/-- Strict tails are incompatible with countable completeness on
an ordinal contained in ω. The indexed test belongs to the model. -/
theorem uncountable (m : ModelsZF W) (u : OrdNormal W κ.toZFSet U) :
    Ordinal.omega0 < κ := by
  by_contra! small
  have hi := dom u.toIsMeasure
  have event : AE U fun i => ∀ x ∈ omegaZ, x ∈ κ.toZFSet → x ∈ i := by
    apply AE.count m u.toIsMeasure (omega_small m (X := omegaZ) (fun _ h => h))
      (P := fun x i => x ∈ κ.toZFSet → x ∈ i)
    · model
    intro x _
    by_cases h : x ∈ κ.toZFSet
    · exact (AE.of_sep (u.tails _ h)).mono u.toIsMeasure (fun _ _ p _ => p)
    exact AE.of_all u.toIsMeasure (fun _ _ k => (h k).elim)
  obtain ⟨i,h,t⟩ := event.get u.toIsMeasure
  obtain ⟨β,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  exact mem_irrefl _ (t _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_lt_of_le b small)) h)

theorem measurable (m : ModelsZF W) (c : CardinalIn W κ)
    (u : OrdNormal W κ.toZFSet U) : Cutoffs.Measurable W κ :=
  measurable_of_normal m (uncountable m u) c u

theorem measurable_iff_normal (m : ModelsZFC W) (c : CardinalIn W κ) :
    Cutoffs.Measurable W κ ↔ ∃ U, OrdNormal W κ.toZFSet U :=
  ⟨normal m,fun ⟨_,u⟩ => measurable m.1 c u⟩

example (m : ModelsZF W) (u : OrdNormal W κ.toZFSet U) : Ordinal.omega0 < κ :=
  uncountable m u

example (m : ModelsZF W) (c : CardinalIn W κ) (u : OrdNormal W κ.toZFSet U) :
    Ordinal.omega0 < κ ∧ CardinalIn W κ ∧ ∃ V, Cutoffs.FilterOn W κ.toZFSet V ∧
      (∀ i ∈ κ.toZFSet, ({i} : Z) ∉ V) ∧ CompleteBelow W κ.toZFSet V :=
  measurable m c u

example (m : ModelsZFC W) (c : CardinalIn W κ) :
    Cutoffs.Measurable W κ ↔ ∃ V, OrdNormal W κ.toZFSet V :=
  measurable_iff_normal m c

end
end UniversalDet.Expanded.Normalize
