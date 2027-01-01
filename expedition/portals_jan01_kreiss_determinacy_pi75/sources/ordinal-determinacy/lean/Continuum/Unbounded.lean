import Continuum.HighLift
namespace CanonicalContinuum.High
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {B M N V P R G D I X Y H L F W A S T K p q r x y z i : Z}
variable {δ α β κ η ζ : UniversalDet.Ord} {j : Z → Z}
local notation "K₀" => κ.toZFSet
theorem above_order (b : Base M P R) (large : UnboundedExtendibles M)
    (a : α.toZFSet ∈ M) : ∃ κ > α, P.rank < κ ∧ R.rank < κ ∧ ExtendibleIn M κ := by
  have u := b.model.rankOrdinal b.order.conditions
  have v := b.model.rankOrdinal b.order.order
  have w {μ ν : UniversalDet.Ord} (x : μ.toZFSet ∈ M) (y : ν.toZFSet ∈ M) :
      (max μ ν).toZFSet ∈ M := by
    rcases le_total μ ν with i|i
    · rwa [max_eq_right i]
    rwa [max_eq_left i]
  obtain ⟨κ,h,k⟩ := large _ (w a (w u v))
  obtain ⟨l,f⟩ := max_lt_iff.mp h
  exact ⟨κ,l,(max_lt_iff.mp f).1,(max_lt_iff.mp f).2,k⟩

theorem unbounded (b : Base M P R) (g : Generic M P R G) (large : UnboundedExtendibles M) :
    UnboundedExtendibles (extension M G) := by
  intro α a
  obtain ⟨κ,h,p,r,d⟩ := above_order b large (Successor.old_ordinal b a)
  exact ⟨κ,h,preserved b g large d p r⟩

theorem select (b : Base M P R) (g : Generic M P R G) (large : UnboundedExtendibles M)
    (a : β.toZFSet ∈ M) :
    ∃ κ, β + Ordinal.omega0 < κ ∧ P.rank < κ ∧ R.rank < κ ∧
      ExtendibleIn M κ ∧ ExtendibleIn (extension M G) κ := by
  obtain ⟨α,l,v⟩ := large _ a
  obtain ⟨κ,h,p,r,d⟩ := above_order b large v.2.1.1
  exact ⟨κ,(Definition.least_limit l (v.2.1.limit b.model v.1.le)).trans_lt h,
    p,r,d,preserved b g large d p r⟩
end
end CanonicalContinuum.High
