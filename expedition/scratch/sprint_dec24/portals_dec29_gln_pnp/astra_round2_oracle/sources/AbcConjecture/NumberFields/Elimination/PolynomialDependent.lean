import AbcConjecture.NumberFields.Elimination.Algebra

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination

theorem polynomialDependent : PolynomialDependent := by
  intro L σ _ _ v hv
  have h := hv.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end AbcNumberFields.Elimination
