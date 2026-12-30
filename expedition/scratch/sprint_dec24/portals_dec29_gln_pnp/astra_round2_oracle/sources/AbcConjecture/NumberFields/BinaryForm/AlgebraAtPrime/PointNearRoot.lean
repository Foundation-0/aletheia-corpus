module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace PointSplit

theorem formWitt_eq (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (uni p (depOne r m) K Letter.denom - WittVector.map C (θ v) * uni p (depOne r m) K Letter.numer) *
        coLinearWitt p K r m g₀ θ v := by
  simp only [formWitt, coLinearWitt, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, pointAB,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end PointSplit

theorem pointSplit : PointSplit := by
  intro p _ K _ r m q g₀ θ v w h
  rw [PointSplit.formWitt_eq, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  congr 1
  ring

end AbcNumberFields.BinaryForm.AlgebraAtPrime
