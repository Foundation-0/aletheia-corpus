import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements

namespace AbcNumberFields.DegreeFree

open AbcFoundations

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

variable (p) in
private noncomputable abbrev frobInv : Witt p →+* Witt p :=
  (WittVector.frobeniusEquiv p (JetTheory.Kb p)).symm

variable (p) in
noncomputable def frobTwist (n : ℕ) (τ : R →+* Witt p) : R →+* Witt p :=
  (((WittVector.frobeniusEquiv p (JetTheory.Kb p)).symm : Witt p →+* Witt p) ^ (n - 1)).comp τ

theorem isUnit_frobTwist {n : ℕ} {τ : R →+* Witt p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (frobTwist p n τ x) :=
  h.map (frobInv p ^ (n - 1))

private theorem frobenius_iterate_frobInv_pow (k : ℕ) (z : Witt p) :
    WittVector.frobenius^[k] ((frobInv p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (JetTheory.Kb p)).apply_symm_apply k z

theorem natCast_pow_mul_frobenius_iterate_eq {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* Witt p) (q e : ℕ) (x : R) (y : Witt p)
    (h : (q : Witt p) ^ e * y = WittVector.frobenius^[n - d] (frobTwist p n τ x)) :
    (q : Witt p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, frobTwist,
    RingHom.comp_apply, frobenius_iterate_frobInv_pow] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]

end AbcNumberFields.DegreeFree
