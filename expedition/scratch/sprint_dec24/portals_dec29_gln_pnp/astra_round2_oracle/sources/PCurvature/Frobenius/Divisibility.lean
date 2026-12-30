import PCurvature.Frobenius.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

noncomputable section
namespace PCurvatureTheory.Frob
open Polynomial
open scoped PowerSeries
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

theorem C_dvd_series {c : O} {f : O⟦X⟧} : .C c ∣ f ↔ ∀ n, c ∣ f.coeff n :=
  ⟨fun ⟨g, e⟩ n => by simp [e], fun h => ⟨.mk fun n => (h n).choose, by ext n; simpa using (h n).choose_spec⟩⟩

theorem pow_dvd_series {j : ℕ} {f : O⟦X⟧} : (p : O⟦X⟧) ^ j ∣ f ↔ ∀ n, (p : O) ^ j ∣ f.coeff n := by simp [← C_dvd_series]
theorem natCast_dvd_series {f : O⟦X⟧} : (p : O⟦X⟧) ∣ f ↔ ∀ n, (p : O) ∣ f.coeff n := by simp [← C_dvd_series]
theorem pow_dvd_poly {j : ℕ} {f : O[X]} : (p : O[X]) ^ j ∣ f ↔ ∀ n, (p : O) ^ j ∣ f.coeff n := by simp [← C_dvd_iff_dvd_coeff]
theorem natCast_dvd_poly {f : O[X]} : (p : O[X]) ∣ f ↔ ∀ n, (p : O) ∣ f.coeff n := by simp [← C_dvd_iff_dvd_coeff]

namespace Adic
variable (h : Adic O p)
include h

theorem prime_cast : Prime (p : O) := by
  have := h.domain; have := h.dvr; exact h.irreducible.prime

theorem isUnit_iff {x : O} : IsUnit x ↔ ¬(p : O) ∣ x := by
  have := h.domain; have := h.dvr
  rw [← Ideal.mem_span_singleton, ← h.irreducible.maximalIdeal_eq]; simp

theorem isUnit_natCast {n : ℕ} (d : ¬p ∣ n) : IsUnit (n : O) :=
  h.isUnit_iff.2 fun e => h.irreducible.not_isUnit ((h.prime.coprime_iff_not_dvd.2 d).cast.isUnit_of_dvd e)

theorem map_eq_zero [CharP k p] (π : O →+* k) {x : O} : π x = 0 ↔ (p : O) ∣ x :=
  ⟨fun e => by_contra fun d => ((h.isUnit_iff.2 d).map π).ne_zero e, fun ⟨y, e⟩ => by simp [e]⟩

theorem series_map_eq_zero [CharP k p] (π : O →+* k) {f : O⟦X⟧} : f.map π = 0 ↔ (p : O⟦X⟧) ∣ f := by
  simp [PowerSeries.ext_iff, natCast_dvd_series, h.map_eq_zero]

theorem poly_map_eq_zero [CharP k p] (π : O →+* k) {f : O[X]} : f.map π = 0 ↔ (p : O[X]) ∣ f := by
  simp [Polynomial.ext_iff, natCast_dvd_poly, h.map_eq_zero]

theorem exists_residue : ∃ (k : Type) (_ : Field k) (_ : CharP k p), Nonempty (O →+* k) := by
  have := h.domain; have := h.dvr
  refine ⟨IsLocalRing.ResidueField O, inferInstance, (CharP.charP_iff_prime_eq_zero h.prime).2 ?_, ⟨IsLocalRing.residue O⟩⟩
  rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff]; exact h.irreducible.not_isUnit

theorem prime_poly : Prime (p : O[X]) := by simpa using prime_C_iff.2 h.prime_cast

theorem prime_series : Prime (p : O⟦X⟧) := by
  obtain ⟨k, _, _, ⟨π⟩⟩ := h.exists_residue
  refine ⟨fun e => h.irreducible.ne_zero (by simpa using congr(PowerSeries.constantCoeff $e)),
    fun u => h.irreducible.not_isUnit (by simpa using u.map PowerSeries.constantCoeff), fun a b => ?_⟩
  simp [← h.series_map_eq_zero π]

theorem associated {n : ℕ} (hn : n ≠ 0) : Associated ((p : O) ^ padicValNat p n) n := by
  refine ⟨(h.isUnit_natCast (Nat.not_dvd_ordCompl h.prime hn)).unit, ?_⟩
  rw [IsUnit.unit_spec, ← Nat.factorization_def _ h.prime, ← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]

theorem factorial_dvd (n : ℕ) : (n.factorial : O) ∣ (p : O) ^ (n / (p - 1)) := by
  have := Fact.mk h.prime
  refine (h.associated n.factorial_ne_zero).symm.dvd.trans (pow_dvd_pow _ ((Nat.le_div_iff_mul_le (by have := h.prime.two_le; omega)).2 ?_))
  rw [mul_comm, sub_one_mul_padicValNat_factorial]; omega

end Adic
end PCurvatureTheory.Frob
