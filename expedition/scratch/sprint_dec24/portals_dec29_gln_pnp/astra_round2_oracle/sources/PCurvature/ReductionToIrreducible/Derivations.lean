import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.ValuationRing

noncomputable section

namespace PCurvatureTheory.Reduce
open Polynomial
open scoped PowerSeries

def Leibniz {R : Type*} [CommRing R] (D : R →+ R) : Prop := ∀ a b, D (a * b) = a * D b + b * D a

section
variable {R F Ω : Type} [CommRing R]

theorem Leibniz.etale [CommRing F] [Algebra R F] [Algebra.FormallyEtale R F] {d : R →+ R} (hd : Leibniz d) :
    ∃ D : F →+ F, Leibniz D ∧ ∀ a, D (algebraMap R F a) = algebraMap R F (d a) := by
  let e : Derivation ℤ R F := .mk' ((algebraMap R F).toAddMonoidHom.comp d).toIntLinearMap fun a b => by simp [hd a b, Algebra.smul_def]
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale ℤ R F
  let D := (h.lift e.liftKaehlerDifferential).compDer (KaehlerDifferential.D ℤ F)
  refine ⟨D.toLinearMap.toAddMonoidHom, D.leibniz, fun a => ?_⟩
  have := h.lift_eq e.liftKaehlerDifferential (KaehlerDifferential.D ℤ R a)
  rwa [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D] at this

variable [IsDomain R] [CharZero R] [Field F] [Field Ω] [Algebra R F] [FaithfulSMul R F] [Algebra.IsAlgebraic R F]

variable (F) in
theorem Leibniz.extend {d : R →+ R} (hd : Leibniz d) :
    ∃ D : F →+ F, Leibniz D ∧ ∀ a, D (algebraMap R F a) = algebraMap R F (d a) := by
  let _ := FractionRing.liftAlgebra R F
  have : CharZero (FractionRing R) := IsFractionRing.charZero_of_isFractionRing R
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing R) (nonZeroDivisors R)
  have : Algebra.IsAlgebraic (FractionRing R) F := .extendScalars (IsFractionRing.injective R _)
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing R) F
  obtain ⟨e, he, h⟩ := hd.etale (F := FractionRing R)
  obtain ⟨D, hD, h'⟩ := he.etale (F := F)
  exact ⟨D, hD, fun a => by simp only [IsScalarTower.algebraMap_apply R (FractionRing R) F, h, h']⟩

theorem Leibniz.unique {D : F →+ F} {E : Ω →+ Ω} (hD : Leibniz D) (hE : Leibniz E) (φ : F →+* Ω)
    (h : ∀ a, E (φ (algebraMap R F a)) = φ (D (algebraMap R F a))) (z : F) : E (φ z) = φ (D z) := by
  have key (p : R[X]) : E (φ (aeval z p)) - φ (D (aeval z p)) = φ (aeval z (derivative p)) * (E (φ z) - φ (D z)) := by
    induction p using Polynomial.induction_on with
    | C a => simp [h]
    | add p q hp hq => simp only [map_add]; linear_combination hp + hq
    | monomial n a hp =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * X ^ n = p at hp
      simp only [derivative_mul, derivative_X, map_add, map_mul, aeval_X, mul_one, hD _ _, hE _ _]
      linear_combination φ z * hp
  obtain ⟨p, ⟨h0, hp⟩, hm⟩ := degree_lt_wf.has_min {p : R[X] | p ≠ 0 ∧ aeval z p = 0} (Algebra.IsAlgebraic.isAlgebraic z)
  have hn := natDegree_pos_of_aeval_root h0 hp fun a => (FaithfulSMul.algebraMap_eq_zero_iff R F).1
  have : aeval z (derivative p) ≠ 0 := fun h => hm _ ⟨by simpa using hn.ne', h⟩ (degree_derivative_lt h0)
  simpa [hp, this, sub_eq_zero] using key p

end

variable {L : Type} [Field L] [CharZero L]

variable (L) in
theorem exists_closure : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L⟦X⟧ Ω) (_ : FaithfulSMul L⟦X⟧ Ω) (_ : Algebra.IsAlgebraic L⟦X⟧ Ω)
    (D : Ω →+ Ω), Leibniz D ∧ ∀ y, D (algebraMap L⟦X⟧ Ω y) = algebraMap L⟦X⟧ Ω (PowerSeries.derivative y) := by
  have : CharZero L⟦X⟧ := (PowerSeries.constantCoeff (R := L)).charZero
  have := IsLocalization.isAlgebraic (FractionRing L⟦X⟧) (nonZeroDivisors L⟦X⟧)
  have h := Algebra.IsAlgebraic.trans L⟦X⟧ (FractionRing L⟦X⟧) (AlgebraicClosure (FractionRing L⟦X⟧))
  have h' := FaithfulSMul.trans L⟦X⟧ (FractionRing L⟦X⟧) (AlgebraicClosure (FractionRing L⟦X⟧))
  exact ⟨AlgebraicClosure (FractionRing L⟦X⟧), _, inferInstance, _, h', h,
    Leibniz.extend _ (d := (PowerSeries.derivative (R := L)).toLinearMap.toAddMonoidHom) (PowerSeries.derivative (R := L)).leibniz⟩

theorem proportional {f g : L⟦X⟧} (hf : f ≠ 0) (h : f * PowerSeries.derivative g = PowerSeries.derivative f * g) : ∃ c, g = f * PowerSeries.C c := by
  have key {f u : L⟦X⟧} (hf : f ≠ 0) (h : f * PowerSeries.derivative (f * u) = PowerSeries.derivative f * (f * u)) : ∃ c, u = PowerSeries.C c := by
    refine ⟨PowerSeries.constantCoeff u, PowerSeries.derivative.ext (mul_left_cancel₀ (mul_ne_zero hf hf) ?_) (by simp)⟩
    simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C] at h ⊢
    linear_combination h
  obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := ValuationRing.dvd_total f g
  · exact (key hf h).imp fun c hc => by rw [hc]
  · obtain ⟨c, rfl⟩ := key (u := u) (left_ne_zero_of_mul hf) (by linear_combination -h)
    exact ⟨c⁻¹, by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (by rintro rfl; simp at hf), map_one, mul_one]⟩

theorem Leibniz.constant {Ω : Type} [Field Ω] [Algebra L⟦X⟧ Ω] [FaithfulSMul L⟦X⟧ Ω] {D : Ω →+ Ω} (hD : Leibniz D)
    (h : ∀ y, D (algebraMap L⟦X⟧ Ω y) = algebraMap L⟦X⟧ Ω (PowerSeries.derivative y)) {z : Ω} (hz : IsAlgebraic L⟦X⟧ z) (h0 : D z = 0) :
    ∃ p : L[X], p ≠ 0 ∧ aeval z (p.map (PowerSeries.C (R := L))) = 0 := by
  have key (p : L⟦X⟧[X]) : ∃ p' : L⟦X⟧[X], (∀ n, p'.coeff n = PowerSeries.derivative (p.coeff n)) ∧ aeval z p' = D (aeval z p) := by
    induction p using Polynomial.induction_on with
    | C a => exact ⟨C (PowerSeries.derivative a), fun n => by cases n <;> simp, by simp [h]⟩
    | add p q hp hq =>
      obtain ⟨p', a, b⟩ := hp
      obtain ⟨q', c, d⟩ := hq
      exact ⟨p' + q', by simp [a, c], by simp [b, d]⟩
    | monomial n a hp =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * X ^ n = p at hp
      obtain ⟨p', a, b⟩ := hp
      exact ⟨p' * X, fun n => by cases n <;> simp [a], by simp [hD _ _, h0, b, mul_comm z]⟩
  obtain ⟨p, ⟨hp0, hp⟩, hm⟩ := degree_lt_wf.has_min {p : L⟦X⟧[X] | p ≠ 0 ∧ aeval z p = 0} hz
  obtain ⟨p', a, b⟩ := key p
  have : C p.leadingCoeff * p' - C (PowerSeries.derivative p.leadingCoeff) * p = 0 := by
    refine by_contra fun hn => hm _ ⟨hn, by simp [b, hp]⟩ ?_
    rw [degree_eq_natDegree hp0, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, a]
    obtain rfl | hm := hm.eq_or_lt
    · rw [coeff_natDegree, mul_comm, sub_self]
    · simp [coeff_eq_zero_of_natDegree_lt hm]
  have hl := leadingCoeff_ne_zero.2 hp0
  have (n : ℕ) := proportional (g := p.coeff n) hl (by simpa [a, sub_eq_zero] using congrArg (coeff · n) this)
  choose c hc using this
  obtain ⟨q, hq⟩ : ∃ q : L[X], C p.leadingCoeff * q.map (PowerSeries.C (R := L)) = p :=
    ⟨∑ n ∈ p.support, monomial n (c n), by simp only [Polynomial.map_sum, map_monomial, Finset.mul_sum, C_mul_monomial, ← hc, ← as_sum_support]⟩
  rw [← hq] at hp hp0
  exact ⟨q, by rintro rfl; simp at hp0, by simpa [hl] using hp⟩

end PCurvatureTheory.Reduce
