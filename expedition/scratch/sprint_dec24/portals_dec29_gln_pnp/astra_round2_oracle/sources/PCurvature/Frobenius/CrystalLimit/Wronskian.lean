import PCurvature.Basic.GaugeTransformation
import PCurvature.Basic.Operations
import PCurvature.Frobenius.Basic
import Mathlib.Algebra.DualNumber

namespace PCurvatureTheory.Frob.Limit
open Polynomial Matrix
open scoped PowerSeries
variable {R K ι κ : Type} [CommRing R] [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype κ] {p m b : ℕ} (hp : p ≠ 0)

open TrivSqZeroExt DualNumber in
theorem derivative_det {S : Sys R ι} {Y : Matrix ι ι R⟦X⟧} (h : S.Solves Y) :
    (S.q : R⟦X⟧) * PowerSeries.derivative Y.det = (S.A.trace : R[X]) * Y.det := by
  let φ : R⟦X⟧ →+* DualNumber R⟦X⟧ :=
    { toFun f := inl f + inr ((S.q : R⟦X⟧) * PowerSeries.derivative f)
      map_one' := by simp
      map_zero' := by simp
      map_add' _ _ := by ext1 <;> simp [mul_add]
      map_mul' _ _ := by ext1 <;> simp; ring }
  have : φ.mapMatrix Y = (1 + (eps : DualNumber R⟦X⟧) • S.A.map fun a : R[X] => inl (a : R⟦X⟧)) * (inlHom R⟦X⟧ R⟦X⟧).mapMatrix Y := by
    rw [add_mul, one_mul]
    ext i j : 2 <;> simp [φ, mul_apply, fst_sum, snd_sum, Sys.solves_iff.1 h]
  have := congr(snd (det $this))
  rw [det_mul, ← RingHom.map_det, ← RingHom.map_det, det_one_add_smul] at this
  rw [trace, ← coeToPowerSeries.ringHom_apply (φ := ∑ _, _), map_sum]
  simpa [φ, sq, trace, fst_sum] using this

theorem horizontal (f : R →+* K) {T : Sys R ι} {g : Matrix ι ι R⟦X⟧} (h : defect p T T g = 0) :
    g.map (PowerSeries.map f) * (T.map f).fund.map (PowerSeries.expand p hp) = (T.map f).fund * g.map fun a => .C (f a.constantCoeff) := by
  have h : defect p (T.map f) (T.map f) (g.map (PowerSeries.map f)) = 0 := by
    ext1 i j
    simpa [defect, mul_apply, Sys.map, Fund.derivative_map, ← map_expand] using congr(PowerSeries.map f ($h i j))
  generalize T.map f = S at h ⊢
  have : S.Solves (g.map (PowerSeries.map f) * (S.expand p hp).fund) := by
    generalize g.map (PowerSeries.map f) = g at h
    have e := (S.expand p hp).solves_fund
    have A : (S.expand p hp).A.map (fun a : K[X] => (a : K⟦X⟧)) =
        ((p : K⟦X⟧) * .X ^ (p - 1)) • S.A.map fun a => ((expand K p a : K[X]) : K⟦X⟧) := by
      have : ((p : K[X]) : K⟦X⟧) = p := map_natCast coeToPowerSeries.ringHom p
      ext1; simp [Sys.expand, this]
    generalize (S.expand p hp).fund = Z at e
    rw [Sys.Solves, A] at e
    rw [Sys.Solves, ← (S.expand p hp).isUnit_coe_q.smul_left_cancel, Fund.deriv_mul]
    have h := congr($h * Z)
    have e := congr(g * $e)
    simp only [defect, Sys.expand, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.zero_mul] at h e ⊢
    ext1 i j
    have h := congr($h i j)
    have e := congr($e i j)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h e ⊢
    linear_combination h + S.q * e
  rw [← S.fund_expand p hp, this.eq_fund_mul, Matrix.map_mul, Sys.constantCoeff_fund, mul_one]
  rfl

theorem det_pow {f : R →+* K} (hf : Function.Injective f) {T : Framed R ι κ m b} {g : Matrix ι ι R⟦X⟧}
    (h : g.map (PowerSeries.map f) * (T.toSys.map f).fund.map (PowerSeries.expand p hp) =
      (T.toSys.map f).fund * g.map fun a => .C (f a.constantCoeff)) :
    ∃ (u v : R[X]) (n : ℕ), u * v ∣ T.q ^ n ∧
      g.det ^ m * (v * expand R p u : R[X]) = (C g.det.constantCoeff ^ m * (u * expand R p v) : R[X]) := by
  obtain ⟨u, v, n, d, w⟩ := T.wronskian
  refine ⟨u, v, n, d, PowerSeries.map_injective f hf ?_⟩
  set S := T.toSys.map f
  let U : K⟦X⟧ := u.map f
  let V : K⟦X⟧ := v.map f
  have unit : IsUnit (U * V) := isUnit_of_dvd_unit
    (by simpa [U, V, S, Sys.map] using map_dvd coeToPowerSeries.ringHom (Polynomial.map_dvd f d)) (S.isUnit_coe_q.pow n)
  have w : m * (S.A.trace : K[X]) * U * V = S.q * (PowerSeries.derivative U * V - U * PowerSeries.derivative V) := by
    have : ((m : R[X]) : R⟦X⟧) = m := map_natCast coeToPowerSeries.ringHom m
    have t : S.A.trace = T.A.trace.map f := by simp [S, Sys.map, trace, Polynomial.map_sum]
    rw [t]
    simpa [U, V, S, Sys.map, Fund.derivative_map, PowerSeries.derivative_coe, this] using congr(PowerSeries.map f (($w : R[X]) : R⟦X⟧))
  obtain ⟨c, hc⟩ := Tameness.exists_const (b := S.fund.det ^ m * V) (left_ne_zero_of_mul unit.ne_zero) <| by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero T.m_pos.ne'
    refine S.isUnit_coe_q.mul_left_cancel ?_
    have e := derivative_det S.solves_fund
    clear_value S
    simp only [hk, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at w ⊢
    linear_combination S.fund.det ^ (k + 1) * w + ((k + 1 : ℕ) * S.fund.det ^ k * U * V) * e
  have c0 : (PowerSeries.C c : K⟦X⟧) ≠ 0 := right_ne_zero_of_mul <| hc ▸
    mul_ne_zero (pow_ne_zero _ ((isUnit_iff_isUnit_det _).1 S.isUnit_fund).ne_zero) (right_ne_zero_of_mul unit.ne_zero)
  have e : g.det.map f * S.fund.det.expand p hp = S.fund.det * (PowerSeries.C.comp (f.comp PowerSeries.constantCoeff)) g.det := by
    rw [RingHom.map_det, RingHom.map_det, AlgHom.map_det, ← det_mul, ← det_mul]
    exact congr(det $h)
  have hc' := congr(PowerSeries.expand p hp $hc)
  have e := congr($e ^ m)
  refine mul_left_cancel₀ c0 ?_
  simp only [U, V, map_mul, map_pow, mul_pow, Polynomial.coe_mul, Polynomial.coe_pow, coe_C, Fund.coe_expand p hp, PowerSeries.map_expand,
    PowerSeries.map_C, PowerSeries.expand_C, polynomial_map_coe, RingHom.comp_apply] at hc hc' e ⊢
  generalize PowerSeries.map f (v : R⟦X⟧) = V at *
  linear_combination V * V.expand p hp * e - g.det.map f ^ m * V * hc' + .C (f g.det.constantCoeff) ^ m * V.expand p hp * hc

end PCurvatureTheory.Frob.Limit
