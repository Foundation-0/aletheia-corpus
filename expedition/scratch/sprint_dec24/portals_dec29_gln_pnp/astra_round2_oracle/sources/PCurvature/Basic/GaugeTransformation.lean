import PCurvature.Basic.BaseChange
import PCurvature.Basic.Tame.LaurentCriterion

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix
open scoped PowerSeries
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {S T : Sys K ι} {G : Matrix ι ι K[X]} {d : K[X]}

namespace Tameness

theorem exists_const {a b : K⟦X⟧} (ha : a ≠ 0) (h : a * PowerSeries.derivative b = PowerSeries.derivative a * b) :
    ∃ c, b = a * PowerSeries.C c := by
  have key {a c : K⟦X⟧} (ha : a ≠ 0) (h : a * PowerSeries.derivative (a * c) = PowerSeries.derivative a * (a * c)) : ∃ k, c = PowerSeries.C k := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    have h1 : a ^ 2 * PowerSeries.derivative c = 0 := by linear_combination h
    exact ⟨PowerSeries.constantCoeff c, PowerSeries.derivative.ext (by simpa [ha] using h1) (by simp)⟩
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := ValuationRing.dvd_total a b
  · exact (key ha h).imp fun k h => by rw [h]
  · obtain ⟨k, rfl⟩ := key (c := c) (left_ne_zero_of_mul ha) (by linear_combination -h)
    exact ⟨k⁻¹, by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (by rintro rfl; simp at ha), map_one, mul_one]⟩

theorem map_coe_mul (P Q : Matrix ι ι K[X]) :
    (P * Q).map (fun a : K[X] => (a : K⟦X⟧)) = P.map (fun a : K[X] => (a : K⟦X⟧)) * Q.map (fun a : K[X] => (a : K⟦X⟧)) :=
  Matrix.map_mul (f := coeToPowerSeries.ringHom)

theorem mul_mem_span (S : Sys K ι) (P : Matrix ι ι K[X]) (c : Matrix ι ι K) (i j : ι) :
    (P.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund * c.map (PowerSeries.C (R := K))) i j ∈ S.span := by
  refine S.mem_span.2 ⟨.of fun k l => P i k * C (c l j), ?_⟩
  rw [Finset.sum_comm]
  simp [mul_apply, Finset.sum_mul, mul_right_comm]

end Tameness

namespace Sys
open Tameness

def Gauge (S T : Sys K ι) (G : Matrix ι ι K[X]) (d : K[X]) : Prop :=
  G.det ≠ 0 ∧ d ≠ 0 ∧ T.q • (S.q • (d • G.map derivative - derivative d • G) + d • (G * S.A)) = (S.q * d) • (T.A * G)

theorem Gauge.map_eq {B : Type*} [CommRing B] (h : Gauge S T G d) (f : K[X] →+* B) :
    f T.q • (f S.q • (f d • (G.map derivative).map f - f (derivative d) • G.map f) + f d • (G.map f * S.A.map f)) =
      (f S.q * f d) • (T.A.map f * G.map f) := by
  ext i j
  simpa [mul_apply] using congrArg f (congrFun₂ h.2.2 i j)

theorem Gauge.exists_fund (h : Gauge S T G d) : ∃ c : Matrix ι ι K, IsUnit c ∧
    (d : K⟦X⟧) • (T.fund * c.map (PowerSeries.C (R := K))) = G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund := by
  obtain ⟨W, hW⟩ : T.fund ∣ G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund := T.isUnit_fund.dvd
  have key : (d : K⟦X⟧) • W.map (PowerSeries.derivative (R := K)) = PowerSeries.derivative (d : K⟦X⟧) • W := by
    refine T.isUnit_fund.mul_left_cancel ((S.isUnit_coe_q.mul T.isUnit_coe_q).smul_left_cancel.1 ?_)
    have h0 : (G.map derivative).map (fun a : K[X] => (a : K⟦X⟧)) = (G.map fun a : K[X] => (a : K⟦X⟧)).map (PowerSeries.derivative (R := K)) :=
      Matrix.ext fun i j => (PowerSeries.derivative_coe _).symm
    have h1 := congrArg (· * S.fund) (h.map_eq coeToPowerSeries.ringHom)
    have h2 := congrArg (G.map (fun a : K[X] => (a : K⟦X⟧)) * ·) S.solves_fund
    have h3 := congrArg (· * W) T.solves_fund
    have h4 := congrArg (·.map (PowerSeries.derivative (R := K))) hW
    simp only [Fund.deriv_mul] at h4
    simp only [show ⇑(coeToPowerSeries.ringHom (R := K)) = fun a : K[X] => (a : K⟦X⟧) from rfl, h0, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, ← hW, PowerSeries.derivative_coe] at h1 h2 h3 ⊢
    refine Matrix.ext fun i j => ?_
    simp only [← Matrix.ext_iff, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
    linear_combination h1 i j + (T.q * d : K⟦X⟧) * h2 i j - (S.q * d : K⟦X⟧) * h3 i j - (S.q * T.q * d : K⟦X⟧) * h4 i j
  choose c hc using fun i j => exists_const (b := W i j) (Polynomial.coe_eq_zero_iff.not.2 h.2.1) (congrFun₂ key i j)
  obtain rfl : W = (d : K⟦X⟧) • (Matrix.of c).map (PowerSeries.C (R := K)) := Matrix.ext hc
  refine ⟨.of c, (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun h0 => ?_), by rw [hW, Matrix.mul_smul]⟩
  have h1 : (G.map fun a : K[X] => (a : K⟦X⟧)).det = (G.det : K[X]) := ((coeToPowerSeries.ringHom (R := K)).map_det G).symm
  have h2 : ((Matrix.of c).map (PowerSeries.C (R := K))).det = PowerSeries.C (Matrix.of c).det := (RingHom.map_det _ _).symm
  simpa [h1, h2, h0, h.1, ((isUnit_iff_isUnit_det _).1 S.isUnit_fund).ne_zero] using congrArg det hW

theorem Gauge.exists_fund' (h : Gauge S T G d) : ∃ c : Matrix ι ι K, IsUnit c ∧
    (d : K⟦X⟧) • T.fund = G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund * c.map (PowerSeries.C (R := K)) := by
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h.exists_fund
  exact ⟨_, c⁻¹.isUnit, by rw [← hc, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.map_mul, c.mul_inv]; simp⟩

theorem Gauge.within (h : Gauge S T G d) : T.Within S ∧ S.Within T := by
  constructor
  · obtain ⟨c, -, hc⟩ := h.exists_fund'
    exact ⟨d, h.2.1, fun i j => by simpa [Fund.poly_smul, ← hc] using Tameness.mul_mem_span S G c i j⟩
  · obtain ⟨c, -, hc⟩ := h.exists_fund
    refine ⟨G.det, h.1, fun i j => ?_⟩
    have h1 := T.coe_mul_mem_span d (Tameness.mul_mem_span T G.adjugate c i j)
    rw [← smul_eq_mul, ← Matrix.smul_apply, Matrix.mul_assoc, ← Matrix.mul_smul, hc, ← Matrix.mul_assoc, ← map_coe_mul, adjugate_mul,
      smul_one_eq_diagonal, diagonal_map (by simp), diagonal_mul] at h1
    rwa [Fund.poly_smul]

theorem Gauge.irred (h : Gauge S T G d) (hS : S.Irred) : T.Irred := by
  obtain ⟨c, hu, hc⟩ := h.exists_fund'
  have tr (P : Matrix ι ι K[X]) (Y : Matrix ι ι K⟦X⟧) :
      ∑ i, ∑ j, (P i j : K⟦X⟧) * Y i j = (Pᵀ.map (fun a : K[X] => (a : K⟦X⟧)) * Y).trace := Finset.sum_comm
  intro P hP
  have h1 : (c.map C * (Pᵀ * G))ᵀ = 0 := hS _ (by
    have h2 : (c.map C).map (fun a : K[X] => (a : K⟦X⟧)) = c.map (PowerSeries.C (R := K)) := Matrix.ext fun _ _ => coe_C _
    rw [tr, transpose_transpose, map_coe_mul, map_coe_mul, h2, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc (Pᵀ.map _), Matrix.mul_assoc,
      ← hc, Matrix.mul_smul, trace_smul, ← tr, hP, smul_zero])
  have h2 : Pᵀ * G = 0 := (hu.map (C : K →+* K[X]).mapMatrix).mul_right_eq_zero.1 (transpose_eq_zero.1 h1)
  refine Matrix.ext fun i j => ?_
  simpa [Matrix.mul_assoc, mul_adjugate, h.1] using congrArg (fun M => (M * G.adjugate) j i) h2

theorem Gauge.tame (h : Gauge S T G d) (hS : S.Tame) (hT : T.q.Splits) : T.Tame := by
  refine tame_of_loc hT fun x hx => (loc_of_tame hS x).gauge (P := (aeval x d)⁻¹ • G.map (aeval x)) ?_ ?_
  · have h1 : (G.map (aeval x)).det = aeval x G.det := ((aeval (R := K) x).toRingHom.map_det G).symm
    simp [h1, hx _ h.1, hx _ h.2.1]
  · have := hx _ h.2.1
    have := hx _ S.q_ne_zero
    have := hx _ T.q_ne_zero
    ext i j
    have h1 := congrFun₂ (h.map_eq (aeval x).toRingHom) i j
    simp only [pull, Matrix.smul_mul, Matrix.mul_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, map_apply, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_inv, Derivation.map_aeval] at h1 ⊢
    field_simp
    linear_combination θ x * h1

end Sys
end PCurvatureTheory
