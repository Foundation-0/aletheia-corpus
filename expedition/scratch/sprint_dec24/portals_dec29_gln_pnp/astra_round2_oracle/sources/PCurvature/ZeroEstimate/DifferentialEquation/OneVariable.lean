import PCurvature.ZeroEstimate.Basic
import PCurvature.Basic.FundamentalMatrix
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section

namespace PCurvatureTheory.Zero.Filling

open Polynomial
open scoped PowerSeries

variable {κ K ι : Type*} [Field κ] [Field K] [Algebra κ K] [Fintype ι] [DecidableEq ι]

def theta (q : K[X]) : Module.End K K⟦X⟧ := LinearMap.mulLeft K (q : K⟦X⟧) ∘ₗ (PowerSeries.derivative (R := K)).toLinearMap

theorem theta_succ (q : K[X]) (i : ℕ) (y : K⟦X⟧) : (theta q ^ (i + 1)) y = q * PowerSeries.derivative ((theta q ^ i) y) := by
  rw [pow_succ']
  rfl

theorem dvd_theta (q : K[X]) {i v : ℕ} {y : K⟦X⟧} (h : PowerSeries.X ^ (v + i) ∣ y) : PowerSeries.X ^ v ∣ (theta q ^ i) y := by
  induction i generalizing v with
  | zero => exact h
  | succ i ih =>
    have := PowerSeries.X_pow_dvd_iff.1 (ih (v := v + 1) (by rwa [add_right_comm]))
    rw [theta_succ]
    exact .mul_left (PowerSeries.X_pow_dvd_iff.2 fun n hn => by simp [PowerSeries.coeff_derivative, this (n + 1) (by omega)]) _

theorem theta_coe (q f : κ[X]) (i : ℕ) :
    (((q * derivative ·)^[i] f).map (algebraMap κ K) : K⟦X⟧) = (theta (q.map (algebraMap κ K)) ^ i) (f.map (algebraMap κ K)) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [theta_succ, ← ih, Function.iterate_succ_apply', PowerSeries.derivative_coe, Polynomial.map_mul, derivative_map, Polynomial.coe_mul]

variable [CharZero K] (S : Sys K ι) (G : Matrix ι ι K[X])

theorem theta_fund (i : ℕ) : (G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund).map (theta S.q ^ i) =
    ((nabla S.q S.A)^[i] G).map (fun a : K[X] => (a : K⟦X⟧)) * S.fund := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (nabla S.q S.A)^[i] G = H at ih
    have : (nabla S.q S.A H).map (fun a : K[X] => (a : K⟦X⟧)) = (S.q : K⟦X⟧) • (H.map fun a : K[X] => (a : K⟦X⟧)).map (PowerSeries.derivative (R := K)) +
        H.map (fun a : K[X] => (a : K⟦X⟧)) * S.A.map (fun a : K[X] => (a : K⟦X⟧)) := Matrix.ext fun a b => by
      simp [nabla, Matrix.mul_apply, PowerSeries.derivative_coe]
      exact (map_sum coeToPowerSeries.ringHom _ _).trans (by simp)
    rw [this, add_mul, mul_assoc, ← S.solves_fund, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← Fund.deriv_mul, ← ih]
    exact Matrix.ext fun a b => theta_succ _ _ _

theorem exists_close {q : κ[X]} (hq : S.q = q.map (algebraMap κ K)) (hG : G.map (coeff · 0) = 1) (Δ : K[X]) (u v : ℕ) :
    ∃ H : Matrix ι ι K[X], ∀ i A, v + i ≤ u → Δ • (nabla S.q S.A)^[i] G = A * G → ∀ a b,
      X ^ v ∣ A a b - ∑ γ : Fin u, ((q * derivative ·)^[i] (X ^ (γ : ℕ))).map (algebraMap κ K) *
        ∑ c, PowerSeries.coeff γ ((G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund) a c) • H c b := by
  have hθ := theta_fund S G
  set Z := G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund with hZ
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z * Z' = 1 := by
    refine (IsUnit.mul ?_ S.isUnit_fund).exists_right_inv
    rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    simp [Function.comp_def, hG]
  let π := Ideal.Quotient.mk (.span {(PowerSeries.X : K⟦X⟧) ^ v})
  have hπ {y z} : π y = π z ↔ PowerSeries.X ^ v ∣ y - z := Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  refine ⟨((Δ : K⟦X⟧) • Z').map (PowerSeries.trunc v), fun i A hi hA a b => ?_⟩
  have h1 : A.map (fun a : K[X] => (a : K⟦X⟧)) = Z.map (theta S.q ^ i) * (Δ : K⟦X⟧) • Z' := by
    have : (Δ : K⟦X⟧) • ((nabla S.q S.A)^[i] G).map (fun a : K[X] => (a : K⟦X⟧)) = A.map (fun a : K[X] => (a : K⟦X⟧)) * G.map (fun a : K[X] => (a : K⟦X⟧)) :=
      Eq.trans (by rw [← hA]; exact Matrix.ext fun a b => (Polynomial.coe_mul _ _).symm) (Matrix.map_mul (f := coeToPowerSeries.ringHom))
    rw [hθ, Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.smul_mul, this, mul_assoc _ _ S.fund, mul_assoc, hZ', mul_one]
  have h2 (y : K⟦X⟧) : π (y.trunc v) = π y := hπ.2 (PowerSeries.X_pow_dvd_iff.2 fun n hn => by simp [PowerSeries.coeff_trunc, hn])
  have h3 (y : K⟦X⟧) : π ((theta S.q ^ i) y) = π (∑ γ : Fin u, PowerSeries.coeff γ y • (theta S.q ^ i) (PowerSeries.X ^ (γ : ℕ))) := by
    simp only [hπ, ← map_smul, ← map_sum, ← map_sub]
    refine dvd_theta _ (PowerSeries.X_pow_dvd_iff.2 fun n hn => ?_)
    rw [Fin.sum_univ_eq_sum_range fun γ => PowerSeries.coeff γ y • (PowerSeries.X : K⟦X⟧) ^ γ]
    simp [PowerSeries.coeff_X_pow, hn.trans_le hi]
  have h4 (f g : K[X]) (h : π f = π (coeToPowerSeries.ringHom g)) : X ^ v ∣ f - g := by
    simpa [X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff] using hπ.1 h
  refine h4 _ _ ((congrArg π (congrFun₂ h1 a b)).trans ?_)
  clear_value Z
  simp only [map_sum, map_mul, smul_eq_C_mul, Matrix.mul_apply, Matrix.map_apply, h3 (Z _ _), PowerSeries.smul_eq_C_mul]
  simp only [coeToPowerSeries.ringHom_apply, theta_coe, ← hq, h2, Polynomial.map_pow, map_X, Polynomial.coe_pow, coe_X, coe_C, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

end PCurvatureTheory.Zero.Filling
