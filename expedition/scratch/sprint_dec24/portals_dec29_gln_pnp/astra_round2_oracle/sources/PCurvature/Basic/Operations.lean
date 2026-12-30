import PCurvature.Basic.FundamentalMatrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.PowerSeries.Expand

noncomputable section
namespace PCurvatureTheory.Sys
open Polynomial Matrix
open scoped PowerSeries Kronecker
variable {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (S : Sys R ι) (T : Sys R κ)

def reindex (e : κ ≃ ι) : Sys R κ := ⟨S.q, S.A.submatrix e e, S.unit⟩

def scale (c : R[X]) (h : IsUnit (c.coeff 0)) : Sys R ι := ⟨c * S.q, c • S.A, by simpa using h.mul S.unit⟩

def sum : Sys R (ι ⊕ κ) := ⟨S.q * T.q, fromBlocks (T.q • S.A) 0 0 (S.q • T.A), by simpa using S.unit.mul T.unit⟩

def dual : Sys R ι := ⟨S.q, -S.Aᵀ, S.unit⟩

def tensor : Sys R (ι × κ) := ⟨S.q * T.q, (T.q • S.A) ⊗ₖ 1 + 1 ⊗ₖ (S.q • T.A), by simpa using S.unit.mul T.unit⟩

def shift (a : R) (h : IsUnit (S.q.eval a)) : Sys R ι := ⟨taylor a S.q, S.A.map (taylor a), by simpa using h⟩

def expand (n : ℕ) (h : n ≠ 0) : Sys R ι :=
  ⟨Polynomial.expand R n S.q, ((n : R[X]) * X ^ (n - 1)) • S.A.map (Polynomial.expand R n), by
    simpa [coeff_expand (Nat.pos_of_ne_zero h)] using S.unit⟩

theorem _root_.PCurvatureTheory.Fund.coe_expand (n : ℕ) (h : n ≠ 0) (p : R[X]) : (Polynomial.expand R n p : R⟦X⟧) = PowerSeries.expand n h (p : R⟦X⟧) := by
  ext k
  simp [coeff_expand (Nat.pos_of_ne_zero h), PowerSeries.coeff_expand]

theorem _root_.PCurvatureTheory.Fund.derivative_expand (n : ℕ) (h : n ≠ 0) (y : R⟦X⟧) :
    PowerSeries.derivative (PowerSeries.expand n h y) = (n : R⟦X⟧) * PowerSeries.X ^ (n - 1) * PowerSeries.expand n h (PowerSeries.derivative y) := by
  simp only [PowerSeries.expand_apply, PowerSeries.derivative_subst (PowerSeries.HasSubst.X_pow h), PowerSeries.derivative_pow,
    PowerSeries.derivative_X]
  ring

variable [Algebra ℚ R]

theorem fund_reindex (e : κ ≃ ι) : (S.reindex e).fund = S.fund.submatrix e e := by
  refine (Solves.eq_fund (solves_iff.2 fun i j => ?_) (by rw [← submatrix_map, constantCoeff_fund, submatrix_one_equiv])).symm
  exact (solves_iff.1 S.solves_fund (e i) (e j)).trans (e.sum_comp _).symm

theorem fund_scale (c : R[X]) (h) : (S.scale c h).fund = S.fund := by
  refine (Solves.eq_fund (solves_iff.2 fun i j => ?_) S.constantCoeff_fund).symm
  simp [scale, mul_assoc, solves_iff.1 S.solves_fund, Finset.mul_sum]

theorem fund_sum : (S.sum T).fund = fromBlocks S.fund 0 0 T.fund := by
  refine (Solves.eq_fund (solves_iff.2 ?_) (by simp [fromBlocks_map, constantCoeff_fund, Matrix.map_zero _ (map_zero (PowerSeries.constantCoeff (R := R)))])).symm
  rintro (i | i) (j | j)
  · simp [sum, mul_comm S.q, mul_assoc, solves_iff.1 S.solves_fund, Finset.mul_sum]
  · simp [sum]
  · simp [sum]
  · simp [sum, mul_assoc, solves_iff.1 T.solves_fund, Finset.mul_sum]

theorem fund_dual : S.dual.fund = S.fund⁻¹ᵀ := by
  have hu := (isUnit_iff_isUnit_det _).1 S.isUnit_fund
  refine (Solves.eq_fund (solves_iff.2 fun i j => ?_) ?_).symm
  · have h := congrArg (fun M => ((S.q : R⟦X⟧) • M.map (PowerSeries.derivative (R := R))) * S.fund⁻¹) (nonsing_inv_mul _ hu)
    have h1 : (1 : Matrix ι ι R⟦X⟧).map (PowerSeries.derivative (R := R)) = 0 := by simpa using Fund.deriv_const (1 : Matrix ι ι R)
    simp only [Fund.deriv_mul, smul_add, h1, smul_zero, zero_mul] at h
    rw [← Matrix.mul_smul S.fund⁻¹, S.solves_fund] at h
    simp only [add_mul, Matrix.smul_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_eq_zero_iff_eq_neg] at h
    simpa [dual, mul_apply, mul_comm] using congrFun₂ h j i
  · have h := congrArg (·.map (PowerSeries.constantCoeff (R := R))) (nonsing_inv_mul _ hu)
    simpa [Matrix.map_mul, constantCoeff_fund, transpose_map, Matrix.map_one _ (map_zero (PowerSeries.constantCoeff (R := R))) (map_one _)] using h

theorem fund_tensor : (S.tensor T).fund = S.fund ⊗ₖ T.fund := by
  refine (Solves.eq_fund ?_ ?_).symm
  · have h : (S.tensor T).A.map (fun a : R[X] => (a : R⟦X⟧)) = (T.q : R⟦X⟧) • (S.A.map fun a : R[X] => (a : R⟦X⟧)) ⊗ₖ 1 +
        (S.q : R⟦X⟧) • (1 : Matrix ι ι R⟦X⟧) ⊗ₖ T.A.map fun a : R[X] => (a : R⟦X⟧) :=
      Matrix.ext fun i j => by simp [tensor, one_apply, apply_ite fun a : R[X] => (a : R⟦X⟧)]
    rw [Solves, h, add_mul, Matrix.smul_mul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← S.solves_fund, ← T.solves_fund]
    exact Matrix.ext fun i j => by simp [tensor]; ring
  · rw [← one_kronecker_one]
    exact Matrix.ext fun i j => by simp only [map_apply, kroneckerMap_apply, map_mul, constantCoeff_fund_apply]

theorem fund_expand (n : ℕ) (h : n ≠ 0) : (S.expand n h).fund = S.fund.map (PowerSeries.expand n h) := by
  refine (Solves.eq_fund (solves_iff.2 fun i j => ?_) (by ext; simp [constantCoeff_fund_apply])).symm
  have := congrArg ((n : R⟦X⟧) * PowerSeries.X ^ (n - 1) * PowerSeries.expand n h ·) (solves_iff.1 S.solves_fund i j)
  have hn : ((n : R[X]) : R⟦X⟧) = n := map_natCast coeToPowerSeries.ringHom n
  simp only [map_mul, map_sum, Finset.mul_sum, mul_assoc] at this
  simp only [expand, map_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_mul, Polynomial.coe_pow, coe_X, hn, Fund.coe_expand n h,
    Fund.derivative_expand, mul_assoc, ← this]
  ring

end PCurvatureTheory.Sys
