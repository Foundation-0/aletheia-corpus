import PCurvature.Defs
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Module

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix
open scoped PowerSeries
variable {R R' ι κ : Type*} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]

namespace Fund
variable {α β γ : Type*}

theorem leibniz_pow (D : R → R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (a : R) (n : ℕ) : a * D (a ^ n) = n * a ^ n * D a := by
  induction n with
  | zero => simp [show D 1 = 0 by simpa using hD 1 1]
  | succ n ih => rw [pow_succ, hD]; push_cast; linear_combination a * ih

theorem leibniz_mul [Fintype β] (D : R →+ R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (M : Matrix α β R) (N : Matrix β γ R) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp [mul_apply, hD, Finset.sum_add_distrib, add_comm, mul_comm]

theorem leibniz_smul (D : R → R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (c : R) (M : Matrix α β R) :
    (c • M).map D = c • M.map D + D c • M := by
  ext i j
  simp [hD, mul_comm]

theorem deriv_mul [Fintype β] (M : Matrix α β R⟦X⟧) (N : Matrix β γ R⟦X⟧) :
    (M * N).map (PowerSeries.derivative (R := R)) = M.map (PowerSeries.derivative (R := R)) * N + M * N.map (PowerSeries.derivative (R := R)) :=
  leibniz_mul (PowerSeries.derivative (R := R)).toLinearMap.toAddMonoidHom (fun a b => by simp) M N

theorem deriv_smul (c : R⟦X⟧) (M : Matrix α β R⟦X⟧) :
    (c • M).map (PowerSeries.derivative (R := R)) = c • M.map (PowerSeries.derivative (R := R)) + PowerSeries.derivative c • M :=
  leibniz_smul _ (fun a b => by simp) c M

theorem deriv_const (c : Matrix α β R) : (c.map (PowerSeries.C (R := R))).map (PowerSeries.derivative (R := R)) = 0 :=
  Matrix.ext fun i j => by simp

theorem poly_smul (p : R[X]) (y : R⟦X⟧) : p • y = (p : R⟦X⟧) * y := by
  simp [Algebra.smul_def, PowerSeries.algebraMap_apply']

theorem higher_succ_apply (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) (i j : ι) : higher q A (n + 1) i j =
    q * derivative (higher q A n i j) - n * derivative q * higher q A n i j + ∑ k, higher q A n i k * A k j := rfl

def sol [Algebra ℚ R] (B : ℕ → Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | n + 1 => (n + 1 : ℚ)⁻¹ • ∑ k ∈ Finset.range (n + 1), B k * sol B (n - k)

theorem exists_solution [Algebra ℚ R] (B : Matrix ι ι R⟦X⟧) :
    ∃ Y : Matrix ι ι R⟦X⟧, Y.map (PowerSeries.derivative (R := R)) = B * Y ∧ Y.map (PowerSeries.constantCoeff (R := R)) = 1 := by
  refine ⟨.of fun i j => .mk fun n => sol (fun k => B.map (PowerSeries.coeff k)) n i j, ?_, by ext; simp [sol]⟩
  ext i j n
  have h (a : R) : (n + 1 : ℚ)⁻¹ • a * (n + 1) = a := by
    rw [mul_comm, show (n + 1 : R) = algebraMap ℚ R (n + 1) by simp, ← Algebra.smul_def, smul_inv_smul₀ (by positivity)]
  rw [map_apply, PowerSeries.coeff_derivative, of_apply, PowerSeries.coeff_mk, sol, Matrix.smul_apply, h]
  simp only [Matrix.sum_apply, mul_apply, map_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_comm]
  simp

end Fund
open Fund

theorem higher_map (f : R →+* R') (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) :
    higher (q.map f) (A.map (Polynomial.map f)) n = (higher q A n).map (Polynomial.map f) := by
  induction n with
  | zero => simp [higher]
  | succ n ih => exact Matrix.ext fun i j => by simp [higher_succ_apply, ih, Polynomial.map_sum]

theorem higher_mul (c q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) : higher (c * q) (c • A) n = c ^ n • higher q A n := by
  have hD (a b : R[X]) : derivative (a * b) = a * derivative b + b * derivative a := by rw [derivative_mul]; ring
  induction n with
  | zero => simp [higher]
  | succ n ih =>
    simp only [higher, ih, leibniz_smul _ hD, hD, Matrix.smul_mul, Matrix.mul_smul]
    linear_combination (norm := module) leibniz_pow _ hD c n • q • higher q A n

theorem higher_taylor (a : R) (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) :
    higher (taylor a q) (A.map (taylor a)) n = (higher q A n).map (taylor a) := by
  have h (p : R[X]) : derivative (taylor a p) = taylor a (derivative p) := by simp [taylor_apply, derivative_comp]
  have h' (n : ℕ) : taylor a (n : R[X]) = n := by simp [taylor_apply]
  induction n with
  | zero => simp [higher]
  | succ n ih => exact Matrix.ext fun i j => by simp [higher_succ_apply, ih, h, h']

theorem natDegree_higher_le {q : R[X]} {A : Matrix ι ι R[X]} {d : ℕ} (hq : q.natDegree ≤ d) (hA : ∀ i j, (A i j).natDegree ≤ d)
    (n : ℕ) (i j : ι) : (higher q A n i j).natDegree ≤ n * d := by
  have h (p : R[X]) : (derivative p).natDegree ≤ p.natDegree := (natDegree_derivative_le p).trans (Nat.sub_le _ _)
  induction n generalizing j with
  | zero => by_cases h : i = j <;> simp [higher, one_apply, h]
  | succ n ih =>
    rw [higher_succ_apply]
    refine natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
    · exact (natDegree_mul_le_of_le hq ((h _).trans (ih j))).trans_eq (by ring)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast n).le ((h _).trans hq)) (ih j)).trans_eq (by ring)
    · exact (natDegree_mul_le_of_le (ih k) (hA k j)).trans_eq (by ring)

theorem higher_solves {B : Type*} [CommRing B] (f : R[X] →+* B) (D : B →+ B) (hD : ∀ a b, D (a * b) = a * D b + b * D a)
    (hf : ∀ a, D (f a) = f (derivative a)) {q : R[X]} {A : Matrix ι ι R[X]} {Y : Matrix ι κ B} (h : f q • Y.map D = A.map f * Y) (n : ℕ) :
    f q ^ n • Y.map D^[n] = (higher q A n).map f * Y := by
  induction n with
  | zero => simp [higher]
  | succ n ih =>
    have h1 := congrArg (·.map D) ih
    have h2 := congrArg ((higher q A n).map f * ·) h
    have h3 : (higher q A (n + 1)).map f = f q • ((higher q A n).map f).map D - (n * D (f q)) • (higher q A n).map f +
        (higher q A n).map f * A.map f := by ext; simp [higher_succ_apply, hf, mul_apply]
    simp only [leibniz_smul _ hD, leibniz_mul _ hD, Matrix.mul_smul] at h1 h2
    rw [Function.iterate_succ', ← Matrix.map_map, h3]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
    linear_combination (norm := module) f q • h1 + h2 - (n * D (f q)) • ih - leibniz_pow _ hD (f q) n • Y.map D^[n]

namespace Sys
variable (S : Sys R ι)

theorem solves_iff {S : Sys R ι} {Y : Matrix ι κ R⟦X⟧} :
    S.Solves Y ↔ ∀ i j, (S.q : R⟦X⟧) * PowerSeries.derivative (Y i j) = ∑ k, (S.A i k : R⟦X⟧) * Y k j := Matrix.ext_iff.symm

theorem Solves.higher {S : Sys R ι} {Y : Matrix ι κ R⟦X⟧} (h : S.Solves Y) (n : ℕ) :
    (S.q : R⟦X⟧) ^ n • Y.map (PowerSeries.derivative (R := R))^[n] = (PCurvatureTheory.higher S.q S.A n).map (fun a : R[X] => (a : R⟦X⟧)) * Y :=
  higher_solves (q := S.q) (A := S.A) (Y := Y) (coeToPowerSeries.ringHom (R := R)) (PowerSeries.derivative (R := R)).toLinearMap.toAddMonoidHom (fun a b => by simp)
    PowerSeries.derivative_coe h n

theorem Solves.mul_const {S : Sys R ι} [Fintype κ] {μ : Type*} {Y : Matrix ι κ R⟦X⟧} (h : S.Solves Y) (c : Matrix κ μ R) :
    S.Solves (Y * c.map (PowerSeries.C (R := R))) := by
  rw [Solves, Fund.deriv_mul, Fund.deriv_const, Matrix.mul_zero, add_zero, ← Matrix.smul_mul, h, Matrix.mul_assoc]

theorem _root_.PCurvatureTheory.Fund.derivative_map (f : R →+* R') (y : R⟦X⟧) :
    PowerSeries.derivative (PowerSeries.map f y) = PowerSeries.map f (PowerSeries.derivative y) := by
  ext; simp [PowerSeries.coeff_derivative]

theorem Solves.map {S : Sys R ι} {Y : Matrix ι κ R⟦X⟧} (h : S.Solves Y) (f : R →+* R') : (S.map f).Solves (Y.map (PowerSeries.map f)) :=
  solves_iff.2 fun i j => by
    simpa [Sys.map, Fund.derivative_map, polynomial_map_coe] using congrArg (PowerSeries.map f) (solves_iff.1 h i j)

theorem q_ne_zero [Nontrivial R] : S.q ≠ 0 := fun h => by simpa [h] using S.unit

theorem natDegree_q_lt : S.q.natDegree < S.deg := by unfold deg; omega

theorem natDegree_A_lt (i j : ι) : (S.A i j).natDegree < S.deg := by
  have := Finset.le_sup (f := fun ij : ι × ι => (S.A ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))
  simp only [deg] at this ⊢
  omega

theorem isUnit_coe_q : IsUnit (S.q : R⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using S.unit)

variable [Algebra ℚ R] [Algebra ℚ R']

theorem Solves.eq_fund_mul {S : Sys R ι} {Y : Matrix ι κ R⟦X⟧} (h : S.Solves Y) :
    Y = S.fund * (Y.map (PowerSeries.constantCoeff (R := R))).map (PowerSeries.C (R := R)) := by
  ext i j n
  have h1 : S.q.coeff 0 ^ n * ((n.factorial : ℚ) • PowerSeries.coeff n (Y i j)) =
      ∑ k, (PCurvatureTheory.higher S.q S.A n i k).coeff 0 * PowerSeries.constantCoeff (Y k j) := by
    rw [Nat.cast_smul_eq_nsmul]
    simpa [mul_apply, PowerSeries.constantCoeff_iterate_derivative] using congrArg (fun M => PowerSeries.constantCoeff (M i j)) (h.higher n)
  simp only [mul_apply, map_sum, map_apply, PowerSeries.coeff_mul_C, fund, of_apply, PowerSeries.coeff_mk, smul_mul_assoc, mul_assoc]
  rw [← Finset.smul_sum, ← Finset.mul_sum, ← h1, ← mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ S.unit, one_pow, one_mul,
    inv_smul_smul₀ (by positivity)]

theorem Solves.eq_fund {S : Sys R ι} {Y : Matrix ι ι R⟦X⟧} (h : S.Solves Y) (h0 : Y.map (PowerSeries.constantCoeff (R := R)) = 1) :
    Y = S.fund := h.eq_fund_mul.trans (by rw [h0]; simp)

theorem solves_fund : S.Solves S.fund := by
  obtain ⟨u, hu⟩ := S.isUnit_coe_q.exists_right_inv
  obtain ⟨Y, hY, h0⟩ := exists_solution (u • S.A.map fun a : R[X] => (a : R⟦X⟧))
  have h : S.Solves Y := by rw [Solves, hY, Matrix.smul_mul, smul_smul, hu, one_smul]
  exact h.eq_fund h0 ▸ h

theorem constantCoeff_fund_apply (i j : ι) : PowerSeries.constantCoeff (S.fund i j) = (1 : Matrix ι ι R) i j := by
  by_cases h : i = j <;> simp [fund, PCurvatureTheory.higher, one_apply, h]

theorem constantCoeff_fund : S.fund.map (PowerSeries.constantCoeff (R := R)) = 1 := Matrix.ext S.constantCoeff_fund_apply

theorem isUnit_fund : IsUnit S.fund := by
  rw [isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, constantCoeff_fund]
  simp

theorem fund_map (f : R →+* R') : (S.map f).fund = S.fund.map (PowerSeries.map f) := by
  refine ((S.solves_fund.map f).eq_fund (Matrix.ext fun i j => ?_)).symm
  change f (PowerSeries.constantCoeff (S.fund i j)) = _
  by_cases h : i = j <;> simp [constantCoeff_fund_apply, one_apply, h]

def span : Submodule R[X] R⟦X⟧ := .span R[X] (Set.range fun ij : ι × ι => S.fund ij.1 ij.2)

def Within [Fintype κ] [DecidableEq κ] (T : Sys R κ) (S : Sys R ι) : Prop := ∃ d : R[X], d ≠ 0 ∧ ∀ i j, d • T.fund i j ∈ S.span

theorem mem_span {y : R⟦X⟧} : y ∈ S.span ↔ ∃ h : Matrix ι ι R[X], ∑ i, ∑ j, (h i j : R⟦X⟧) * S.fund i j = y := by
  simp only [span, Submodule.mem_span_range_iff_exists_fun, poly_smul, Fintype.sum_prod_type]
  exact ⟨fun ⟨c, h⟩ => ⟨.of fun i j => c (i, j), h⟩, fun ⟨c, h⟩ => ⟨fun ij => c ij.1 ij.2, h⟩⟩

theorem fund_mem_span (i j : ι) : S.fund i j ∈ S.span := Submodule.subset_span ⟨(i, j), rfl⟩

theorem coe_mul_mem_span (p : R[X]) {y : R⟦X⟧} (h : y ∈ S.span) : (p : R⟦X⟧) * y ∈ S.span := poly_smul p y ▸ S.span.smul_mem p h

theorem derivative_mem_span {y : R⟦X⟧} (h : y ∈ S.span) : (S.q : R⟦X⟧) * PowerSeries.derivative y ∈ S.span := by
  obtain ⟨c, rfl⟩ := S.mem_span.1 h
  simp only [map_sum, Finset.mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, solves_iff.1 S.solves_fund, PowerSeries.derivative_coe,
    mul_comm (S.fund i j)]
  exact add_mem (S.coe_mul_mem_span _ (sum_mem fun k _ => S.coe_mul_mem_span _ (S.fund_mem_span _ _)))
    (S.coe_mul_mem_span _ (S.coe_mul_mem_span _ (S.fund_mem_span _ _)))

theorem irred_iff : S.Irred ↔ LinearIndependent R[X] fun ij : ι × ι => S.fund ij.1 ij.2 := by
  simp only [Fintype.linearIndependent_iff, poly_smul, Fintype.sum_prod_type]
  exact ⟨fun h c hc ij => congrFun₂ (h (.of fun i j => c (i, j)) hc) ij.1 ij.2,
    fun h c hc => Matrix.ext fun i j => h (fun ij => c ij.1 ij.2) hc (i, j)⟩

end Sys
end PCurvatureTheory
