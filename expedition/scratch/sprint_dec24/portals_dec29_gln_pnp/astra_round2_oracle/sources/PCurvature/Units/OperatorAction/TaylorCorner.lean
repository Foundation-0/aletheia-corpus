import PCurvature.Units.GeometricArrays.Main
import PCurvature.Units.Diagonal.DerivativeIdeal

noncomputable section
namespace PCurvatureTheory.Diag.Action
open Matrix PowerSeries Finset
open scoped Nat
variable {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ] {A Y : Matrix κ κ R⟦X⟧} {k : ℕ}

def high (A : Matrix κ κ R⟦X⟧) : ℕ → Matrix κ κ R⟦X⟧
  | 0 => 1
  | N + 1 => (high A N).map (derivative (R := R)) + high A N * A

theorem high_one : high A 1 = A := by ext1; simp [high, one_apply, apply_ite (derivative (R := R))]

theorem high_mul (h : IsFund A Y) : ∀ N, high A N * Y = Y.map (derivative (R := R))^[N]
  | 0 => one_mul _
  | N + 1 => by rw [Function.iterate_succ', ← Matrix.map_map, ← high_mul h N, Theta.deriv_mul, h.deriv, high, add_mul, mul_assoc]

section
variable (K : Type*) [Field K] [CharZero K] [Algebra K R]

theorem coeff_fund (h : IsFund A Y) (n a b) : (n ! : K)⁻¹ • coeff 0 (high A n a b) = coeff n (Y a b) := by
  have := congr(Matrix.map $(high_mul h n) constantCoeff a b)
  rw [Matrix.map_mul, h.initial, mul_one] at this
  rw [inv_smul_eq_iff₀ (mod_cast n.factorial_ne_zero)]
  simpa [constantCoeff_iterate_derivative, Algebra.smul_def] using this

theorem coeff_inv (h : IsFund A Y) (n a b) :
    ∑ x ∈ antidiagonal n, (-1 : K) ^ x.1 • (x.1 ! : K)⁻¹ • coeff x.2 (high A x.1 a b) = coeff n (Y⁻¹ a b) := by
  let W := ∑ N ∈ range (n + 1), (-1 : K) ^ N • (N ! : K)⁻¹ • (X : R⟦X⟧) ^ N • high A N
  have c (N m : ℕ) (y : R⟦X⟧) : (N ! : K)⁻¹ • coeff m (X ^ N * (derivative (R := R))^[N] y) = (m.choose N : K) • coeff m y := by
    rw [coeff_X_pow_mul', inv_smul_eq_iff₀ (mod_cast N.factorial_ne_zero)]; split_ifs with h
    · simp [coeff_iterate_derivative, Nat.ascFactorial_eq_factorial_mul_choose, h, Algebra.smul_def, mul_assoc]
    · simp [Nat.choose_eq_zero_of_lt (not_le.1 h)]
  have d (b) : X ^ (n + 1) ∣ (W * Y - 1) a b := X_pow_dvd_iff.2 fun m hm => by
    have : ∑ N ∈ range (n + 1), (-1 : K) ^ N * m.choose N = 0 ^ m := by
      rw [← neg_add_cancel (1 : K), add_pow]; simp only [one_pow, mul_one]
      exact (sum_subset (range_mono hm) fun N _ h => by simp [Nat.choose_eq_zero_of_lt (show m < N by simpa using h)]).symm
    simp only [W, sum_mul, Matrix.smul_mul, high_mul h, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sub, map_sum, coeff_smul, c]
    simp only [smul_smul, ← sum_smul, this]
    cases m
    · simpa [one_apply, apply_ite constantCoeff, sub_eq_zero] using congr($h.initial a b)
    · simp [one_apply, apply_ite (coeff _)]
  have : X ^ (n + 1) ∣ ((W * Y - 1) * Y⁻¹) a b := dvd_sum fun b _ => (d b).mul_right _
  rw [sub_mul, mul_nonsing_inv_cancel_right _ _ (Theta.isUnit_det h), one_mul] at this
  have := X_pow_dvd_iff.1 this n n.lt_succ_self
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
  simp only [← this, W, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Matrix.sum_apply, map_sum]
  exact sum_congr rfl fun N h => by simp [coeff_X_pow_mul', mem_range_succ_iff.1 h]

end
variable (H : Fin (k + 1) → R⟦X⟧)

theorem high_succ (N a b) : high (companion H) (N + 1) a b = Fin.cases 0 (fun i => high (companion H) N a i.castSucc) b +
    derivative (high (companion H) N a b) + H b.rev * high (companion H) N a (.last k) := by
  rw [high]; generalize high (companion H) N = M
  have (i : Fin k) : (i : ℕ) ≠ k := i.2.ne
  cases b using Fin.cases <;> simp [mul_apply, Fin.sum_univ_castSucc, companion, this, Fin.val_inj] <;> ring

theorem high_row (a : Fin k) : ∀ N, high (companion H) N a.succ = high (companion H) (N + 1) a.castSucc
  | 0 => by rw [high_one]; ext1; simp [high, companion, one_apply, a.2.ne, Fin.ext_iff, eq_comm (b := (a : ℕ) + 1)]
  | N + 1 => by ext1; rw [high_succ, high_row a N, ← high_succ]

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [Algebra ℂ_[p] R] (ρ : R →ₐ[ℂ_[p]] Module.End ℂ_[p] (MvPolynomial ι ℂ_[p]))

def Divided (f : ℕ → R⟦X⟧) := GeoOp fun z : ℕ × ℕ => (z.1 ! : ℂ_[p])⁻¹ • ρ (coeff z.2 (f z.1))

namespace Divided
variable {ρ} {f g : ℕ → R⟦X⟧} (h : Divided ρ f)
include h

theorem comp {Z : Type} [Index Z] (a b : Z → ℕ) (ha : Lin a := by fun_prop) (hb : Lin b := by fun_prop) :
    GeoOp fun z => ((a z)! : ℂ_[p])⁻¹ • ρ (coeff (b z) (f (a z))) := (GeoOp.comp h (by fun_prop : Lin fun z => (a z, b z)) :)

theorem sub (hg : Divided ρ g) : Divided ρ fun N => f N - g N := (GeoOp.sub h hg :).congr fun z => by simp only [map_sub, smul_sub]

theorem mul (hg : Divided ρ g) : Divided ρ fun N => g 1 * f N := by
  have := (hg.comp (Z := (ℕ × ℕ) × ℕ × ℕ) (fun _ => 1) (·.2.1)).mul (h.comp (·.1.1) (·.2.2))
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, mul_smul_comm] at this
  simp only [Divided, coeff_mul, map_sum, smul_sum, map_mul]
  exact GeoOp.sum_antidiagonal (by fun_prop) this

variable [Fact (p ≠ 2)]

theorem shift : Divided ρ fun N => f (N + 1) :=
  ((h.comp (Z := ℕ × ℕ) (·.1 + 1) (·.2)).smul (c := fun z => z.1 + 1) (by fun_prop)).congr fun z => by
    rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_succ, mul_inv_cancel_left₀ z.1.cast_add_one_ne_zero]

theorem deriv : Divided ρ fun N => derivative (f N) :=
  ((h.comp (Z := ℕ × ℕ) (·.1) (·.2 + 1)).smul (c := fun z => z.2 + 1) (by fun_prop)).congr fun z => by
    rw [smul_comm, ← map_smul ρ, coeff_derivative, Algebra.smul_def _ (coeff _ _), mul_comm]; simp only [map_add, map_natCast, map_one]

end Divided
variable [Fact (p ≠ 2)]

theorem divided_high (h : Divided ρ (high (companion H) · 0 (.last k))) (a b) : Divided ρ (high (companion H) · a b) := by
  have col (b) (h : Divided ρ (high (companion H) · 0 b)) (a) : Divided ρ (high (companion H) · a b) := by
    induction a using Fin.induction with
    | zero => exact h
    | succ a ih => simpa only [high_row] using ih.shift
  refine col b ?_ a
  induction b using Fin.reverseInduction with
  | last => exact h
  | cast b ih =>
    have := (ih.shift.sub ih.deriv).sub (h.mul (col _ ih (.last k)))
    simp only [high_one] at this
    simpa [high_succ, sub_sub, add_assoc, show companion H (.last k) b.succ = H b.succ.rev by simp [companion]] using this

theorem geo_of_corner (h : Divided ρ (high (companion H) · 0 (.last k))) {Y} (hY : IsFund (companion H) Y) (a b) :
    (GeoOp fun n : ℕ => ρ (coeff n (Y a b))) ∧ GeoOp fun n : ℕ => ρ (coeff n (Y⁻¹ a b)) := by
  have h := divided_high H ρ h a b
  simp only [← coeff_fund ℂ_[p] hY, ← coeff_inv ℂ_[p] hY, map_sum, map_smul]
  have := (h.comp (Z := ℕ × ℕ × ℕ) (·.2.1) (·.2.2)).smul (c := fun z => (-1) ^ z.2.1) (by fun_prop)
  exact ⟨h.comp (fun n => n) fun _ => 0, GeoOp.sum_antidiagonal (by fun_prop) this⟩

end PCurvatureTheory.Diag.Action
