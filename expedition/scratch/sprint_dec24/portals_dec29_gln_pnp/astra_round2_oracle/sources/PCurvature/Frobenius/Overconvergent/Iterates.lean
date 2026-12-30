import PCurvature.Frobenius.Overconvergent.TaylorExpansion
import Mathlib.LinearAlgebra.Eigenspace.Matrix

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix Frob
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime] {α : ℂ_[p]} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {T : Sys ℤ_[p] ι}

theorem Frob.norm_mulVec_le {M : Matrix ι ι ℂ_[p]} (h : ∀ a b, ‖M a b‖ ≤ 1) (v : ι → ℂ_[p]) : ‖M *ᵥ v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun b _ =>
    (norm_mul_le_of_le (h a b) (norm_le_pi_norm v b)).trans_eq (one_mul _)

namespace Sys

theorem inside (n0 : 0 < n) (h : α ∈ T.points n) : Inside T.q α :=
  ⟨not_lt.1 fun l => (lt_self_pow₀ l (Nat.one_lt_pow n0.ne' (Fact.out : p.Prime).one_lt)).ne' (by rw [← norm_pow, h.1]), h.2⟩

theorem pow_mem_points (n0 : 0 < n) (h : α ∈ T.points n) (i : ℕ) : α ^ p ^ i ∈ T.points n :=
  ⟨by rw [pow_right_comm, h.1], ((inside n0 h).pow i).norm⟩

theorem zero_mem_points (T : Sys ℤ_[p] ι) (n : ℕ) : 0 ∈ T.points n := ⟨zero_pow (NeZero.ne _), (inside_zero T.unit).norm⟩

end Sys

namespace Crystal
variable (Φ : Crystal T)

def iter (Φ : Crystal T) : ℕ → Matrix ι ι ℤ_[p]⟦X⟧
  | 0 => 1
  | n + 1 => Φ.g * (iter Φ n).map (PowerSeries.expand p (NeZero.ne p))

def iterInv (Φ : Crystal T) : ℕ → Matrix ι ι ℤ_[p]⟦X⟧
  | 0 => 1
  | n + 1 => (iterInv Φ n).map (PowerSeries.expand p (NeZero.ne p)) * Φ.ginv

theorem iter_mul_iterInv (n : ℕ) : Φ.iter n * Φ.iterInv n = 1 := by
  induction n with
  | zero => exact mul_one _
  | succ n ih => rw [iter, iterInv, mul_assoc, ← mul_assoc _ _ Φ.ginv, ← Matrix.map_mul, ih]; simp [Φ.mul_inverse₂]

theorem iterInv_mul_iter (n : ℕ) : Φ.iterInv n * Φ.iter n = 1 := mul_eq_one_comm.1 (Φ.iter_mul_iterInv n)

theorem overconvergent_iter (n : ℕ) (a b) : Overconvergent T.q (Φ.iter n a b) := by
  induction n generalizing a b with
  | zero => rw [iter, one_apply]; split; exacts [.one, .zero]
  | succ n ih => exact .matrix_mul Φ.overconvergent (fun a b => (ih a b).expand) a b

theorem overconvergent_iterInv (n : ℕ) (a b) : Overconvergent T.q (Φ.iterInv n a b) := by
  induction n generalizing a b with
  | zero => exact Φ.overconvergent_iter 0 a b
  | succ n ih => exact .matrix_mul (fun a b => (ih a b).expand) Φ.overconvergent_inverse a b

theorem constantCoeff_iter (n : ℕ) : (Φ.iter n).map PowerSeries.constantCoeff = Φ.g.map PowerSeries.constantCoeff ^ n := by
  induction n with
  | zero => exact Matrix.map_one _ (map_zero _) (map_one _)
  | succ n ih => rw [iter, Matrix.map_mul, pow_succ', ← ih]; congr 1; ext; simp

theorem horizontal_iter (n : ℕ) :
    Φ.iter n * Φ.Y.map (PowerSeries.expand (p ^ n) (NeZero.ne _)) = Φ.Y * (Φ.g.map PowerSeries.constantCoeff ^ n).map PowerSeries.C := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have a : Φ.Y.map (PowerSeries.expand (p ^ (n + 1)) (NeZero.ne _)) =
        (Φ.Y.map (PowerSeries.expand (p ^ n) (NeZero.ne _))).map (PowerSeries.expand p (NeZero.ne _)) := by
      ext1 i j; simp only [map_apply, ← PowerSeries.expand_mul, pow_succ']
    rw [iter, a, mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, ← mul_assoc, Φ.horizontal, pow_succ', Matrix.map_mul, mul_assoc]
    simp [Function.comp_def, PowerSeries.expand_C]

theorem frob_add (m n : ℕ) (α : ℂ_[p]) : Φ.frob (m + n) α = Φ.frob m α * Φ.frob n (α ^ p ^ m) := by
  simp [frob, List.range_add, Function.comp_def, pow_add, pow_mul]

theorem frob_mul (h : α ^ p ^ n = α) (k : ℕ) : Φ.frob (n * k) α = Φ.frob n α ^ k := by
  induction k with
  | zero => simp [frob]
  | succ k ih => rw [mul_add_one, add_comm, frob_add, h, ih, pow_succ']

theorem frob_eq (h : Inside T.q α) (n : ℕ) : Φ.frob n α = (Φ.iter n).map (value T.q α) := by
  induction n generalizing α with
  | zero => exact (Matrix.map_one _ h.value_zero h.value_one).symm
  | succ n ih =>
    rw [iter, h.map_value_mul Φ.overconvergent fun a b => by exact (Φ.overconvergent_iter n a b).expand, add_comm, frob_add, pow_one, ih h.frob]
    congr 1
    · simp [frob]
    · ext a b; exact (h.value_expand (Φ.overconvergent_iter n a b)).symm

theorem value_iterInv_mul (h : Inside T.q α) (n : ℕ) : (Φ.iterInv n).map (value T.q α) * Φ.frob n α = 1 := by
  rw [Φ.frob_eq h, ← h.map_value_mul (Φ.overconvergent_iterInv n) (Φ.overconvergent_iter n), iterInv_mul_iter, Matrix.map_one _ h.value_zero h.value_one]

theorem inv_frob (h : Inside T.q α) (n : ℕ) : (Φ.frob n α)⁻¹ = (Φ.iterInv n).map (value T.q α) := inv_eq_left_inv (Φ.value_iterInv_mul h n)

theorem isUnit_frob (h : Inside T.q α) (n : ℕ) : IsUnit (Φ.frob n α) := .of_mul_eq_one_right _ (Φ.value_iterInv_mul h n)

theorem norm_frob_le (h : Inside T.q α) (n : ℕ) (a b) : ‖Φ.frob n α a b‖ ≤ 1 := by
  rw [Φ.frob_eq h]; exact h.norm_value_le (Φ.overconvergent_iter n a b)

theorem norm_inv_frob_le (h : Inside T.q α) (n : ℕ) (a b) : ‖(Φ.frob n α)⁻¹ a b‖ ≤ 1 := by
  rw [Φ.inv_frob h]; exact h.norm_value_le (Φ.overconvergent_iterInv n a b)

theorem norm_spectrum (h : Inside T.q α) {z : ℂ_[p]} (hz : z ∈ spectrum ℂ_[p] (Φ.frob n α)) : ‖z‖ = 1 := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have e : Φ.frob n α *ᵥ v = z • v := hv.apply_eq_smul
  have l := Frob.norm_mulVec_le (Φ.norm_inv_frob_le h n) (Φ.frob n α *ᵥ v)
  rw [mulVec_mulVec, Φ.inv_frob h, Φ.value_iterInv_mul h, one_mulVec] at l
  have := (Frob.norm_mulVec_le (Φ.norm_frob_le h n) v).antisymm l
  rwa [e, norm_smul, mul_eq_right₀ (norm_ne_zero_iff.2 hv.2)] at this

theorem frob_at_zero (n : ℕ) : Φ.frob n 0 = (Φ.g.map fun f => algebraMap ℤ_[p] ℂ_[p] f.constantCoeff) ^ n := by
  conv_lhs => rw [← one_mul n, Φ.frob_mul (T.zero_mem_points 1).1]
  congr 1; ext a b
  simp [frob, value_at_zero T.unit (Φ.overconvergent a b)]

end Crystal
end PCurvatureTheory
