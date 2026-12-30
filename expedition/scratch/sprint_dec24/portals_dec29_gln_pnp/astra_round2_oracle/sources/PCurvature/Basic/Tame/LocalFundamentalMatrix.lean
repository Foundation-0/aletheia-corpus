import PCurvature.Basic.FundamentalMatrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
namespace PCurvatureTheory.Tameness
open Polynomial Matrix
open scoped Kronecker
variable {K F ι κ : Type*} [Field K] [Field F] [CharZero F] [Algebra K F] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Loc (θ : Derivation K F F) (B : Matrix ι ι F) : Prop :=
  ∃ (H : Matrix ι ι F) (e : ι → ℚ), H.det ≠ 0 ∧ H.map θ + H * diagonal (fun i => (e i : F)) = B * H

variable {θ : Derivation K F F} {B : Matrix ι ι F} {B' : Matrix κ κ F}

theorem loc_iff : Loc θ B ↔ ∃ (H : Matrix ι ι F) (e : ι → ℚ), H.det ≠ 0 ∧ ∀ i j, θ (H i j) + H i j * e j = (B * H) i j := by
  simp [Loc, ← Matrix.ext_iff]

theorem leibniz (θ : Derivation K F F) (M N : Matrix ι ι F) : (M * N).map θ = M.map θ * N + M * N.map θ :=
  Fund.leibniz_mul θ.toLinearMap.toAddMonoidHom (fun a b => by simp) M N

theorem loc_zero : Loc θ (0 : Matrix ι ι F) := loc_iff.2 ⟨1, 0, by simp, fun i j => by simp [one_apply, apply_ite θ]⟩

namespace Loc

theorem reindex (h : Loc θ B) (s : κ ≃ ι) : Loc θ (B.submatrix s s) := by
  obtain ⟨H, e, hH, h⟩ := loc_iff.1 h
  exact loc_iff.2 ⟨H.submatrix s s, e ∘ s, by simpa using hH, fun i j => by simp [h]⟩

theorem sum (h : Loc θ B) (h' : Loc θ B') : Loc θ (fromBlocks B 0 0 B') := by
  obtain ⟨H, e, hH, h⟩ := loc_iff.1 h
  obtain ⟨H', e', hH', h'⟩ := loc_iff.1 h'
  refine loc_iff.2 ⟨fromBlocks H 0 0 H', Sum.elim e e', by simp [hH, hH'], ?_⟩
  rintro (i | i) (j | j) <;> simp [fromBlocks_multiply, h, h']

theorem tensor (h : Loc θ B) (h' : Loc θ B') : Loc θ (B ⊗ₖ 1 + 1 ⊗ₖ B') := by
  obtain ⟨H, e, hH, h⟩ := loc_iff.1 h
  obtain ⟨H', e', hH', h'⟩ := loc_iff.1 h'
  refine loc_iff.2 ⟨H ⊗ₖ H', fun i => e i.1 + e' i.2, by simp [det_kronecker, hH, hH'], fun i j => ?_⟩
  simp only [Matrix.add_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.add_apply, kroneckerMap_apply, ← h, ← h', θ.leibniz,
    smul_eq_mul, Rat.cast_add]
  ring

theorem dual (h : Loc θ B) : Loc θ (-Bᵀ) := by
  obtain ⟨H, e, hH, h⟩ := h
  have h1 : (H⁻¹ * H).map θ = 0 := by
    rw [nonsing_inv_mul _ hH.isUnit]; ext i j; by_cases h : i = j <;> simp [h]
  rw [leibniz, eq_sub_of_add_eq h] at h1
  have h2 := congrArg (· * H⁻¹) h1
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hH.isUnit,
    nonsing_inv_mul _ hH.isUnit, Matrix.one_mul, Matrix.zero_mul] at h2
  refine loc_iff.2 ⟨H⁻¹ᵀ, -e, by simpa using hH, fun i j => ?_⟩
  have h3 := congrFun₂ h2 j i
  simp only [Matrix.add_apply, Matrix.sub_apply, diagonal_mul, map_apply, Matrix.zero_apply] at h3
  simp only [Matrix.neg_mul, ← transpose_mul, Matrix.neg_apply, transpose_apply, Pi.neg_apply, Rat.cast_neg]
  linear_combination h3

theorem gauge (h : Loc θ B) {P B' : Matrix ι ι F} (hP : P.det ≠ 0) (hB : P.map θ + P * B = B' * P) : Loc θ B' := by
  obtain ⟨H, e, hH, h⟩ := h
  refine ⟨P * H, e, by simp [hH, hP], ?_⟩
  rw [leibniz, add_assoc, Matrix.mul_assoc, ← Matrix.mul_add, h, ← Matrix.mul_assoc, ← Matrix.add_mul, hB, Matrix.mul_assoc]

theorem subst (h : Loc θ B) (σ : F →+* F) {ρ : F} {m : ℚ} (hσ : ∀ x, θ (σ x) = ρ * σ (θ x))
    (hw : ∀ e : ℚ, ∃ w, w ≠ 0 ∧ θ w = e * (ρ - m) * w) : Loc θ (ρ • B.map σ) := by
  obtain ⟨H, e, hH, h⟩ := loc_iff.1 h
  choose w h0 hw using hw
  refine loc_iff.2 ⟨H.map σ * diagonal (w ∘ e), fun i => m * e i, ?_, fun i j => ?_⟩
  · rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp [hH, Finset.prod_eq_zero_iff, h0]
  · rw [← Matrix.mul_assoc, Matrix.smul_mul, ← Matrix.map_mul]
    simp only [mul_diagonal, Matrix.smul_apply, map_apply, ← h, θ.leibniz, smul_eq_mul, Function.comp_apply, hw, hσ, map_add,
      map_mul, map_ratCast, Rat.cast_mul]
    ring

end Loc

theorem aeval_ne_zero [CharZero K] {x : F} (hx : θ x ≠ 0) (p : K[X]) (hp : p ≠ 0) : aeval x p ≠ 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with | _ n ih =>
  by_cases h0 : p.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 h0
    simpa using hp
  · refine fun h => ih _ (hn ▸ natDegree_derivative_lt h0) (derivative p) (fun h => h0 (derivative_eq_zero.1 h)) rfl ?_
    simpa [hx] using congrArg θ h

def pull (θ : Derivation K F F) (S : Sys K ι) (x : F) : Matrix ι ι F := (θ x / aeval x S.q) • S.A.map (aeval x)

theorem pull_apply (S : Sys K ι) (x : F) (i j : ι) : pull θ S x i j = θ x / aeval x S.q * aeval x (S.A i j) := rfl

theorem loc_const (S : Sys K ι) {x : F} (h : θ x = 0) : Loc θ (pull θ S x) := by simpa [pull, h] using loc_zero

end PCurvatureTheory.Tameness
