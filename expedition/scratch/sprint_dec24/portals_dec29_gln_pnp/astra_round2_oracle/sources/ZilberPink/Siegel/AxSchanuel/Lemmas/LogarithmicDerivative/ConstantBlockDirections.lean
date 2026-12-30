import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part04

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma mul_fromRows_zero_one {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    M * fromRows (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) = fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mul_fromRows]
  simp

private lemma matrixDeriv_sym_eq_zero {g : ℕ} {d : Type} [Fintype d] {σ : (d → ℂ) → SymmetricCoordinateSpace g} {w z : d → ℂ}
    (hσ : AnalyticAt ℂ σ w) (hz : fderiv ℂ σ w z = 0) :
    entrywiseDirectionalDeriv ℂ (fun y => sym (σ y)) w z = 0 := by
  have hcomp : ∀ p : UpperTriangleIndex g, fderiv ℂ (fun y => σ y p) w z = 0 := by
    intro p
    have hp := (hasFDerivAt_pi'.1 hσ.differentiableAt.hasFDerivAt) p
    rw [hp.fderiv]
    simp [hz]
  ext i j
  by_cases h : i ≤ j
  · simpa [entrywiseDirectionalDeriv, sym, h] using hcomp ⟨(i, j), h⟩
  · simpa [entrywiseDirectionalDeriv, sym, h] using hcomp ⟨(j, i), le_of_not_ge h⟩

theorem constant_block_directions_implication : B3a_of := by
  intro hU g d _ gm σ w z hgm hσ hB hdet hz
  set G := gm w with hG
  set S := sym (σ w) with hS
  set dG := entrywiseDirectionalDeriv ℂ gm w z with hdG
  have hB0 : G.toBlocks₁₂ = S * G.toBlocks₂₂ := hB.self_of_nhds
  have hSan : MatrixAnalyticOnNhd ℂ (fun y => sym (σ y)) {w} := by
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hp : ∀ p : UpperTriangleIndex g, AnalyticAt ℂ (fun y => σ y p) w := analyticAt_pi_iff.1 hσ
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  have hDan : MatrixAnalyticOnNhd ℂ (fun y => (gm y).toBlocks₂₂) {w} := fun i j => hgm (Sum.inr i) (Sum.inr j)
  have hprod := ((hU ℂ (d → ℂ) {w}).1 (Fin g) (Fin g) (Fin g) _ _ hSan hDan).2 w rfl z
  have hdB : dG.toBlocks₁₂ = S * dG.toBlocks₂₂ := by
    have hcongr : entrywiseDirectionalDeriv ℂ (fun y => (gm y).toBlocks₁₂) w z =
        entrywiseDirectionalDeriv ℂ (fun y => sym (σ y) * (gm y).toBlocks₂₂) w z := by
      ext i j
      simp only [entrywiseDirectionalDeriv, of_apply]
      rw [Filter.EventuallyEq.fderiv_eq (hB.mono fun y hy => congrFun (congrFun hy i) j)]
    rw [hprod, matrixDeriv_sym_eq_zero hσ hz, Matrix.zero_mul, zero_add] at hcongr
    have h12 : dG.toBlocks₁₂ = entrywiseDirectionalDeriv ℂ (fun y => (gm y).toBlocks₁₂) w z := by ext i j; rfl
    have h22 : dG.toBlocks₂₂ = entrywiseDirectionalDeriv ℂ (fun y => (gm y).toBlocks₂₂) w z := by ext i j; rfl
    rw [h12, h22, hcongr]
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 hdet
  have hcol : G⁻¹ * fromRows S (1 : Pt g) * G.toBlocks₂₂ = fromRows (0 : Pt g) (1 : Pt g) := by
    have hrow : fromRows S (1 : Pt g) * G.toBlocks₂₂ = G * fromRows (0 : Pt g) (1 : Pt g) := by
      rw [mul_fromRows_zero_one, fromRows_mul, one_mul, hB0]
    rw [Matrix.mul_assoc, hrow, ← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hleft : (fromCols (0 : Pt g) (1 : Pt g) * G⁻¹ * fromRows S (1 : Pt g)) * G.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol, fromCols_mul_fromRows]
    simp
  have hright : G.toBlocks₂₂ * (fromCols (0 : Pt g) (1 : Pt g) * G⁻¹ * fromRows S (1 : Pt g)) = 1 :=
    mul_eq_one_comm.1 hleft
  have hkill : ev S (dG * G⁻¹) * G.toBlocks₂₂ = 0 := by
    simp only [ev]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol,
      mul_fromRows_zero_one, fromCols_mul_fromRows, hdB]
    simp
  calc ev S (dG * G⁻¹) = ev S (dG * G⁻¹) * (G.toBlocks₂₂ *
        (fromCols (0 : Pt g) (1 : Pt g) * G⁻¹ * fromRows S (1 : Pt g))) := by rw [hright, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hkill, Matrix.zero_mul]

end SiegelZilberPink.AxSchanuelOnArc
