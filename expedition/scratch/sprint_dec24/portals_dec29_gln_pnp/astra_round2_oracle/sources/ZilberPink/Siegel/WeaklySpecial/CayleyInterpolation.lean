import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
set_option autoImplicit false

namespace SiegelZilberPink

open Matrix Polynomial

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma aeval_conj {P P' : Matrix κ κ ℝ} (h₁ : P' * P = 1) (h₂ : P * P' = 1)
    (A : Matrix κ κ ℝ) (p : ℝ[X]) : aeval (P * A * P') p = P * aeval A p * P' := by
  let u : (Matrix κ κ ℝ)ˣ := ⟨P, P', h₂, h₁⟩
  have := Polynomial.aeval_algHom_apply
    (MulSemiringAction.toAlgHom ℝ (Matrix κ κ ℝ) (ConjAct.toConjAct u)) A p
  simpa [ConjAct.units_smul_def, u] using this

private lemma aeval_diagonal (d : κ → ℝ) (p : ℝ[X]) :
    aeval (diagonal d) p = diagonal fun i => p.eval (d i) := by
  have := Polynomial.aeval_algHom_apply (diagonalAlgHom ℝ : (κ → ℝ) →ₐ[ℝ] Matrix κ κ ℝ) d p
  simpa [aeval_pi_apply] using this

private lemma exists_transpose_mul_self {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    ∃ R R' : Matrix κ κ ℝ, R' * R = 1 ∧ R * R' = 1 ∧ Rᵀ * R = Q := by
  set U : Matrix κ κ ℝ := (hQ.isHermitian.eigenvectorUnitary : Matrix κ κ ℝ)
  set e := hQ.isHermitian.eigenvalues
  have he : ∀ i, 0 < e i := hQ.eigenvalues_pos
  have hQ' : Q = U * diagonal e * Uᵀ := by
    have := hQ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, U, e] using this
  have hU₁ : Uᵀ * U = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, U] using
      Unitary.coe_star_mul_self hQ.isHermitian.eigenvectorUnitary
  have hU₂ : U * Uᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, U] using
      Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
  have hs₁ : diagonal (fun i => (√(e i))⁻¹) * diagonal (fun i => √(e i)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (Real.sqrt_pos.2 (he i)).ne')
  have hs₂ : diagonal (fun i => √(e i)) * diagonal (fun i => (√(e i))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (Real.sqrt_pos.2 (he i)).ne')
  have hs₃ : diagonal (fun i => √(e i)) * diagonal (fun i => √(e i)) = diagonal e := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (he i).le)
  refine ⟨diagonal (fun i => √(e i)) * Uᵀ, U * diagonal (fun i => (√(e i))⁻¹), ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), hs₁, Matrix.one_mul, hU₂]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU₁, Matrix.one_mul, hs₂]
  · rw [transpose_mul, transpose_transpose, diagonal_transpose, hQ', Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal _), hs₃, Matrix.mul_assoc]

private lemma exists_diagonal_conj {S : Matrix κ κ ℝ} (hS : S.IsHermitian) :
    ∃ (V V' : Matrix κ κ ℝ) (d : κ → ℝ), V' * V = 1 ∧ V * V' = 1 ∧ S = V * diagonal d * V' := by
  refine ⟨(hS.eigenvectorUnitary : Matrix κ κ ℝ), (hS.eigenvectorUnitary : Matrix κ κ ℝ)ᵀ,
    hS.eigenvalues, ?_, ?_, ?_⟩
  · simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hS.eigenvectorUnitary
  · simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hS.eigenvectorUnitary
  · have := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

private lemma mem_Ioo_of_posDef {Q Y P P' : Matrix κ κ ℝ} {d : κ → ℝ} (h₁ : P' * P = 1)
    (hY : Y = P * diagonal d * P') (hQ : Q.PosDef) (hpos : (Q * (1 - Y * Y)).PosDef) (i : κ) :
    d i ∈ Set.Ioo (-1 : ℝ) 1 := by
  set v : κ → ℝ := P *ᵥ Pi.single i 1 with hv
  have hv₀ : v ≠ 0 := by
    intro h
    have : P' *ᵥ v = Pi.single i 1 := by rw [hv, mulVec_mulVec, h₁, one_mulVec]
    rw [h, mulVec_zero] at this
    simpa using congrFun this i
  have hYv : Y *ᵥ v = d i • v := by
    rw [hY, hv, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h₁, Matrix.mul_one,
      ← mulVec_mulVec, diagonal_mulVec_single, mul_one, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hWv : (1 - Y * Y) *ᵥ v = (1 - d i * d i) • v := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hYv, mulVec_smul, hYv, smul_smul, sub_smul, one_smul]
  have hQv := hQ.dotProduct_mulVec_pos hv₀
  have hWpos := hpos.dotProduct_mulVec_pos hv₀
  rw [← mulVec_mulVec, hWv, mulVec_smul, dotProduct_smul, smul_eq_mul] at hWpos
  have h : 0 < 1 - d i * d i := pos_of_mul_pos_left hWpos hQv.le
  constructor <;> nlinarith

private lemma exists_poly_of_diagonal {Y P P' : Matrix κ κ ℝ} {d : κ → ℝ} (h₁ : P' * P = 1)
    (h₂ : P * P' = 1) (hY : Y = P * diagonal d * P') (hd : ∀ i, d i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ q : ℝ[X], Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q := by
  have conj_mul : ∀ A B : Matrix κ κ ℝ, (P * A * P') * (P * B * P') = P * (A * B) * P' := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P' P, h₁, Matrix.one_mul]
  have hw : ∀ i, 0 < 1 - d i * d i := fun i => by nlinarith [(hd i).1, (hd i).2]
  have hW : 1 - Y * Y = P * diagonal (fun i => 1 - d i * d i) * P' := by
    have hdiag : (diagonal fun i => 1 - d i * d i) = 1 - diagonal fun i => d i * d i := by
      ext a b
      by_cases h : a = b <;> simp [h]
    rw [hY, conj_mul, diagonal_mul_diagonal, hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      h₂]
  have hWinv : (1 - Y * Y)⁻¹ = P * diagonal (fun i => (1 - d i * d i)⁻¹) * P' := by
    rw [hW]
    apply inv_eq_left_inv
    rw [conj_mul, diagonal_mul_diagonal,
      show (diagonal fun i => (1 - d i * d i)⁻¹ * (1 - d i * d i)) = 1 by
        rw [← diagonal_one]; exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hw i).ne'),
      Matrix.mul_one, h₂]
  set μ : κ → ℝ := fun i => 2 * d i * (1 - d i * d i)⁻¹
  have hZ : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ = P * diagonal μ * P' := by
    rw [hWinv, hY, show (2 : ℝ) • (P * diagonal d * P') = P * ((2 : ℝ) • diagonal d) * P' by
      rw [Matrix.mul_smul, Matrix.smul_mul], conj_mul]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h, μ, mul_assoc]
  let r : ℝ → ℝ := fun m => (1 + √(1 + m ^ 2))⁻¹
  have hkey : ∀ i, μ i * r (μ i) = d i := by
    intro i
    obtain ⟨u, hu, hu₀⟩ : ∃ u, (1 - d i * d i) * u = 1 ∧ 0 ≤ u :=
      ⟨(1 - d i * d i)⁻¹, mul_inv_cancel₀ (hw i).ne', inv_nonneg.2 (hw i).le⟩
    have hμi : μ i = 2 * d i * u := by
      simp only [μ, inv_eq_of_mul_eq_one_right hu]
    have hsq : √(1 + μ i ^ 2) = (1 + d i * d i) * u := by
      rw [hμi, show 1 + (2 * d i * u) ^ 2 = ((1 + d i * d i) * u) ^ 2 by
        linear_combination (-((1 - d i * d i) * u) - 1) * hu]
      exact Real.sqrt_sq (mul_nonneg (by nlinarith [mul_self_nonneg (d i)]) hu₀)
    have hu' : 2 * u ≠ 0 := by
      rintro h
      rw [show u = 0 by linarith, mul_zero] at hu
      exact zero_ne_one hu
    simp only [r]
    rw [hsq, show 1 + (1 + d i * d i) * u = 2 * u by linear_combination -hu, hμi,
      show 2 * d i * u = d i * (2 * u) by ring, mul_assoc, mul_inv_cancel₀ hu', mul_one]
  obtain ⟨q, hq⟩ : ∃ q : ℝ[X], ∀ i, q.eval (μ i) = r (μ i) := by
    refine ⟨Lagrange.interpolate (Finset.univ.image μ) id r, fun i => ?_⟩
    have h := Lagrange.eval_interpolate_at_node (s := Finset.univ.image μ) (v := id) r
      (Set.injOn_id _) (Finset.mem_image_of_mem μ (Finset.mem_univ i))
    exact h
  refine ⟨q, ?_⟩
  rw [hZ, aeval_conj h₁ h₂, aeval_diagonal, conj_mul, diagonal_mul_diagonal]
  conv_lhs => rw [hY]
  rw [show (diagonal fun i => μ i * eval (μ i) q) = diagonal d from
    congrArg diagonal (funext fun i => by rw [hq, hkey])]

theorem cayley_transform_interpolation : L8a := by
  intro κ _ _ Q Y hQ hQY hpos
  obtain ⟨R, R', h₁, h₂, hRQ⟩ := exists_transpose_mul_self hQ
  have hQt : Qᵀ = Q := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hcomm : Yᵀ * (Rᵀ * R) = Rᵀ * R * Y := by
    have := hQY.eq
    rw [transpose_mul, hQt] at this
    rw [hRQ, this]
  have hS : (R * Y * R').IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    calc (R * Y * R')ᵀ = R'ᵀ * (Yᵀ * (Rᵀ * R)) * R' := by
          simp only [transpose_mul, Matrix.mul_assoc, h₂, Matrix.mul_one]
      _ = (R * R')ᵀ * (R * Y * R') := by
          rw [hcomm, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = R * Y * R' := by rw [h₂, transpose_one, Matrix.one_mul]
  obtain ⟨V, V', d, h₃, h₄, hSd⟩ := exists_diagonal_conj hS
  have hY : Y = (R' * V) * diagonal d * (V' * R) := by
    calc Y = R' * (R * Y * R') * R := by
          simp only [← Matrix.mul_assoc, h₁, Matrix.one_mul]
          simp only [Matrix.mul_assoc, h₁, Matrix.mul_one]
      _ = (R' * V) * diagonal d * (V' * R) := by rw [hSd]; simp only [Matrix.mul_assoc]
  have hP₁ : (V' * R) * (R' * V) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h₂, Matrix.one_mul, h₃]
  have hP₂ : (R' * V) * (V' * R) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h₄, Matrix.one_mul, h₁]
  exact exists_poly_of_diagonal hP₁ hP₂ hY (mem_Ioo_of_posDef hP₁ hY hQ hpos)

end SiegelZilberPink
