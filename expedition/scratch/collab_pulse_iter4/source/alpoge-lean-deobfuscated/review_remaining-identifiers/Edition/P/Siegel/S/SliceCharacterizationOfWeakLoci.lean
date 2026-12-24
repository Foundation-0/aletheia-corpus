/- Reading edition
Uses polynomial expressions for matrix inverses and anticommutation identities for complex
structures to show a point lies in a compatible locus exactly when its Cayley coordinate
lies in the slice.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.T.TraceFormProjectionStructure
import P.Siegel.C.CayleyChartsOnSiegelSpace
import P.Siegel.S.SubalgebraGradientModelAssembly
import P.Siegel.P.PolynomialRecoveryFromCayleyTransform
set_option autoImplicit false

namespace Siegel2
open Matrix Polynomial

section Algebra
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma inv_eq_aeval_poly (M : Matrix n n ℝ) (h : IsUnit M.det) :
    ∃ p : ℝ[X], M⁻¹ = aeval M p := by
  have hc : M.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have hDetCharpoly := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, mul_zero] at hDetCharpoly
    exact h.ne_zero hDetCharpoly
  have h2 : aeval M (X * M.charpoly.divX + C (M.charpoly.coeff 0)) = 0 := by
    rw [X_mul_divX_add]; exact Matrix.aeval_self_charpoly M
  simp only [map_add, map_mul, aeval_X, aeval_C] at h2
  refine ⟨-C (M.charpoly.coeff 0)⁻¹ * M.charpoly.divX, Matrix.inv_eq_right_inv ?_⟩
  rw [map_mul, map_neg, aeval_C, Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul,
    mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left h2, Algebra.algebraMap_eq_smul_one, smul_neg,
    neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma mul_aeval_mul_mem_of_bracket_closed (V : Submodule ℝ (Matrix n n ℝ)) {J₀ Y : Matrix n n ℝ}
    (hBracket7 : ∀ a ∈ V, ∀ b ∈ V, a * b - b * a ∈ V) (hIndexJ : ∀ a ∈ V, J₀ * a - a * J₀ ∈ V)
    (hY : Y ∈ V) (hanti : J₀ * Y + Y * J₀ = 0) (p : ℝ[X]) : Y * aeval Y p * J₀ ∈ V := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hPowMem : ∀ k : ℕ, Y ^ (k + 1) * J₀ ∈ V := by
    intro k
    induction k with
    | zero =>
      have h := hIndexJ Y hY
      rw [hJY, ← neg_add', ← two_smul ℝ, ← smul_neg] at h
      simpa using (V.smul_mem_iff two_ne_zero).mp h
    | succ k ih =>
      have h := hBracket7 Y hY _ ih
      have hc : Y ^ (k + 1) * J₀ * Y = -(Y ^ (k + 2) * J₀) := by
        rw [mul_assoc, hJY, mul_neg, ← mul_assoc, ← pow_succ]
      rw [hc, sub_neg_eq_add, ← mul_assoc, ← pow_succ', ← two_smul ℝ] at h
      exact (V.smul_mem_iff two_ne_zero).mp h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul]; exact V.add_mem hp hq
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      smul_mul_assoc, ← pow_succ']
    exact V.smul_mem a (hPowMem k)


private lemma commute_inv_one_sub_sq {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) : J₀ * (1 - Y * Y)⁻¹ = (1 - Y * Y)⁻¹ * J₀ := by
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hWr : W * (1 - Y * Y) = 1 := nonsing_inv_mul _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hJComm : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hJY, neg_mul, mul_assoc, hJY, mul_neg,
      neg_neg, mul_assoc]
  calc J₀ * W = W * (1 - Y * Y) * J₀ * W := by rw [hWr, one_mul]
    _ = W * (J₀ * (1 - Y * Y)) * W := by rw [hJComm]; simp only [mul_assoc]
    _ = W * J₀ * ((1 - Y * Y) * W) := by simp only [mul_assoc]
    _ = W * J₀ := by rw [hWl, mul_one]

private lemma complex_structure_difference_formula {J J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hIndexJ : J * (1 + Y) = (1 + Y) * J₀) (hu : IsUnit (1 - Y * Y).det) :
    J - J₀ = (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ := by
  have hJProperty := commute_inv_one_sub_sq hanti hu
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have e1 : J = (1 + Y) * (J₀ * (1 - Y)) * W := by
    calc J = J * ((1 + Y) * (1 - Y) * W) := by
          rw [show (1 + Y) * (1 - Y) = 1 - Y * Y by noncomm_ring, hWl, mul_one]
      _ = J * (1 + Y) * (1 - Y) * W := by simp only [mul_assoc]
      _ = (1 + Y) * (J₀ * (1 - Y)) * W := by rw [hIndexJ]; simp only [mul_assoc]
  have e2 : J₀ * (1 - Y) = (1 + Y) * J₀ := by
    rw [mul_sub, mul_one, hJY, add_mul, one_mul, sub_neg_eq_add]
  have hWRel : (1 + Y) * ((1 + Y) * J₀) * W - J₀ =
      (1 + Y) * ((1 + Y) * J₀) * W - (1 - Y * Y) * W * J₀ := by rw [hWl, one_mul]
  rw [e1, e2, hWRel, mul_assoc (1 + Y) _ W, mul_assoc (1 + Y) J₀ W, hJProperty, two_smul]
  noncomm_ring

private lemma difference_symmetrization_identity {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) (hu : IsUnit (1 - Y * Y).det) :
    (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ +
        J₀ * ((2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀) * J₀ =
      (2 : ℝ) • ((2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀) := by
  have hJProperty := commute_inv_one_sub_sq hanti hu
  set W := (1 - Y * Y)⁻¹
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hY' : ∀ X, J₀ * (Y * X) = -(Y * (J₀ * X)) := fun X => by
    rw [← mul_assoc, hJY, neg_mul, mul_assoc]
  have hW' : ∀ X, J₀ * (W * X) = W * (J₀ * X) := fun X => by
    rw [← mul_assoc, hJProperty, mul_assoc]
  simp only [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hY', hW', hJ₀,
    mul_neg, neg_mul, neg_neg, mul_one, smul_add, smul_neg]
  module

private lemma scaled_cayley_anticommutes {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) :
    J₀ * ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) + (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀ = 0 := by
  have hJProperty := commute_inv_one_sub_sq hanti hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hJY, neg_mul, mul_assoc,
    hJProperty, mul_assoc, ← smul_add, neg_add_cancel, smul_zero]

private lemma bracket_anticommuting_eq_two_smul {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) : J₀ * (Y * J₀) - Y * J₀ * J₀ = (2 : ℝ) • Y := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [← mul_assoc, hJY, neg_mul, mul_assoc, hJ₀, two_smul]; noncomm_ring

end Algebra

variable {g : ℕ}


private lemma commutator_mem_realSpan2 {𝔩 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ) :
    ∀ Y ∈ project2 𝔩, hcLe2 τ * Y - Y * hcLe2 τ ∈ project2 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have := add_mem hx hy
    rwa [show hcLe2 τ * x - x * hcLe2 τ + (hcLe2 τ * y - y * hcLe2 τ) = hcLe2 τ * (x + y) - (x + y) * hcLe2 τ by
      noncomm_ring] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at this

private lemma metric_mul_isSymm_of_anticommute {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {Y : MatrixFamily g ℝ} (hY : IsInfinitesimallySymplectic Y)
    (hanti : hcLe2 τ * Y + Y * hcLe2 τ = 0) : (extendModuli τ * Y).IsSymm := by
  obtain ⟨-, hC, -⟩ := (complex_structure_properties g).1 τ hτ
  unfold IsInfinitesimallySymplectic at hY hC
  have hYAnti : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left hY
  have hCAnti : (hcLe2 τ)ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * hcLe2 τ) := eq_neg_of_add_eq_zero_left hC
  have hYCAnti : Y * hcLe2 τ = -(hcLe2 τ * Y) := eq_neg_of_add_eq_zero_right hanti
  unfold IsSymm extendModuli
  rw [transpose_mul, transpose_neg, transpose_mul, J_transpose]
  calc Yᵀ * -((hcLe2 τ)ᵀ * -J (Fin g) ℝ) = Yᵀ * ((hcLe2 τ)ᵀ * J (Fin g) ℝ) := by simp
    _ = -(Yᵀ * J (Fin g) ℝ * hcLe2 τ) := by rw [hCAnti]; noncomm_ring
    _ = J (Fin g) ℝ * (Y * hcLe2 τ) := by rw [hYAnti]; noncomm_ring
    _ = -(J (Fin g) ℝ * hcLe2 τ) * Y := by rw [hYCAnti]; noncomm_ring

theorem mem_locus_iff_coordinate_mem_slice : MemSubvarietyIffCoordInSlice := by
  intro g 𝔩 τ₀ hN τ hτ
  have hTauMem : τ₀ ∈ siegelProof g := hN.1
  obtain ⟨matrixQ, hQSpec21, hQ, -⟩ := (complex_structure_properties g).1 τ₀ hTauMem
  obtain ⟨hs, hTauSlice⟩ := (cayley_chart_properties g τ₀ hTauMem).1 τ hτ
  have h7 := subalgebra_gradient_models g τ₀ hTauMem
  set s := co τ₀ τ with hsDef2
  set Y := realSliceMatrix τ₀ s with hY6
  have hsymm : s.IsSymm := hs.1
  obtain ⟨hSymm, hAntiComm⟩ := h7.1 s hsymm
  have hanti : hcLe2 τ₀ * Y + Y * hcLe2 τ₀ = 0 := by simpa [anticommutingSubmodule] using hAntiComm
  obtain ⟨hint, hpos⟩ := h7.2.2.1 s hs
  rw [hTauSlice] at hint
  have hSliceIff : s ∈ slice 𝔩 τ₀ ↔ Y ∈ project2 𝔩 := by
    rw [((h7.2.2.2 𝔩 hN).1 s)]; simp [hsymm, hY6]
  have hu : IsUnit (1 - Y * Y).det := by
    have := hpos.det_pos.ne'
    rw [det_mul] at this
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul this)
  have hBracket7 := ((estimates3 g).2.2 𝔩).2.2.1
  have hIndexJ := commutator_mem_realSpan2 hN
  have hD := complex_structure_difference_formula hanti hint hu
  rw [hSliceIff]
  simp only [lieLocus, Set.mem_ofPred_eq, hτ, true_and, hD]
  constructor
  · intro hmem
    have hconj := (projection_structure_bounds g 𝔩 τ₀ hN).1 _ hmem
    have h1 := difference_symmetrization_identity hanti matrixQ hu
    have hCayleyMem : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * hcLe2 τ₀ ∈ project2 𝔩 := by
      have := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ hmem hconj)
      rw [h1, smul_smul] at this
      simpa using this
    have ha₁ := scaled_cayley_anticommutes hanti hu
    have hCayleyMem2 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ ∈ project2 𝔩 := by
      have := hIndexJ _ hCayleyMem
      rw [bracket_anticommuting_eq_two_smul ha₁ matrixQ] at this
      simpa using (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
    obtain ⟨q, hq⟩ := polynomial_recovery_of_cayley (SymplecticIndex g) (extendModuli τ₀) Y hQ (metric_mul_isSymm_of_anticommute hTauMem hSymm hanti) hpos
    have hYCMem : Y * hcLe2 τ₀ ∈ project2 𝔩 := by
      have := mul_aeval_mul_mem_of_bracket_closed _ hBracket7 hIndexJ hCayleyMem2 ha₁ q
      rwa [← hq] at this
    have := hIndexJ _ hYCMem
    rw [bracket_anticommuting_eq_two_smul hanti matrixQ] at this
    exact (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
  · intro hmem
    obtain ⟨p, hp⟩ := inv_eq_aeval_poly _ hu
    have := mul_aeval_mul_mem_of_bracket_closed _ hBracket7 hIndexJ hmem hanti (C 2 * (1 + X) * p.comp (1 - X * X))
    convert this using 1
    simp only [map_mul, map_add, map_one, aeval_X, aeval_C, aeval_comp, map_sub, hp]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, add_mul, mul_one, mul_assoc, smul_add]

end Siegel2
