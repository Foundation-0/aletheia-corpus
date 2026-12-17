/- Reading edition
Proves determinant monotonicity for positive semidefinite perturbations with equality
characterization and injectivity from full column rank, then combines these to establish
the admissibility inequality for Gram determinants along a disc.
-/

import Mathlib
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix

theorem exists_gram_factor {j : ℕ} (T : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosSemidef) :
    ∃ F : Matrix (Fin j) (Fin j) ℝ, Fᵀ * F = T := by
  classical
  have hspec := hT.1.spectral_theorem
  set U : Matrix (Fin j) (Fin j) ℝ := (hT.1.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  set Dg : Matrix (Fin j) (Fin j) ℝ := diagonal (fun i => √(hT.1.eigenvalues i)) with hKey
  have hst : (star U)ᵀ = U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have hDgSq : Dg * Dg = diagonal (RCLike.ofReal ∘ hT.1.eigenvalues) := by
    rw [hKey, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hT.eigenvalues_nonneg i)]
  refine ⟨Dg * star U, ?_⟩
  conv_rhs => rw [hspec]
  rw [Unitary.conjStarAlgAut_apply, transpose_mul, hst, hKey, diagonal_transpose, ← hKey]
  rw [← hDgSq]
  simp only [Matrix.mul_assoc]
  rfl

theorem one_le_det_one_add {j : ℕ} (W : Matrix (Fin j) (Fin j) ℝ) (hW : W.PosSemidef) :
    1 ≤ (1 + W).det ∧ ((1 + W).det ≤ 1 → W = 0) := by
  classical
  have hH : (1 + W).IsHermitian := (PosSemidef.one.add hW).isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin j) (Fin j) ℝ := (hH.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  have hStarMul : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set L : Fin j → ℝ := hH.eigenvalues with hL
  have hD : star U * (1 + W) * U = diagonal (RCLike.ofReal ∘ L) := by
    rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [hStarMul, Matrix.mul_one, ← Matrix.mul_assoc, hStarMul, Matrix.one_mul]
  have hConj : star U * W * U = diagonal (RCLike.ofReal ∘ L) - 1 := by
    rw [← hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hStarMul]
    abel
  have hDiagPSD : (diagonal (RCLike.ofReal ∘ L) - 1 : Matrix (Fin j) (Fin j) ℝ).PosSemidef := by
    rw [← hConj]
    have h1 := hW.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] at h1
  have hLGeOne : ∀ i, 1 ≤ L i := fun i => by
    have h1 := hDiagPSD.diag_nonneg (i := i)
    simp [diagonal, one_apply] at h1
    linarith
  have hDetEq10 : (1 + W).det = ∏ i, L i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [hL]
  constructor
  · rw [hDetEq10]
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i, L i := by
        first
        | exact Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => hLGeOne i)
        | (gcongr with i _; exact hLGeOne i)
  · intro hle
    rw [hDetEq10] at hle
    have hLEqOne : ∀ i, L i = 1 := by
      intro i
      have h1 : L i * ∏ k ∈ Finset.univ.erase i, L k = ∏ k, L k := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      have h2 : (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase i, L k := by
        calc (1 : ℝ) = ∏ _k ∈ Finset.univ.erase i, (1 : ℝ) := by simp
          _ ≤ ∏ k ∈ Finset.univ.erase i, L k := by
            first
            | exact Finset.prod_le_prod₀ (fun k _ => zero_le_one) (fun k _ => hLGeOne k)
            | (gcongr with k _; exact hLGeOne k)
      have h3 := hLGeOne i
      nlinarith
    have hdiag : diagonal (RCLike.ofReal ∘ L) = (1 : Matrix (Fin j) (Fin j) ℝ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [hLEqOne i]
    have h0 : star U * W * U = 0 := by rw [hConj, hdiag, sub_self]
    calc W = U * (star U * W * U) * star U := by
          simp only [Matrix.mul_assoc]
          rw [hUU', Matrix.mul_one, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

theorem det_le_det_add {j : ℕ} (T Z : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosDef) (hDataZ : Z.PosSemidef) :
    T.det ≤ (T + Z).det ∧ ((T + Z).det ≤ T.det → Z = 0) := by
  classical
  obtain ⟨F, hF⟩ := exists_gram_factor T hT.posSemidef
  have hTDetPos : 0 < T.det := hT.det_pos
  have hFDetNe : F.det ≠ 0 := by
    intro h
    have h1 : T.det = 0 := by rw [← hF, det_mul, det_transpose, h, mul_zero]
    linarith
  have hFDetUnit : IsUnit F.det := isUnit_iff_ne_zero.2 hFDetNe
  have hW : ((F⁻¹)ᵀ * Z * F⁻¹).PosSemidef := by
    have h1 := hDataZ.conjTranspose_mul_mul_same F⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hZ' : Z = Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [show Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F = (Fᵀ * (F⁻¹)ᵀ) * Z * (F⁻¹ * F) by simp only [Matrix.mul_assoc]]
    rw [← transpose_mul, Matrix.nonsing_inv_mul _ hFDetUnit, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hSumFactor : T + Z = Fᵀ * (1 + (F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hF, ← hZ']
  have hDetEq10 : (T + Z).det = T.det * (1 + (F⁻¹)ᵀ * Z * F⁻¹).det := by
    rw [hSumFactor, det_mul, det_mul, ← hF, det_mul, det_transpose]
    ring
  obtain ⟨h1, h2⟩ := one_le_det_one_add _ hW
  constructor
  · rw [hDetEq10]
    nlinarith
  · intro hle
    rw [hDetEq10] at hle
    have h3 : (1 + (F⁻¹)ᵀ * Z * F⁻¹).det ≤ 1 := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      nlinarith
    rw [hZ', h2 h3, Matrix.mul_zero, Matrix.zero_mul]

theorem mulVec_injective_of_rank {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (hB : B.rank = j) : Function.Injective B.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = j := hB
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 := by omega
  have h4 : LinearMap.ker B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h3
  have h5 := LinearMap.ker_eq_bot.1 h4
  exact h5

theorem admissibility_along_disc2 : AdmissibilityAlongDisc := by
  classical
  intro n j Q S B hQ hP hB
  have hBAux := mulVec_injective_of_rank B hB
  have hQSymm : Qᵀ = Q := by
    have h1 := hQ.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have hQSSymm : (Q * S)ᵀ = Q * S := by
    have h1 := hP.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have hQDetUnit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hQSDetUnit : IsUnit (Q * S).det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have hPi : (Q * S)⁻¹.PosDef := hP.inv
  have hInvSymm2 : ((Q * S)⁻¹)ᵀ = (Q * S)⁻¹ := by rw [transpose_nonsing_inv, hQSSymm]
  have hX : (Bᵀ * (Q * S) * B).PosDef := by
    have h1 := hP.conjTranspose_mul_mul_same hBAux
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hM : (Bᵀ * Q * B).PosDef := by
    have h1 := hQ.conjTranspose_mul_mul_same hBAux
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hXSymm : (Bᵀ * (Q * S) * B)ᵀ = Bᵀ * (Q * S) * B := by
    have h1 := hX.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have hMSymm : (Bᵀ * Q * B)ᵀ = Bᵀ * Q * B := by
    have h1 := hM.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have hXDetUnit : IsUnit (Bᵀ * (Q * S) * B).det := (Matrix.isUnit_iff_isUnit_det _).1 hX.isUnit
  have hMDetUnit : IsUnit (Bᵀ * Q * B).det := (Matrix.isUnit_iff_isUnit_det _).1 hM.isUnit
  have hXInvPD : (Bᵀ * (Q * S) * B)⁻¹.PosDef := hX.inv
  have hConjInvSymm : ((Bᵀ * (Q * S) * B)⁻¹)ᵀ = (Bᵀ * (Q * S) * B)⁻¹ := by rw [transpose_nonsing_inv, hXSymm]
  have hMInj : Function.Injective (Bᵀ * Q * B).mulVec := Matrix.mulVec_injective_iff_isUnit.2 hM.isUnit
  have hQSInv : Q * S⁻¹ = Q * (Q * S)⁻¹ * Q := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQDetUnit, Matrix.mul_one]
  set P := Q * S with hPEq
  set X := Bᵀ * P * B with hXDef16
  set M := Bᵀ * Q * B with hMDef
  set D := Q * B - P * B * X⁻¹ * M with hD
  have hDTranspose : Dᵀ = Bᵀ * Q - M * (X⁻¹ * (Bᵀ * P)) := by
    rw [hD]
    simp only [transpose_sub, transpose_mul, hMSymm, hConjInvSymm, hQSSymm, hQSymm, transpose_transpose, Matrix.mul_assoc]
  have hBPB : ∀ K : Matrix (Fin j) (Fin j) ℝ, Bᵀ * (P * (B * K)) = X * K := by
    intro K; rw [hXDef16]; simp only [Matrix.mul_assoc]
  have hBQB : ∀ K : Matrix (Fin j) (Fin j) ℝ, Bᵀ * (Q * (B * K)) = M * K := by
    intro K; rw [hMDef]; simp only [Matrix.mul_assoc]
  have hMEq : Bᵀ * (Q * B) = M := by rw [hMDef, Matrix.mul_assoc]
  have hY : Bᵀ * (Q * S⁻¹) * B = M * X⁻¹ * M + Dᵀ * P⁻¹ * D := by
    rw [hQSInv, hDTranspose, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ hQSDetUnit, Matrix.mul_nonsing_inv_cancel_left _ _ hQSDetUnit]
    rw [hBPB, hBQB, hMEq, Matrix.nonsing_inv_mul_cancel_left _ _ hXDetUnit]
    abel
  have hSandwichPosDef : (M * X⁻¹ * M).PosDef := by
    have h1 := hXInvPD.conjTranspose_mul_mul_same hMInj
    rwa [conjTranspose_eq_transpose_of_trivial, hMSymm] at h1
  have hDPDPSD : (Dᵀ * P⁻¹ * D).PosSemidef := by
    have h1 := hPi.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  obtain ⟨hEqCase, hEqImplies⟩ := det_le_det_add _ _ hSandwichPosDef hDPDPSD
  have hInvDetMul : X⁻¹.det * X.det = 1 := by rw [← det_mul, Matrix.nonsing_inv_mul _ hXDetUnit, det_one]
  have hDetMXM : (M * X⁻¹ * M).det * X.det = M.det ^ 2 := by
    rw [det_mul, det_mul]
    calc M.det * X⁻¹.det * M.det * X.det = M.det ^ 2 * (X⁻¹.det * X.det) := by ring
      _ = M.det ^ 2 := by rw [hInvDetMul, mul_one]
  have hXDetPos : 0 < X.det := hX.det_pos
  unfold hRelation3
  rw [hY]
  constructor
  · calc M.det ^ 2 = X.det * (M * X⁻¹ * M).det := by rw [← hDetMXM]; ring
      _ ≤ X.det * (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det := mul_le_mul_of_nonneg_left hEqCase hXDetPos.le
  · intro hle
    have h1 : (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det ≤ (M * X⁻¹ * M).det := by
      have h2 : X.det * (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det ≤ X.det * (M * X⁻¹ * M).det := by
        rw [mul_comm X.det (M * X⁻¹ * M).det, hDetMXM]
        exact hle
      exact le_of_mul_le_mul_left h2 hXDetPos
    have hDZero := hEqImplies h1
    have hDMulVecZero : ∀ v, D *ᵥ v = 0 := by
      intro v
      by_contra hNonzero
      have hpos := hPi.dotProduct_mulVec_pos hNonzero
      have h3 : star (D *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ (D *ᵥ v)) = v ⬝ᵥ ((Dᵀ * P⁻¹ * D) *ᵥ v) := by
        rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v Dᵀ, vecMul_transpose]
      rw [h3, hDZero, zero_mulVec, dotProduct_zero] at hpos
      exact lt_irrefl _ hpos
    have hD0 : D = 0 := by
      ext i k
      have h4 := congrFun (hDMulVecZero (Pi.single k 1)) i
      simpa [mulVec, dotProduct, Pi.single_apply] using h4
    have hQBEq : Q * B = P * B * X⁻¹ * M := by
      rw [hD, sub_eq_zero] at hD0
      exact hD0
    have hB' : B = S * B * (X⁻¹ * M) := by
      have h5 : Q⁻¹ * (Q * B) = Q⁻¹ * (P * B * X⁻¹ * M) := by rw [hQBEq]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hQDetUnit, hPEq] at h5
      calc B = Q⁻¹ * (Q * S * B * X⁻¹ * M) := h5
        _ = S * B * (X⁻¹ * M) := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ hQDetUnit]
    have hKu : IsUnit (X⁻¹ * M).det := by
      rw [det_mul]
      exact (Matrix.isUnit_nonsing_inv_det _ hXDetUnit).mul hMDetUnit
    refine ⟨(X⁻¹ * M)⁻¹, ?_⟩
    calc S * B = S * B * ((X⁻¹ * M) * (X⁻¹ * M)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hKu, Matrix.mul_one]
      _ = (S * B * (X⁻¹ * M)) * (X⁻¹ * M)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B * (X⁻¹ * M)⁻¹ := by rw [← hB']

end PureShimura2.SubdataAndModularForms
