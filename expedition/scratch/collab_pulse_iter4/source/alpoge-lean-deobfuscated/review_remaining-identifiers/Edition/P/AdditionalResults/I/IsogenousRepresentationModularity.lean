/- Reading edition
Proves cancellation and commutation facts for integer matrices with scalar products, and
transfers modularity of a Galois representation to a representation related by an isogeny.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.SiegelDataPowers
open Matrix
open Siegel2.ThetaAndLieBounds (ComplexSubfield)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem intCast_nsmul_one {R : Type} [Ring R] (δ : ℕ) : intMatrixCast4 R (δ • (1 : Matrix ι ι ℤ)) = (δ : R) • 1 := by
  ext i j; simp only [intMatrixCast4, map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp

theorem eq_of_smul_eq (base_input_of_profinite_integers : ProfiniteIntegerLaws) {m n : Type} {δ : ℕ} (hδ : 0 < δ) {A B : Matrix m n ProfiniteIntegers}
    (h : (δ : ProfiniteIntegers) • A = (δ : ProfiniteIntegers) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 : (δ : ProfiniteIntegers) * A i j = δ * B i j := congrFun (congrFun h i) j
  refine sub_eq_zero.1 (base_input_of_profinite_integers.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [zsmul_eq_mul, Int.cast_natCast, mul_sub, h1, sub_self]

theorem mul_eq_smul_one_comm {δ : ℕ} (hc : card κ = card ι) (hδ : 0 < δ) {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ}
    (h : T' * T = δ • 1) : T * T' = δ • 1 := by
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hq : ((δ : ℚ)⁻¹ • intMatrixCast4 ℚ T') * intMatrixCast4 ℚ T = 1 := by
    rw [Matrix.smul_mul, ← int_matrix_cast_mul, h, intCast_nsmul_one, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc.symm)).2 hq
  rw [Matrix.mul_smul, ← int_matrix_cast_mul] at h2
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  change intMatrixCast4 ℚ (T * T') = intMatrixCast4 ℚ (δ • 1)
  rw [intCast_nsmul_one]
  calc intMatrixCast4 ℚ (T * T') = (δ : ℚ) • ((δ : ℚ)⁻¹ • intMatrixCast4 ℚ (T * T')) := by
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    _ = (δ : ℚ) • 1 := by rw [h2]

theorem move {R : Type} [CommRing R] {δ : ℕ} {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ} (h1 : T' * T = δ • 1)
    (h2 : T * T' = δ • 1) {A : Matrix ι ι R} {B : Matrix κ κ R} (h : intMatrixCast4 R T * B = A * intMatrixCast4 R T) :
    (δ : R) • (B * intMatrixCast4 R T') = (δ : R) • (intMatrixCast4 R T' * A) := by
  calc (δ : R) • (B * intMatrixCast4 R T') = intMatrixCast4 R (T' * T) * B * intMatrixCast4 R T' := by
        rw [h1, intCast_nsmul_one]; simp only [Matrix.smul_mul, Matrix.one_mul]
    _ = intMatrixCast4 R T' * A * intMatrixCast4 R (T * T') := by
        rw [int_matrix_cast_mul, int_matrix_cast_mul, Matrix.mul_assoc (intMatrixCast4 R T'), h]; simp only [Matrix.mul_assoc]
    _ = (δ : R) • (intMatrixCast4 R T' * A) := by rw [h2, intCast_nsmul_one, Matrix.mul_smul, Matrix.mul_one]

theorem hasSiegelModel_of_isometric (base_input_of_profinite_integers : ProfiniteIntegerLaws) (k : ComplexSubfield) (L : LatticeRepresentationData (FixingAutomorphisms k) ι) (L' : LatticeRepresentationData (FixingAutomorphisms k) κ) (hi : IsometricMatch L' L) (hm : HasSiegelModel k L) :
    HasSiegelModel k L' := by
  obtain ⟨hc, T, hT, δ, hδ, T', hT'⟩ := hi
  have hTIntertwines : intMatrixCast4 ℝ T * L'.j = L.j * intMatrixCast4 ℝ T ∧
      ∀ s ∈ (⊤ : Subgroup (FixingAutomorphisms k)), intMatrixCast4 ProfiniteIntegers T * L'.ρ s = L.ρ s * intMatrixCast4 ProfiniteIntegers T := hT
  have hTPrime := mul_eq_smul_one_comm hc hδ hT'
  have hj' : intMatrixCast4 ℝ T' * L.j = L'.j * intMatrixCast4 ℝ T' :=
    ((smul_right_injective _ (by exact_mod_cast hδ.ne' : (δ : ℝ) ≠ 0)) (move hT' hTPrime hTIntertwines.1)).symm
  have hRhoIntertwine : ∀ s, intMatrixCast4 ProfiniteIntegers T' * L.ρ s = L'.ρ s * intMatrixCast4 ProfiniteIntegers T' := fun s =>
    (eq_of_smul_eq base_input_of_profinite_integers hδ (move hT' hTPrime (hTIntertwines.2 s (Subgroup.mem_top s)))).symm
  obtain ⟨h, τ, E, φ, hh, hs, hE, hPhiSpec, hj, hρ⟩ := hm
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e2 : intMatrixCast4 ℚ T * intMatrixCast4 ℚ T' = (δ : ℚ) • 1 := by rw [← int_matrix_cast_mul, hTPrime, intCast_nsmul_one]
  refine ⟨h, τ, ((δ : ℚ) ^ 2)⁻¹ • ((intMatrixCast4 ℚ T)ᵀ * E * intMatrixCast4 ℚ T), fun i => T' * φ i,
    hh.trans (by rw [hc]), hs, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hE]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_neg]
  · rw [← hPhiSpec]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [int_matrix_cast_mul, transpose_mul]
    calc (intMatrixCast4 ℚ (φ i))ᵀ * (intMatrixCast4 ℚ T')ᵀ * (((δ : ℚ) ^ 2)⁻¹ • ((intMatrixCast4 ℚ T)ᵀ * E * intMatrixCast4 ℚ T)) * (intMatrixCast4 ℚ T' * intMatrixCast4 ℚ (φ i))
        = ((δ : ℚ) ^ 2)⁻¹ • ((intMatrixCast4 ℚ (φ i))ᵀ * (intMatrixCast4 ℚ T * intMatrixCast4 ℚ T')ᵀ * E * (intMatrixCast4 ℚ T * intMatrixCast4 ℚ T') * intMatrixCast4 ℚ (φ i)) := by
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, transpose_smul, transpose_one]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
          rw [show ((δ : ℚ) ^ 2)⁻¹ * ((δ : ℚ) * (δ : ℚ)) = 1 by
            rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 h0)], one_smul]
  · intro i; dsimp only; rw [int_matrix_cast_mul, Matrix.mul_assoc, hj i, ← Matrix.mul_assoc, hj', Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, hu, hu2⟩ := hρ σ
    exact ⟨u, hu, fun i => by dsimp only; rw [int_matrix_cast_mul, Matrix.mul_assoc, hu2 i, ← Matrix.mul_assoc, hRhoIntertwine, Matrix.mul_assoc]⟩

end TorsionPoints2.P.SiegelDataPowers
