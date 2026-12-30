import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

private theorem mulVec_real_injective_of_injective {p : Type} [Fintype p] {r : ℕ}
    (B : Matrix p (Fin r) ℤ) (hB : Function.Injective B.mulVec) :
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := by
  have hG : (Bᵀ * B).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv
    have h1 : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
      have h2 : v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = 0 := by rw [hGv, dotProduct_zero]
      rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h2
    have h3 : B *ᵥ v = 0 := dotProduct_self_eq_zero.mp h1
    exact hB (by rw [h3, Matrix.mulVec_zero])
  have hGR : ((B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have h4 : (B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)
        = (Bᵀ * B).map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [h4, ← Int.cast_det]
    exact_mod_cast hG
  intro v w hvw
  have h5 : B.map (Int.cast : ℤ → ℝ) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  have h6 : ((B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)) *ᵥ (v - w) = 0 := by
    rw [← Matrix.mulVec_mulVec, h5, Matrix.mulVec_zero]
  by_contra hne
  exact hGR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v - w, sub_ne_zero.mpr hne, h6⟩)

theorem exists_integer_basis_matrix_addSubgroup : K4a := by
  intro p _ _ Λ
  obtain ⟨r, bN⟩ := Submodule.basisOfPid (Pi.basisFun ℤ p) Λ
  let B : Matrix p (Fin r) ℤ := Matrix.of fun i j => (bN j : p → ℤ) i
  have hBc : ∀ c : Fin r → ℤ, B *ᵥ c = ((bN.equivFun.symm c : Λ) : p → ℤ) := by
    intro c
    ext i
    simp [B, Module.Basis.equivFun_symm_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      mul_comm]
  have hBinj : Function.Injective B.mulVec := by
    intro c d h
    rw [hBc, hBc] at h
    exact bN.equivFun.symm.injective (Subtype.ext h)
  have hcolumn : ∀ (X : Matrix (Fin r) (Fin r) ℤ) (k : Fin r),
      B *ᵥ (fun j => X j k) = fun i => (B * X) i k := by
    intro X k
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hcancel : ∀ X Y : Matrix (Fin r) (Fin r) ℤ, B * X = B * Y → X = Y := by
    intro X Y h
    ext j k
    exact congrFun (hBinj ((hcolumn X k).trans (h ▸ (hcolumn Y k).symm))) j
  have hmat : ∀ N : Matrix p p ℤ, (∀ b ∈ Λ, N *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, N * B = B * C := by
    intro N hN
    refine ⟨Matrix.of fun j k => bN.equivFun ⟨N *ᵥ (bN k : p → ℤ), hN _ (bN k).2⟩ j, ?_⟩
    ext i k
    have h7 := congrFun (hcolumn (Matrix.of fun j k =>
      bN.equivFun ⟨N *ᵥ (bN k : p → ℤ), hN _ (bN k).2⟩ j) k) i
    rw [← h7]
    change (N * B) i k = (B *ᵥ bN.equivFun ⟨N *ᵥ (bN k : p → ℤ), hN _ (bN k).2⟩) i
    rw [hBc, LinearEquiv.symm_apply_apply]
    simp [B, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine ⟨r, B, ?_, mulVec_real_injective_of_injective B hBinj, ?_⟩
  · intro b
    constructor
    · intro hb
      refine ⟨bN.equivFun ⟨b, hb⟩, ?_⟩
      rw [hBc, LinearEquiv.symm_apply_apply]
    · rintro ⟨c, rfl⟩
      rw [hBc]
      exact (bN.equivFun.symm c).2
  · intro M M' hMM' hΛ
    obtain ⟨C, hC⟩ := hmat M (fun b hb => (hΛ b hb).1)
    obtain ⟨C', hC'⟩ := hmat M' (fun b hb => (hΛ b hb).2)
    refine ⟨C, hC, ?_⟩
    have hCC : C * C' = 1 := by
      apply hcancel
      rw [← Matrix.mul_assoc, ← hC, Matrix.mul_assoc, ← hC', ← Matrix.mul_assoc, hMM',
        Matrix.one_mul, Matrix.mul_one]
    have hdet := congrArg Matrix.det hCC
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact Int.isUnit_sq (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)

end SiegelZilberPink.AxSchanuelOnArc
