import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

private lemma eq_zero_of_ev_eq_zero (hJ1 : J1) {g : ℕ} {τ : Pt g} (hτ : τ ∈ siegel g)
    {a : Mat g ℝ} (ha : a ∈ pp (SiegelComplexStructure τ)) (hev : ev τ (a.map ofReal) = 0) : a = 0 := by
  obtain ⟨hcx, -, hinj⟩ := hJ1 g τ hτ
  apply hinj
  set P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ := fromRows τ (1 : Pt g) with hP
  set M := a.map ofReal * P with hMdef
  have hanti : a * SiegelComplexStructure τ + SiegelComplexStructure τ * a = 0 := by simpa [pp] using ha
  have hantiC : (SiegelComplexStructure τ).map ofReal * a.map ofReal = -(a.map ofReal * (SiegelComplexStructure τ).map ofReal) := by
    have h := congrArg ofRealHom.mapMatrix hanti
    rw [map_add, map_mul, map_mul, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have htop : M.toRows₁ = τ * M.toRows₂ := by
    have h : fromCols (1 : Pt g) (-τ) * fromRows M.toRows₁ M.toRows₂ = 0 := by
      rw [fromRows_toRows, hMdef, ← Matrix.mul_assoc]
      exact hev
    rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul] at h
    exact sub_eq_zero.mp h
  have hM : M = P * M.toRows₂ := by
    conv_lhs => rw [← fromRows_toRows M, htop]
    rw [hP, fromRows_mul, Matrix.one_mul]
  have h1 : (SiegelComplexStructure τ).map ofReal * M = -(I • M) := by
    rw [hMdef, ← Matrix.mul_assoc, hantiC, Matrix.neg_mul, Matrix.mul_assoc, hcx, Matrix.mul_smul]
  have h2 : (SiegelComplexStructure τ).map ofReal * M = I • M := by
    calc (SiegelComplexStructure τ).map ofReal * M = (SiegelComplexStructure τ).map ofReal * (P * M.toRows₂) := by rw [← hM]
      _ = I • (P * M.toRows₂) := by rw [← Matrix.mul_assoc, hcx, Matrix.smul_mul]
      _ = I • M := by rw [← hM]
  have h3 : (2 * I) • M = 0 := by
    rw [mul_smul, two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

theorem siegelEvaluationKernelImplication_holds : SiegelEvaluationKernelImplication := by
  intro hJ1 g τ hτ L E hL hE
  let φ : L →ₗ[ℝ] E :=
    { toFun := fun a => ⟨ev τ ((a : Mat g ℝ).map ofReal), hE a a.2⟩
      map_add' := fun a b => by
        ext1
        simp [ev, Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by
        ext1
        have hmap : ((c • (a : Mat g ℝ)).map ofReal) = (c : ℂ) • (a : Mat g ℝ).map ofReal := by
          ext i j
          simp
        show ev τ (((c • a : L) : Mat g ℝ).map ofReal) = c • ev τ ((a : Mat g ℝ).map ofReal)
        rw [Submodule.coe_smul, hmap, ev, ev, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul] }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hev : ev τ ((a : Mat g ℝ).map ofReal) = 0 := congrArg Subtype.val ha
    exact Subtype.ext (eq_zero_of_ev_eq_zero hJ1 hτ (hL a.2) hev)
  calc Module.finrank ℝ L ≤ Module.finrank ℝ E := LinearMap.finrank_le_finrank_of_injective hφ
    _ = Module.finrank ℝ ℂ * Module.finrank ℂ E := (Module.finrank_mul_finrank ℝ ℂ E).symm
    _ = 2 * Module.finrank ℂ E := by rw [Complex.finrank_real_complex]

end SiegelZilberPink.AxSchanuelOnArc
