module

public import AbcConjecture.Foundations.HarderNarasimhan.GradedSubbundleFiber
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.UnderlyingSubmodule

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberCurve
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem det_ne (s : OnePoint K) : (nodeMat s).det ≠ 0 := by rw [det_nodeMat]; exact one_ne_zero

theorem smul_z (c : Cells M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem smul_z' (c : Cells M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem smul_addConst {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.addConst a = ((n : ℝ≥0) • x).addConst (n * a) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext b
  rw [Fil.smul_step hn', Fil.addConst_step, Fil.addConst_step, Fil.smul_step hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) {c c' : Cells M}
include hg

theorem gradedFiber_congr_ends (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.subbundleGradedFiber g c' = 𝔟.subbundleGradedFiber g c :=
  𝔟.subbundleGradedFiber_congr hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')

omit hg in
theorem gradedFiber_mobius [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : Cells M) :
    (𝔟.subbundleMobius γ).subbundleGradedFiber (nodeMat s) c = 𝔟.subbundleGradedFiber (nodeMat (γ • s)) c := by
  have det : (nodeMat (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (det_ne _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := pt_smul γ s
  have zero := (lin_nodeMat_eq_zero (γ • s) (γ • s)).2 rfl
  have van : (nodeMat (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 0 * (pt s).1 +
      (nodeMat (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 1 * (pt s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination nodeMat (γ • s) 0 0 * h₁ + nodeMat (γ • s) 0 1 * h₂ + u * zero
  obtain ⟨a, ha⟩ : ∃ a : K, (nodeMat (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 = a • nodeMat s 0 := by
    generalize nodeMat (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K) = t at van
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [pt, nodeMat] using van, by simp [nodeMat]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [nodeMat], ?_⟩)⟩
      simpa [pt, nodeMat] using eq_neg_of_add_eq_zero_right van
  rw [← 𝔟.subbundleGradedFiber_mobius (det_ne _) c γ]
  exact ((𝔟.subbundleMobius γ).subbundleGradedFiber_congr (det_ne s) c det ha c 0 (by simp) (by simp)).symm

end HarderNarasimhan.GradedFiberCurve
end AbcFoundations
