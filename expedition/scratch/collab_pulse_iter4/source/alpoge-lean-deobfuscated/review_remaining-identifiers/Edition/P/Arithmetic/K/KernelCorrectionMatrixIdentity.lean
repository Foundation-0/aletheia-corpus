/- Reading edition
Establishes how iterated partial derivations act on kernel elements and on matrix values,
with additivity and scalar rules, to derive an explicit formula for correction
coefficients.
-/

module
public import P.Arithmetic.K.KernelExpansionsAndFiltrationReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open ArithmeticResults.Curves2 Finset

namespace KernelCorrectionMatrixIdentity

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P)

theorem pd_inr_algebraMap_x_inl_eq_zero (l : ι) (j : 𝓑.Index2) (f : K) :
    Y.pd (.inr l) (algebraMap P.L Y.E (P.x (.inl j) f)) = 0 := by
  rw [Y.pd_algebraMap, P.pdOnVars]
  simp

theorem pd_kernel_eq_zero (l : ι) (j : 𝓑.Index2) : Y.pd (.inr l) (Y.kernel (.inl j)) = 0 := by
  have hnum : Y.pd (.inr l) (∑ l', P.x (.inl j) (𝓑.dual l') • Y.y (𝓑.ω l')) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [Algebra.smul_def, Derivation.leibniz, Y.hPdYZero, pd_inr_algebraMap_x_inl_eq_zero, smul_zero, smul_zero, add_zero]
  have hden : Y.pd (.inr l) (Y.chartDisplacement (.inl j)) = 0 := by
    rw [IndependentDifferentialExtension.chartDisplacement, map_sub, Y.hPdYZero, pd_inr_algebraMap_x_inl_eq_zero, sub_zero]
  rw [IndependentDifferentialExtension.kernel, Derivation.leibniz_div, hnum, hden, smul_zero, smul_zero, sub_zero, smul_zero]

theorem pd_smul (p : 𝓑.Index2 ⊕ ι) (c : P.L) (f : Y.E) :
    Y.pd p (c • f) = c • Y.pd p f + P.pd p c • f := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.pd_algebraMap]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

theorem iterate_pd_smul_kernel (l : ι) (j : 𝓑.Index2) (n : ℕ) (c : P.L) :
    (Y.pd (.inr l))^[n] (c • Y.kernel (.inl j)) = (P.pd (.inr l))^[n] c • Y.kernel (.inl j) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pd_smul, pd_kernel_eq_zero, smul_zero, zero_add, ih]

theorem iterate_map_sum {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) {α : Type} (s : Finset α) (f : α → A) :
    (⇑g)^[n] (∑ a ∈ s, f a) = ∑ a ∈ s, (⇑g)^[n] (f a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sum, ih]

theorem iterate_map_sub2 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) (a b : A) :
    (⇑g)^[n] (a - b) = (⇑g)^[n] a - (⇑g)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

theorem coeff_eq_iterate_pd (l : ι) (n : ℕ) : Y.normalizedKernelTaylorCoeff l n = ((n.factorial : ℚ)⁻¹) •
    ((Y.pd (.inr l))^[n] (Y.kernel (.inr l)) -
      ∑ j, (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j) • Y.kernel (.inl j)) := by
  have h := iterate_map_sub2 (Y.pd (.inr l)) n (Y.kernel (.inr l))
    (∑ j, kernelCorrectionCoeff P l j • Y.kernel (.inl j))
  have hs := iterate_map_sum (Y.pd (.inr l)) n Finset.univ
    (fun j => kernelCorrectionCoeff P l j • Y.kernel (.inl j))
  rw [IndependentDifferentialExtension.normalizedKernelTaylorCoeff, h, hs]
  simp only [iterate_pd_smul_kernel]

variable {Y} {e : ℕ} (Φ : RelativeHeightBounds Y e)

theorem matrixValue_of_mem {f : Y.E} (hf : f ∈ Φ.O) : Φ.matrixValue f = Φ.mat ⟨f, hf⟩ := by
  simp [RelativeHeightBounds.matrixValue, hf]

theorem iterate_pd_mem (p : 𝓑.Index2 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) : (Y.pd p)^[n] f ∈ Φ.O := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (Φ.bounded_images_form_sublattice p f hf)

theorem matrixValue_iterate_pd (p : 𝓑.Index2 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) :
    Φ.matrixValue ((Y.pd p)^[n] f) = (Φ.matrixValue f).map (P.pd p)^[n] := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : Φ.mat ⟨Y.pd p f, Φ.bounded_images_form_sublattice p f hf⟩ = (Φ.mat ⟨f, hf⟩).map (P.pd p) := Φ.matPd p ⟨f, hf⟩
    rw [Function.iterate_succ_apply, ih (Φ.bounded_images_form_sublattice p f hf), matrixValue_of_mem Φ (Φ.bounded_images_form_sublattice p f hf), matrixValue_of_mem Φ hf, h,
      Matrix.map_map]
    rfl

theorem matrixValue_sub {f g : Y.E} (hf : f ∈ Φ.O) (hg : g ∈ Φ.O) : Φ.matrixValue (f - g) = Φ.matrixValue f - Φ.matrixValue g := by
  rw [matrixValue_of_mem Φ (sub_mem hf hg), matrixValue_of_mem Φ hf, matrixValue_of_mem Φ hg, ← map_sub]
  rfl

theorem matrixValue_smul (c : P.L) {f : Y.E} (hf : f ∈ Φ.O) : Φ.matrixValue (c • f) = c • Φ.matrixValue f := by
  rw [matrixValue_of_mem Φ (Subalgebra.smul_mem _ hf c), matrixValue_of_mem Φ hf, ← map_smul]
  rfl

theorem matrixValue_sum {α : Type} (s : Finset α) (f : α → Y.E) (hf : ∀ a, f a ∈ Φ.O) :
    Φ.matrixValue (∑ a ∈ s, f a) = ∑ a ∈ s, Φ.matrixValue (f a) := by
  have h : (⟨∑ a ∈ s, f a, Subalgebra.sum_mem _ fun a _ => hf a⟩ : Φ.O) = ∑ a ∈ s, ⟨f a, hf a⟩ := by
    ext
    simp
  rw [matrixValue_of_mem Φ (Subalgebra.sum_mem _ fun a _ => hf a), h, map_sum]
  simp only [matrixValue_of_mem Φ (hf _)]

end KernelCorrectionMatrixIdentity

open KernelCorrectionMatrixIdentity in
theorem kernel_correction_matrix_formula : KernelCorrectionMatrixIdentity := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e Φ l n
  have hK := Φ.kernelMem
  have hsum : ∀ j, (P.pd (.inr l))^[n] (kernelCorrectionCoeff P l j) • Y.kernel (.inl j) ∈ Φ.O :=
    fun j => Subalgebra.smul_mem _ (hK _) _
  rw [coeff_eq_iterate_pd, ← Rat.cast_smul_eq_qsmul P.L, ← Rat.cast_smul_eq_qsmul P.L,
    matrixValue_smul Φ _ (sub_mem (iterate_pd_mem Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j)),
    matrixValue_sub Φ (iterate_pd_mem Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j),
    matrixValue_iterate_pd Φ _ n (hK _), matrixValue_sum Φ _ _ hsum]
  simp only [matrixValue_smul Φ _ (hK _)]

end ArithmeticCore.HankelDeterminantsAndCurves
