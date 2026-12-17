/- Reading edition
Uses an invertible evaluation matrix to correct kernels at infinity and reconstructs
functions with prescribed pole bounds from their principal parts and a constant.
-/

module
public import P.Consequences.D.DifferentialKernelExpansionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {Y : IndependentDifferentialExtension P}

private lemma rat_smul_mem_subalgebra (S : Subalgebra P.L Y.E) (q : ℚ) {g : Y.E} (hg : g ∈ S) : q • g ∈ S := by
  have h : q • g = (q : P.L) • g := by
    rw [Rat.smul_def, Algebra.smul_def, map_ratCast]
  rw [h]
  exact S.smul_mem hg _

private lemma corrected_kernel_induction (l : ι) (n : ℕ) {p : Y.E → Prop} (hpd : ∀ g, p g → p (Y.pd (.inr l) g))
    (hq : ∀ (q : ℚ) g, p g → p (q • g))
    (h0 : p (Y.kernel (.inr l) - ∑ j, kernelCorrectionCoeff P l j • Y.kernel (.inl j))) : p (Y.normalizedKernelTaylorCoeff l n) := by
  unfold IndependentDifferentialExtension.normalizedKernelTaylorCoeff
  exact hq _ _ (Function.Iterate.rec p h0 hpd n)

private lemma iterated_kernel_mem_of_pd_stable (S : Subalgebra P.L Y.E) (l : ι) (n : ℕ) (hst : ∀ f ∈ S, Y.pd (.inr l) f ∈ S)
    (hl : Y.kernel (.inr l) ∈ S) (hj : ∀ j, Y.kernel (.inl j) ∈ S) : Y.normalizedKernelTaylorCoeff l n ∈ S :=
  corrected_kernel_induction l n (p := (· ∈ S)) hst (fun q _ hg => rat_smul_mem_subalgebra S q hg)
    (S.sub_mem hl (S.sum_mem fun j _ => S.smul_mem (hj j) _))

private lemma kernel_regular_at_other_point (𝒪 : KernelLocalData Y) {p q : 𝓑.Index2 ⊕ ι} (h : q ≠ p) : Y.kernel q ∈ 𝒪.O (𝒪.pt p) :=
  𝒪.kernelMem q _ (fun e => h (𝒪.pt.injective e).symm) (𝒪.pt_ne_inf p)

private lemma param_mul_kernel_regular (𝒪 : KernelLocalData Y) (p q : 𝓑.Index2 ⊕ ι) :
    Y.chartDisplacement p * Y.kernel q ∈ 𝒪.O (𝒪.pt p) := by
  by_cases h : q = p
  · subst h
    have e : Y.chartDisplacement q * Y.kernel q = Y.chartDisplacement q * (Y.kernel q - (Y.chartDisplacement q)⁻¹) + 1 := by
      rw [mul_sub, mul_inv_cancel₀ (𝒪.paramValue_ne_zero q)]; ring
    rw [e]
    exact add_mem (mul_mem (𝒪.paramValue_mem_coord_subalgebra q) (𝒪.kernel_sub_inv_mem q)) (one_mem _)
  · exact mul_mem (𝒪.paramValue_mem_coord_subalgebra p) (kernel_regular_at_other_point 𝒪 h)

private lemma right_pd_own_param (i : ι) : Y.pd (.inr i) (Y.chartDisplacement (.inr i)) = -1 := by
  simp [IndependentDifferentialExtension.chartDisplacement, Y.hPdYZero, Y.pd_algebraMap, P.pdOnVars, 𝓑.hTrans4]

private lemma pd_inr_param_value_inl (i : ι) (j : 𝓑.Index2) : Y.pd (.inr i) (Y.chartDisplacement (.inl j)) = 0 := by
  simp [IndependentDifferentialExtension.chartDisplacement, Y.hPdYZero, Y.pd_algebraMap, P.pdOnVars]

private lemma iterate_derivation_add (D : Derivation k Y.E Y.E) (n : ℕ) (a b : Y.E) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_pd_inv_param (i : ι) (n : ℕ) :
    (Y.pd (.inr i))^[n] (Y.chartDisplacement (.inr i))⁻¹ = n.factorial • (Y.chartDisplacement (.inr i))⁻¹ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv,
      right_pd_own_param]
    simp only [Nat.factorial_succ, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]
    ring

private lemma basis_evaluation_det_ne_zero [CharZero k] (hF : DifferentialBasisProperties) (hG : IndependentEvaluationDetNonzero) :
    (Matrix.of fun j b => coordinateValue P (.inl j) b).det ≠ 0 :=
  hG k K 𝓑.D (𝓑.Index2 ⊕ ι) 𝓑.Index2 P ⟨Sum.inl, Sum.inl_injective⟩ 𝓑.s (hF k K 𝓑).1

private lemma correction_coeff_eq_vec_mul_inv (l : ι) (j : 𝓑.Index2) :
    kernelCorrectionCoeff P l j = Matrix.vecMul (coordinateValue P (.inr l)) (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ j := by
  simp only [kernelCorrectionCoeff, Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp [coordinateDerivation, P.pdOnVars, 𝓑.hTrans4]

private lemma correction_coeffs_recover_eval [CharZero k] (hF : DifferentialBasisProperties) (hG : IndependentEvaluationDetNonzero) (l : ι) :
    ∑ j, kernelCorrectionCoeff P l j • coordinateValue P (.inl j) = coordinateValue P (.inr l) := by
  have h : Matrix.vecMul (Matrix.vecMul (coordinateValue P (.inr l)) (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹)
      (Matrix.of fun j b => coordinateValue P (.inl j) b) = coordinateValue P (.inr l) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (basis_evaluation_det_ne_zero hF hG)),
      Matrix.vecMul_one]
  funext b
  rw [← congrFun h b]
  simp [Matrix.vecMul, dotProduct, correction_coeff_eq_vec_mul_inv, Finset.sum_apply]

private lemma finsupp_sum_eq_linear_combination {M : Type} [AddCommGroup M] [Module P.L M] (v : 𝓑.Index2 ⊕ ι → M)
    (r : 𝓑.Index2 ⊕ ι →₀ P.L) : (r.sum fun p c => c • v p) = Finsupp.linearCombination P.L v r :=
  (Finsupp.linearCombination_apply _ _).symm

private lemma corrected_kernel_regular_at_infinity [CharZero k] (hF : DifferentialBasisProperties) (hG : IndependentEvaluationDetNonzero) (𝒪 : KernelLocalData Y) (l : ι) :
    Y.kernel (.inr l) - ∑ j, kernelCorrectionCoeff P l j • Y.kernel (.inl j) ∈ 𝒪.O 𝒪.inf := by
  have h := 𝒪.kernel_sum_mem_iff (Finsupp.single (.inr l) 1 - ∑ j, Finsupp.single (.inl j) (kernelCorrectionCoeff P l j))
  rw [finsupp_sum_eq_linear_combination, finsupp_sum_eq_linear_combination] at h
  simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul] at h
  exact h.2 (sub_eq_zero.mpr (correction_coeffs_recover_eval hF hG l).symm)

private lemma kernel_remainder_regular_at_right (𝒪 : KernelLocalData Y) (l : ι) (n : ℕ) (i : ι) :
    Y.regularKernelPart l n i ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have hj : ∀ j, Y.kernel (.inl j) ∈ 𝒪.O (𝒪.pt (.inr i)) := fun j => kernel_regular_at_other_point 𝒪 Sum.inl_ne_inr
  by_cases hl : l = i
  · subst hl
    set A := Y.kernel (.inr l) - (Y.chartDisplacement (.inr l))⁻¹ - ∑ j, kernelCorrectionCoeff P l j • Y.kernel (.inl j)
    have hA : (Y.pd (.inr l))^[n] A ∈ 𝒪.O (𝒪.pt (.inr l)) :=
      Function.Iterate.rec (· ∈ 𝒪.O (𝒪.pt (.inr l)))
        (sub_mem (𝒪.kernel_sub_inv_mem _) (sum_mem fun j _ => Subalgebra.smul_mem _ (hj j) _))
        (fun g hg => 𝒪.bounded_images_form_sublattice _ _ g hg) n
    have key : Y.regularKernelPart l n l = ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr l))^[n] A := by
      have hs : Y.kernel (.inr l) - ∑ j, kernelCorrectionCoeff P l j • Y.kernel (.inl j) = A + (Y.chartDisplacement (.inr l))⁻¹ := by
        simp only [A]; abel
      simp only [IndependentDifferentialExtension.regularKernelPart, ↓reduceIte]
      unfold IndependentDifferentialExtension.normalizedKernelTaylorCoeff
      rw [hs, iterate_derivation_add, iterate_pd_inv_param, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul, add_sub_cancel_right]
    rw [key]
    exact rat_smul_mem_subalgebra _ _ hA
  · have e : Y.regularKernelPart l n i = Y.normalizedKernelTaylorCoeff l n := by simp [IndependentDifferentialExtension.regularKernelPart, hl]
    rw [e]
    exact iterated_kernel_mem_of_pd_stable _ l n (fun f hf => 𝒪.bounded_images_form_sublattice _ _ f hf) (kernel_regular_at_other_point 𝒪 (by simpa using hl)) hj

private lemma kernel_terms_regular_off_points [CharZero k] (hF : DifferentialBasisProperties) (hG : IndependentEvaluationDetNonzero) (𝒪 : KernelLocalData Y) (l : ι) (n : ℕ)
    (v : 𝒪.Λ) (hWitness : v ∉ Set.range 𝒪.pt) : Y.normalizedKernelTaylorCoeff l n ∈ 𝒪.O v := by
  by_cases hinf : v = 𝒪.inf
  · subst hinf
    exact corrected_kernel_induction l n (p := (· ∈ 𝒪.O 𝒪.inf)) (fun f hf => 𝒪.bounded_images_form_sublattice _ _ f hf)
      (fun q _ hg => rat_smul_mem_subalgebra _ q hg) (corrected_kernel_regular_at_infinity hF hG 𝒪 l)
  · have hk : ∀ p, Y.kernel p ∈ 𝒪.O v := fun p => 𝒪.kernelMem p v (fun e => hWitness ⟨p, e.symm⟩) hinf
    exact iterated_kernel_mem_of_pd_stable _ l n (fun f hf => 𝒪.bounded_images_form_sublattice _ _ f hf) (hk _) (fun j => hk _)

private lemma corrected_kernel_left_regular_part (𝒪 : KernelLocalData Y) (l : ι) (j : 𝓑.Index2) :
    Y.normalizedKernelTaylorCoeff l 0 + kernelCorrectionCoeff P l j • (Y.chartDisplacement (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  have e : Y.normalizedKernelTaylorCoeff l 0 + kernelCorrectionCoeff P l j • (Y.chartDisplacement (.inl j))⁻¹ = Y.kernel (.inr l) -
      ∑ j' ∈ univ.erase j, kernelCorrectionCoeff P l j' • Y.kernel (.inl j') -
      kernelCorrectionCoeff P l j • (Y.kernel (.inl j) - (Y.chartDisplacement (.inl j))⁻¹) := by
    simp only [IndependentDifferentialExtension.normalizedKernelTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id]
    rw [← add_sum_erase _ _ (mem_univ j), smul_sub]
    abel
  rw [e]
  refine sub_mem (sub_mem (kernel_regular_at_other_point 𝒪 Sum.inr_ne_inl) (sum_mem fun j' hj' => Subalgebra.smul_mem _ ?_ _))
    (Subalgebra.smul_mem _ (𝒪.kernel_sub_inv_mem _) _)
  exact kernel_regular_at_other_point 𝒪 (by simpa using ne_of_mem_erase hj')

private lemma left_param_mul_kernel_term_regular (𝒪 : KernelLocalData Y) (l : ι) (n : ℕ) (j : 𝓑.Index2) :
    Y.chartDisplacement (.inl j) * Y.normalizedKernelTaylorCoeff l n ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  refine corrected_kernel_induction l n (p := fun g => Y.chartDisplacement (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j))) (fun g hg => ?_)
    (fun q g hg => ?_) ?_
  · have e : Y.chartDisplacement (.inl j) * Y.pd (.inr l) g = Y.pd (.inr l) (Y.chartDisplacement (.inl j) * g) := by
      rw [Derivation.leibniz, pd_inr_param_value_inl, smul_zero, add_zero, smul_eq_mul]
    rw [e]
    exact 𝒪.bounded_images_form_sublattice _ _ _ hg
  · rw [mul_smul_comm]
    exact rat_smul_mem_subalgebra _ q hg
  · rw [mul_sub, mul_sum]
    refine sub_mem (param_mul_kernel_regular 𝒪 _ _) (sum_mem fun j' _ => ?_)
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (param_mul_kernel_regular 𝒪 _ _) _

private lemma taylor_remainder_div_pow_regular (𝒪 : KernelLocalData Y) (p : 𝓑.Index2 ⊕ ι) : ∀ (m : ℕ) (F : Y.E), F ∈ 𝒪.O (𝒪.pt p) →
    (F - ∑ k ∈ range m, 𝒪.coeff p k F • Y.chartDisplacement p ^ k) / Y.chartDisplacement p ^ m ∈ 𝒪.O (𝒪.pt p)
  | 0, F, hF => by simpa using hF
  | m + 1, F, hF => by
    have hNonzero := 𝒪.paramValue_ne_zero p
    set c := 𝒪.coeff p 0 F
    have hc : algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := Subalgebra.algebraMap_mem _ c
    have hFc : F - algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := sub_mem hF hc
    have hsub : (⟨_, hFc⟩ : 𝒪.O (𝒪.pt p)) = ⟨F, hF⟩ - algebraMap P.L _ c := Subtype.ext rfl
    have hConstCoeff4 : PowerSeries.constantCoeff (𝒪.tensorEval p ⟨_, hFc⟩) = 0 := by
      rw [hsub, map_sub, AlgHom.commutes, PowerSeries.algebraMap_apply, map_sub, PowerSeries.constantCoeff_C]
      simp [c, KernelLocalData.coeff, hF]
    set G := (F - algebraMap P.L Y.E c) / Y.chartDisplacement p
    have hG : G ∈ 𝒪.O (𝒪.pt p) := 𝒪.div_mem p ⟨_, hFc⟩ hConstCoeff4
    have hmul : (⟨G, hG⟩ : 𝒪.O (𝒪.pt p)) * ⟨_, 𝒪.paramValue_mem_coord_subalgebra p⟩ = ⟨F, hF⟩ - algebraMap P.L _ c :=
      Subtype.ext (by simp [G, div_mul_cancel₀ _ hNonzero])
    have hcoeff : ∀ k, 𝒪.coeff p k G = 𝒪.coeff p (k + 1) F := by
      intro k
      have h := congrArg (fun φ => PowerSeries.coeff (k + 1) φ) (congrArg (𝒪.tensorEval p) hmul)
      simp only [map_mul, 𝒪.tensorEval_param_eq_X, PowerSeries.coeff_succ_mul_X, map_sub, AlgHom.commutes,
        PowerSeries.algebraMap_apply, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
      simp only [KernelLocalData.coeff, hG, hF, ↓reduceDIte]
      simpa using h
    have ih := taylor_remainder_div_pow_regular 𝒪 p m G hG
    simp only [hcoeff] at ih
    have e : (F - ∑ k ∈ range (m + 1), 𝒪.coeff p k F • Y.chartDisplacement p ^ k) / Y.chartDisplacement p ^ (m + 1) =
        (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.chartDisplacement p ^ k) / Y.chartDisplacement p ^ m := by
      have hnum : F - (∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.chartDisplacement p ^ (k + 1) + algebraMap P.L Y.E c) =
          Y.chartDisplacement p * (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.chartDisplacement p ^ k) := by
        rw [mul_sub, mul_sum]
        simp only [mul_smul_comm, ← pow_succ', G, mul_div_cancel₀ _ hNonzero]
        abel
      rw [sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one, hnum, pow_succ', mul_div_mul_left _ _ hNonzero]
    rw [e]
    exact ih

private lemma sub_principal_part_regular (𝒪 : KernelLocalData Y) (i : ι) (m : ℕ) (f : Y.E)
    (hf : Y.chartDisplacement (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) :
    f - ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.chartDisplacement (.inr i) ^ m * f) • (Y.chartDisplacement (.inr i))⁻¹ ^ (n + 1)
      ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have hNonzero := 𝒪.paramValue_ne_zero (.inr i)
  have h := taylor_remainder_div_pow_regular 𝒪 (.inr i) m _ hf
  set a := fun k => 𝒪.coeff (.inr i) k (Y.chartDisplacement (.inr i) ^ m * f)
  have e : ∑ n ∈ range m, a (m - 1 - n) • (Y.chartDisplacement (.inr i))⁻¹ ^ (n + 1) =
      ∑ k ∈ range m, a k • Y.chartDisplacement (.inr i) ^ k / Y.chartDisplacement (.inr i) ^ m := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < m := mem_range.mp hk
    have h1 : m - 1 - (m - 1 - k) = k := by omega
    have h2 : m - 1 - k + 1 = m - k := by omega
    rw [h1, h2, smul_div_assoc, inv_pow, pow_sub₀ _ hNonzero hk'.le]
    field_simp
  rw [e, ← sum_div, ← mul_div_cancel_left₀ f (pow_ne_zero m hNonzero), ← sub_div]
  simpa [a] using h

private lemma exists_const_add_kernel_expansion [CharZero k] (hF : DifferentialBasisProperties) (hG : IndependentEvaluationDetNonzero) (𝒪 : KernelLocalData Y) (I : Finset ι) (m : ℕ)
    (f : Y.E) (hWitness : ∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v)
    (hq : ∀ j, Y.chartDisplacement (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) (hout : ∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i)))
    (hPoleMem2 : ∀ i ∈ I, Y.chartDisplacement (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) : ∃ c : P.L, f = algebraMap P.L Y.E c +
      ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.chartDisplacement (.inr i) ^ m * f) • Y.normalizedKernelTaylorCoeff i n := by
  set a : ι → ℕ → P.L := fun i n => 𝒪.coeff (.inr i) (m - 1 - n) (Y.chartDisplacement (.inr i) ^ m * f)
  set g := f - ∑ i ∈ I, ∑ n ∈ range m, a i n • Y.normalizedKernelTaylorCoeff i n with hg
  have hMemOther : ∀ i i' n, i' ≠ i → Y.normalizedKernelTaylorCoeff i' n ∈ 𝒪.O (𝒪.pt (.inr i)) := fun i i' n h => by
    have e : Y.regularKernelPart i' n i = Y.normalizedKernelTaylorCoeff i' n := by simp [IndependentDifferentialExtension.regularKernelPart, h]
    exact e ▸ kernel_remainder_regular_at_right 𝒪 i' n i
  have hgx : ∀ i, g ∈ 𝒪.O (𝒪.pt (.inr i)) := by
    intro i
    by_cases hi : i ∈ I
    · have e : g = (f - ∑ n ∈ range m, a i n • (Y.chartDisplacement (.inr i))⁻¹ ^ (n + 1)) -
          ∑ n ∈ range m, a i n • Y.regularKernelPart i n i - ∑ i' ∈ I.erase i, ∑ n ∈ range m, a i' n • Y.normalizedKernelTaylorCoeff i' n := by
        rw [hg, ← add_sum_erase _ _ hi]
        simp only [IndependentDifferentialExtension.regularKernelPart, ↓reduceIte, smul_sub, sum_sub_distrib]
        abel
      rw [e]
      refine sub_mem (sub_mem (sub_principal_part_regular 𝒪 i m f (hPoleMem2 i hi))
        (sum_mem fun n _ => Subalgebra.smul_mem _ (kernel_remainder_regular_at_right 𝒪 i n i) _))
        (sum_mem fun i' hi' => sum_mem fun n _ => Subalgebra.smul_mem _ (hMemOther i i' n (ne_of_mem_erase hi')) _)
    · exact sub_mem (hout i hi) (sum_mem fun i' hi' => sum_mem fun n _ =>
        Subalgebra.smul_mem _ (hMemOther i i' n (fun e => hi (e ▸ hi'))) _)
  have hMemOff : ∀ v, v ∉ Set.range 𝒪.pt → g ∈ 𝒪.O v := fun v h =>
    sub_mem (hWitness v h) (sum_mem fun i _ => sum_mem fun n _ =>
      Subalgebra.smul_mem _ (kernel_terms_regular_off_points hF hG 𝒪 i n v h) _)
  have hgq : ∀ j, Y.chartDisplacement (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j)) := by
    intro j
    rw [hg, mul_sub, mul_sum]
    refine sub_mem (hq j) (sum_mem fun i _ => ?_)
    rw [mul_sum]
    refine sum_mem fun n _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (left_param_mul_kernel_term_regular 𝒪 i n j) _
  set r : 𝓑.Index2 → P.L := fun j => 𝒪.coeff (.inl j) 0 (Y.chartDisplacement (.inl j) * g)
  set h := g - ∑ j, r j • Y.kernel (.inl j) with hh
  have hfin : ∀ l, l ≠ 𝒪.inf → h ∈ 𝒪.O l := by
    intro l hl
    by_cases hr : l ∈ Set.range 𝒪.pt
    · obtain ⟨p, rfl⟩ := hr
      cases p with
      | inr i => exact sub_mem (hgx i) (sum_mem fun j _ => Subalgebra.smul_mem _ (kernel_regular_at_other_point 𝒪 Sum.inl_ne_inr) _)
      | inl j =>
        have h1 := taylor_remainder_div_pow_regular 𝒪 (.inl j) 1 _ (hgq j)
        have e : h = (Y.chartDisplacement (.inl j) * g - ∑ k ∈ range 1, 𝒪.coeff (.inl j) k (Y.chartDisplacement (.inl j) * g) •
            Y.chartDisplacement (.inl j) ^ k) / Y.chartDisplacement (.inl j) ^ 1 - r j • (Y.kernel (.inl j) - (Y.chartDisplacement (.inl j))⁻¹) -
            ∑ j' ∈ univ.erase j, r j' • Y.kernel (.inl j') := by
          have hNonzero := 𝒪.paramValue_ne_zero (.inl j)
          rw [hh, ← add_sum_erase _ _ (mem_univ j)]
          simp only [sum_range_one, pow_zero, pow_one, sub_div, mul_div_cancel_left₀ _ hNonzero, smul_sub, r]
          rw [smul_div_assoc, one_div]
          abel
        rw [e]
        refine sub_mem (sub_mem h1 (Subalgebra.smul_mem _ (𝒪.kernel_sub_inv_mem _) _)) (sum_mem fun j' hj' => ?_)
        exact Subalgebra.smul_mem _ (kernel_regular_at_other_point 𝒪 (by simpa using ne_of_mem_erase hj')) _
    · exact sub_mem (hMemOff l hr) (sum_mem fun j _ =>
        Subalgebra.smul_mem _ (𝒪.kernelMem _ l (fun e => hr ⟨_, e.symm⟩) hl) _)
  have hinf : 𝒪.inf ∉ Set.range 𝒪.pt := fun ⟨p, hp⟩ => 𝒪.pt_ne_inf p hp
  have hlc : Finsupp.linearCombination P.L Y.kernel (∑ j, Finsupp.single (.inl j) (r j)) =
      ∑ j, r j • Y.kernel (.inl j) := by
    simp only [map_sum, Finsupp.linearCombination_single]
  obtain ⟨c, hc⟩ := 𝒪.inf_split (∑ j, Finsupp.single (.inl j) (r j)) h hfin
    (by rw [finsupp_sum_eq_linear_combination, hlc, hh, add_sub_cancel]; exact hMemOff _ hinf)
  have hSumMem := (𝒪.kernel_sum_mem_iff (∑ j, Finsupp.single (.inl j) (r j))).1 (by
    rw [finsupp_sum_eq_linear_combination, hlc]
    have e : ∑ j, r j • Y.kernel (.inl j) = g - algebraMap P.L Y.E c := by rw [hc, hh]; abel
    rw [e]
    exact sub_mem (hMemOff _ hinf) (Subalgebra.algebraMap_mem _ c))
  rw [finsupp_sum_eq_linear_combination] at hSumMem
  simp only [map_sum, Finsupp.linearCombination_single] at hSumMem
  have hr0 : r = 0 := by
    have hM : Matrix.vecMul r (Matrix.of fun j b => coordinateValue P (.inl j) b) = 0 := by
      funext b
      have := congrFun hSumMem b
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    have h2 := congrArg (fun w => Matrix.vecMul w (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹) hM
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h2
    rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (basis_evaluation_det_ne_zero hF hG)), Matrix.vecMul_one] at h2
  refine ⟨c, ?_⟩
  have hgEq2 : g = algebraMap P.L Y.E c := by
    rw [hc, hh, hr0]
    simp
  rw [← hgEq2, hg]
  abel

theorem corrected_kernel_properties : PrincipalPartsFromKernelHypotheses := by
  intro hF hG k K _ _ _ _ 𝓑 ι _ P Y 𝒪
  exact ⟨fun l n i => kernel_remainder_regular_at_right 𝒪 l n i, fun l n v hWitness => kernel_terms_regular_off_points hF hG 𝒪 l n v hWitness,
    fun l j => corrected_kernel_left_regular_part 𝒪 l j, exists_const_add_kernel_expansion hF hG 𝒪⟩

end ArithmeticResults.Curves2
