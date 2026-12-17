/- Reading edition
Constructs a model from products of existing coordinates with nonzero generators and uses
homogeneous variables and difference product scaling in the integral model reduction.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma mem_localization_set_of_mem2 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ localizationSet A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma mul_mem_localization_set {A : Subalgebra k K} {q : PrimeSpectrum A} {x x' : K}
    (hx : x ∈ localizationSet A q) (hx' : x' ∈ localizationSet A q) : x * x' ∈ localizationSet A q := by
  obtain ⟨s, hs, h⟩ := hx
  obtain ⟨s', hs', h'⟩ := hx'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
  rw [e]
  exact A.mul_mem h h'

private lemma pow_mem_localRing {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K}
    (hx : x ∈ localizationSet A q) (m : ℕ) : x ^ m ∈ localizationSet A q := by
  induction m with
  | zero => simpa using mem_localization_set_of_mem2 (q := q) A.one_mem
  | succ m ih => rw [pow_succ]; exact mul_mem_localization_set ih hx

private lemma difference_product_mul_left {R : Type} [CommRing R] {m : ℕ} (c : R) (y : Fin m → R) :
    pairwiseDiffProduct (fun i => c * y i) = c ^ (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, 1) * pairwiseDiffProduct y := by
  simp only [pairwiseDiffProduct, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.card_eq_sum_ones,
    Finset.prod_pow_eq_pow_sum]

private def productIndexEquiv (m d : ℕ) : Fin ((m + 1) * (d + 1) - 1 + 1) ≃ Fin (m + 1) × Fin (d + 1) :=
  (finCongr (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)))).trans finProdFinEquiv.symm

private lemma product_index_equiv_zero (m d : ℕ) : productIndexEquiv m d 0 = (0, 0) :=
  (Equiv.eq_symm_apply _).mp (Fin.ext (by simp [productIndexEquiv, finProdFinEquiv]))

private def productCoordinateModel (W : ImportedModel k K) {d : ℕ} (y : Fin (d + 2) → K) (hy : Function.Injective y)
    (h0 : y 0 = 0) (h1 : y 1 = 1) : ImportedModel k K where
  M := (W.M + 1) * (d + 1) - 1
  x j := W.x (productIndexEquiv W.M d j).1 * y (productIndexEquiv W.M d j).2.succ
  x_zero := by simp [product_index_equiv_zero, W.x_zero, h1]
  x_ne j := mul_ne_zero (W.x_ne _) fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  coordinatesGenerateField := by
    rw [eq_top_iff, ← W.coordinatesGenerateField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    exact ⟨(productIndexEquiv W.M d).symm (a, 0), by simp [h1]⟩

private def zeroPrefixedVariable (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    MvPolynomial (Fin ((m + 1) * (d + 1) - 1 + 1)) k :=
  Fin.cases 0 (fun i' => X ((productIndexEquiv m d).symm (a, i'))) i

private lemma operator_variable_homogeneous (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    (zeroPrefixedVariable (k := k) m d a i).IsHomogeneous 1 := by
  cases i using Fin.cases with
  | zero => exact isHomogeneous_zero _ _ _
  | succ i => exact isHomogeneous_X _ _

theorem integral_model_reduction : IntegralModelReduction := by
  intro auxLemma k K _ _ _ _ n d y ⟨W⟩ hWSpec hy h0 h1
  let Y₀ := productCoordinateModel W y hy h0 h1
  let D : ℕ := ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, 1
  let g : Fin (W.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun a => pairwiseDiffProduct (zeroPrefixedVariable W.M d a)
  have hx : ∀ a i, Y₀.x ((productIndexEquiv W.M d).symm (a, i)) = W.x a * y i.succ := fun a i => by
    simp [Y₀, productCoordinateModel]
  have hAevalM : ∀ a i, aeval Y₀.x (zeroPrefixedVariable W.M d a i) = W.x a * y i := fun a i => by
    cases i using Fin.cases with
    | zero => simp only [zeroPrefixedVariable, Fin.cases_zero, h0, mul_zero]; exact map_zero _
    | succ i => simp only [zeroPrefixedVariable, Fin.cases_succ]; exact (aeval_X (R := k) Y₀.x _).trans (hx a i)
  have hAevalG : ∀ a, aeval Y₀.x (g a) = W.x a ^ D * pairwiseDiffProduct y := fun a => by
    rw [← difference_product_mul_left]
    simp only [g, pairwiseDiffProduct, map_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← hAevalM a i, ← hAevalM a j]
    exact map_sub _ _ _
  have hHeightGapNe : pairwiseDiffProduct y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr
    fun j hj => sub_ne_zero.mpr (hy.ne (Finset.ne_of_mem_erase hj).symm)
  have hhom : ∀ a, (g a).IsHomogeneous D := fun a =>
    IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
      (operator_variable_homogeneous _ _ _ _).sub (operator_variable_homogeneous _ _ _ _)
  obtain ⟨Y, hY⟩ := auxLemma k K Y₀ n (W.M + 1) D g hWSpec hhom
    ⟨0, by rw [hAevalG]; exact mul_ne_zero (pow_ne_zero _ (W.x_ne _)) hHeightGapNe⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, e, c, hz, hESpec, -, hCSpec, hBound⟩ := hb q hq
  set p := productIndexEquiv W.M d b₀
  have hxb : Y₀.x b₀ = W.x p.1 * y p.2.succ := by
    rw [← hx]; exact congrArg Y₀.x ((productIndexEquiv W.M d).symm_apply_apply b₀).symm
  have hYNe : y p.2.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  have hsub : ∀ j, Y₀.x j / Y₀.x b₀ ∈ localizationSet (Y.chart2 b) q := fun j =>
    mem_localization_set_of_mem2 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
  have hRatioMem : ∀ j, y j / y p.2.succ ∈ localizationSet (Y.chart2 b) q := fun j => by
    cases j using Fin.cases with
    | zero => rw [h0, zero_div]; exact mem_localization_set_of_mem2 (Subalgebra.zero_mem _)
    | succ j =>
      have := hsub ((productIndexEquiv W.M d).symm (p.1, j))
      rwa [hx, hxb, mul_div_mul_left _ _ (W.x_ne _)] at this
  have hw : ∀ a, W.x a / W.x p.1 ∈ localizationSet (Y.chart2 b) q := fun a => by
    have := hsub ((productIndexEquiv W.M d).symm (a, p.2))
    rwa [hx, hxb, mul_div_mul_right _ _ hYNe] at this
  have hGapScale : pairwiseDiffProduct (fun j => y j / y p.2.succ) = (y p.2.succ)⁻¹ ^ D * pairwiseDiffProduct y := by
    rw [← difference_product_mul_left]; simp [div_eq_inv_mul]
  have hGapRatioNe : pairwiseDiffProduct (fun j => y j / y p.2.succ) ≠ 0 := by
    rw [hGapScale]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hYNe)) hHeightGapNe
  have hG : ∀ a, aeval Y₀.x (g a) / Y₀.x b₀ ^ D = (W.x a / W.x p.1) ^ D * pairwiseDiffProduct (fun j => y j / y p.2.succ) :=
    fun a => by
      rw [hAevalG, hxb, hGapScale, div_pow, inv_pow, mul_pow]
      field_simp [W.x_ne a, W.x_ne p.1, hYNe]
  refine ⟨z, e, fun i => ⟨(hz i).1, (hz i).2.1⟩, hESpec, fun i => (hz i).2.2, p.2.succ, hYNe, hRatioMem, ?_, ?_⟩
  · have := hBound p.1
    rwa [hG, div_self (W.x_ne _), one_pow, one_mul] at this
  · have := mul_mem_localization_set hCSpec (pow_mem_localRing (hw c) D)
    rw [hG] at this
    convert this using 1
    field_simp [W.x_ne c, W.x_ne p.1, hGapRatioNe]

end ArithmeticCore.MilnorWood2.ArithmeticModel
