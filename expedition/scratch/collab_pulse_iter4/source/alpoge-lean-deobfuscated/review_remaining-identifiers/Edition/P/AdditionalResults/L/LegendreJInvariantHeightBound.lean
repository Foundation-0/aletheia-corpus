/- Reading edition
Represents the Legendre j-invariant by two homogeneous sextics and bounds their
coefficients to obtain h(j(t)) ≤ 6h(t) + log 6912.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.H.HeightAndAdicTransferProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.G.LegendreJHeight

open Height MvPolynomial AdmissibleAbsValues

noncomputable section

variable {K : Type*} [Field K]

def binaryMonomial (a b : ℕ) (c : K) : MvPolynomial (Fin 2) K :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

theorem binary_monomial_homogeneous (a b : ℕ) (c : K) : (binaryMonomial a b c).IsHomogeneous (a + b) :=
  isHomogeneous_monomial c (by simp)

theorem eval_binary_monomial (a b : ℕ) (c : K) (x : Fin 2 → K) :
    eval x (binaryMonomial a b c) = c * x 0 ^ a * x 1 ^ b := by
  rw [binaryMonomial, eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [mul_assoc]

theorem sum_coeff_abs_eq (v : AbsoluteValue K ℝ) (p : MvPolynomial (Fin 2) K) :
    (AddMonoidAlgebra.coeff p).sum (fun _ c => v c) = ∑ s ∈ p.support, v (p.coeff s) := rfl

theorem coeff_abs_sum_add_le5 (v : AbsoluteValue K ℝ) (p q : MvPolynomial (Fin 2) K) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤
      ∑ s ∈ p.support, v (p.coeff s) + ∑ s ∈ q.support, v (q.coeff s) := by
  classical
  have h1 : ∑ s ∈ (p + q).support, v ((p + q).coeff s) =
      ∑ s ∈ p.support ∪ q.support, v ((p + q).coeff s) :=
    Finset.sum_subset support_add (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h2 : ∑ s ∈ p.support, v (p.coeff s) = ∑ s ∈ p.support ∪ q.support, v (p.coeff s) :=
    Finset.sum_subset Finset.subset_union_left
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h3 : ∑ s ∈ q.support, v (q.coeff s) = ∑ s ∈ p.support ∪ q.support, v (q.coeff s) :=
    Finset.sum_subset Finset.subset_union_right
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => by rw [MvPolynomial.coeff_add]; exact v.add_le _ _

theorem binary_monomial_coeff_sum_le (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) :
    ∑ s ∈ (binaryMonomial a b c).support, v ((binaryMonomial a b c).coeff s) ≤ v c := by
  classical
  calc ∑ s ∈ (binaryMonomial a b c).support, v ((binaryMonomial a b c).coeff s)
      ≤ ∑ s ∈ {Finsupp.single 0 a + Finsupp.single 1 b}, v ((binaryMonomial a b c).coeff s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_monomial_subset) (fun _ _ _ => v.nonneg _)
    _ = v c := by rw [Finset.sum_singleton, binaryMonomial, coeff_monomial, if_pos rfl]

theorem binary_monomial_coeff_abs_le (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) (s : Fin 2 →₀ ℕ) :
    v ((binaryMonomial a b c).coeff s) ≤ v c := by
  classical
  rw [binaryMonomial, coeff_monomial]
  split_ifs
  · exact le_rfl
  · rw [map_zero]; exact v.nonneg _

def jNumeratorPoly2 : MvPolynomial (Fin 2) K :=
  binaryMonomial 6 0 (256 : K) + binaryMonomial 5 1 (-768) + binaryMonomial 4 2 1536 + binaryMonomial 3 3 (-1792) + binaryMonomial 2 4 1536 +
    binaryMonomial 1 5 (-768) + binaryMonomial 0 6 256

def hMulBound6 : MvPolynomial (Fin 2) K :=
  binaryMonomial 4 2 (1 : K) + binaryMonomial 3 3 (-2) + binaryMonomial 2 4 1

def pp : Fin 2 → MvPolynomial (Fin 2) K := ![jNumeratorPoly2, hMulBound6]

theorem j_forms_homogeneous_six : ∀ i, (pp (K := K) i).IsHomogeneous 6 := by
  intro i
  fin_cases i
  · simp only [pp, Fin.zero_eta, Matrix.cons_val_zero, jNumeratorPoly2]
    exact (((((((binary_monomial_homogeneous 6 0 _).add (binary_monomial_homogeneous 5 1 _)).add (binary_monomial_homogeneous 4 2 _)).add
      (binary_monomial_homogeneous 3 3 _)).add (binary_monomial_homogeneous 2 4 _)).add (binary_monomial_homogeneous 1 5 _)).add (binary_monomial_homogeneous 0 6 _))
  · simp only [pp, Fin.mk_one, Matrix.cons_val_one, hMulBound6]
    exact ((binary_monomial_homogeneous 4 2 _).add (binary_monomial_homogeneous 3 3 _)).add (binary_monomial_homogeneous 2 4 _)

theorem coeffAbsSum_add_le7 (v : AbsoluteValue K ℝ) {p q : MvPolynomial (Fin 2) K} {A B : ℝ}
    (hp : ∑ s ∈ p.support, v (p.coeff s) ≤ A) (hq : ∑ s ∈ q.support, v (q.coeff s) ≤ B) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤ A + B :=
  (coeff_abs_sum_add_le5 v p q).trans (add_le_add hp hq)

theorem nat_monomial_coeff_sum_le (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (binaryMonomial a b (n : K)).support, v ((binaryMonomial a b (n : K)).coeff s) ≤ n :=
  (binary_monomial_coeff_sum_le v a b _).trans (v.apply_nat_le_self n)

theorem neg_nat_monomial_coeff_sum_le (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (binaryMonomial a b (-(n : K))).support, v ((binaryMonomial a b (-(n : K))).coeff s) ≤ n :=
  (binary_monomial_coeff_sum_le v a b _).trans (by rw [map_neg_eq_map]; exact v.apply_nat_le_self n)

theorem j_numerator_nat_cast_expansion : (jNumeratorPoly2 : MvPolynomial (Fin 2) K) =
    binaryMonomial 6 0 ((256 : ℕ) : K) + binaryMonomial 5 1 (-((768 : ℕ) : K)) + binaryMonomial 4 2 ((1536 : ℕ) : K) +
      binaryMonomial 3 3 (-((1792 : ℕ) : K)) + binaryMonomial 2 4 ((1536 : ℕ) : K) + binaryMonomial 1 5 (-((768 : ℕ) : K)) +
      binaryMonomial 0 6 ((256 : ℕ) : K) := by
  simp only [jNumeratorPoly2, Nat.cast_ofNat]

theorem j_denominator_nat_cast_expansion : (hMulBound6 : MvPolynomial (Fin 2) K) =
    binaryMonomial 4 2 ((1 : ℕ) : K) + binaryMonomial 3 3 (-((2 : ℕ) : K)) + binaryMonomial 2 4 ((1 : ℕ) : K) := by
  simp only [hMulBound6, Nat.cast_ofNat, Nat.cast_one]

theorem j_forms_coeff_sum_le_6912 (v : AbsoluteValue K ℝ) (j : Fin 2) :
    ∑ s ∈ (pp (K := K) j).support, v ((pp j).coeff s) ≤ 6912 := by
  fin_cases j
  · show ∑ s ∈ (jNumeratorPoly2 : MvPolynomial (Fin 2) K).support, v (jNumeratorPoly2.coeff s) ≤ 6912
    rw [j_numerator_nat_cast_expansion]
    have := coeffAbsSum_add_le7 v (coeffAbsSum_add_le7 v (coeffAbsSum_add_le7 v (coeffAbsSum_add_le7 v (coeffAbsSum_add_le7 v (coeffAbsSum_add_le7 v
      (nat_monomial_coeff_sum_le v 6 0 256) (neg_nat_monomial_coeff_sum_le v 5 1 768)) (nat_monomial_coeff_sum_le v 4 2 1536))
      (neg_nat_monomial_coeff_sum_le v 3 3 1792)) (nat_monomial_coeff_sum_le v 2 4 1536)) (neg_nat_monomial_coeff_sum_le v 1 5 768))
      (nat_monomial_coeff_sum_le v 0 6 256)
    refine this.trans (le_of_eq ?_)
    norm_num
  · show ∑ s ∈ (hMulBound6 : MvPolynomial (Fin 2) K).support, v (hMulBound6.coeff s) ≤ 6912
    rw [j_denominator_nat_cast_expansion]
    have := coeffAbsSum_add_le7 v (coeffAbsSum_add_le7 v (nat_monomial_coeff_sum_le v 4 2 1) (neg_nat_monomial_coeff_sum_le v 3 3 2))
      (nat_monomial_coeff_sum_le v 2 4 1)
    refine this.trans ?_
    norm_num

theorem nonarch_coeff_add_le_one {v : AbsoluteValue K ℝ} (hWitness : IsNonarchimedean v) {p q : MvPolynomial (Fin 2) K}
    (hp : ∀ s, v (p.coeff s) ≤ 1) (hq : ∀ s, v (q.coeff s) ≤ 1) :
    ∀ s, v ((p + q).coeff s) ≤ 1 :=
  fun s => by rw [MvPolynomial.coeff_add]; exact (hWitness _ _).trans (max_le (hp s) (hq s))

theorem nonarch_nat_monomial_coeff_le_one {v : AbsoluteValue K ℝ} (hWitness : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((binaryMonomial a b (n : K)).coeff s) ≤ 1 :=
  fun s => (binary_monomial_coeff_abs_le v a b _ s).trans (hWitness.apply_natCast_le_one (by simp) (by simp))

theorem nonarch_neg_nat_monomial_coeff_le_one {v : AbsoluteValue K ℝ} (hWitness : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((binaryMonomial a b (-(n : K))).coeff s) ≤ 1 :=
  fun s => (binary_monomial_coeff_abs_le v a b _ s).trans (by rw [map_neg_eq_map]; exact hWitness.apply_natCast_le_one (by simp) (by simp))

theorem nonarch_j_forms_coeff_le_one {v : AbsoluteValue K ℝ} (hWitness : IsNonarchimedean v) (j : Fin 2) :
    ∀ s, v ((pp (K := K) j).coeff s) ≤ 1 := by
  fin_cases j
  · show ∀ s, v ((jNumeratorPoly2 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [j_numerator_nat_cast_expansion]
    exact nonarch_coeff_add_le_one hWitness (nonarch_coeff_add_le_one hWitness (nonarch_coeff_add_le_one hWitness (nonarch_coeff_add_le_one hWitness (nonarch_coeff_add_le_one hWitness (nonarch_coeff_add_le_one hWitness
      (nonarch_nat_monomial_coeff_le_one hWitness 6 0 256) (nonarch_neg_nat_monomial_coeff_le_one hWitness 5 1 768)) (nonarch_nat_monomial_coeff_le_one hWitness 4 2 1536))
      (nonarch_neg_nat_monomial_coeff_le_one hWitness 3 3 1792)) (nonarch_nat_monomial_coeff_le_one hWitness 2 4 1536)) (nonarch_neg_nat_monomial_coeff_le_one hWitness 1 5 768)) (nonarch_nat_monomial_coeff_le_one hWitness 0 6 256)
  · show ∀ s, v ((hMulBound6 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [j_denominator_nat_cast_expansion]
    exact nonarch_coeff_add_le_one hWitness (nonarch_coeff_add_le_one hWitness (nonarch_nat_monomial_coeff_le_one hWitness 4 2 1) (nonarch_neg_nat_monomial_coeff_le_one hWitness 3 3 2)) (nonarch_nat_monomial_coeff_le_one hWitness 2 4 1)

theorem mulHeightBound_le (L : Type*) [Field L] [NumberField L] :
    mulHeightBound (pp (K := L)) ≤ 6912 ^ totalWeight L := by
  rw [mulHeightBound_eq]
  have hn : ∏ᶠ v : nonarchAbsVal (K := L),
      ⨆ j, max (⨆ s : (pp (K := L) j).support, v.val ((pp j).coeff s)) 1 = 1 := by
    refine (finprod_congr (g := fun _ => (1 : ℝ)) fun v => ?_).trans finprod_one
    have hWitness := isNonarchimedean _ v.prop
    exact le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => nonarch_j_forms_coeff_le_one hWitness j s) zero_le_one)
      le_rfl) (Finite.le_ciSup_of_le 0 (le_max_right _ _))
  rw [hn, mul_one]
  calc (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (pp (K := L) j)).sum
        (fun _ c ↦ v c)).prod
      ≤ (archAbsVal.map fun _ ↦ (6912 : ℝ)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ => Real.iSup_nonneg fun j => by
            rw [sum_coeff_abs_eq]; exact Finset.sum_nonneg fun _ _ => v.nonneg _)
          (fun v _ => ciSup_le fun j => by rw [sum_coeff_abs_eq]; exact j_forms_coeff_sum_le_6912 v j)
    _ = 6912 ^ totalWeight L := by simp [totalWeight]

theorem eval_j_forms (g : K) :
    (fun j => eval ![g, 1] (pp j)) = ![256 * (g ^ 2 - g + 1) ^ 3, g ^ 2 * (g - 1) ^ 2] := by
  funext j
  fin_cases j
  · simp [pp, jNumeratorPoly2, eval_binary_monomial]; ring
  · simp [pp, hMulBound6, eval_binary_monomial]; ring

theorem legendre_j_log_height_bound (L : Type*) [Field L] [NumberField L] (g : L) :
    logHeight₁ (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 + 6 * logHeight₁ g := by
  have h := logHeight_eval_le (j_forms_homogeneous_six (K := L)) ![g, 1]
  rw [eval_j_forms, ← logHeight₁_div_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  have hm : max (mulHeightBound (pp (K := L))) 1 ≤ 6912 ^ totalWeight L :=
    max_le (mulHeightBound_le L) (one_le_pow₀ (by norm_num))
  have hb : Real.log (max (mulHeightBound (pp (K := L))) 1) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 := by
    calc Real.log (max (mulHeightBound (pp (K := L))) 1) ≤ Real.log (6912 ^ totalWeight L) :=
          Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
  push_cast at h
  linarith

theorem legendre_j_affine_height_number_field (L : Type) [Field L] [NumberField L] (g : L) :
    affineHeight2 (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤ 6 * affineHeight2 g + Real.log 6912 := by
  have h := legendre_j_log_height_bound L g
  rw [affine_height_normalization L, affine_height_normalization L] at h
  have hd : (0 : ℝ) < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L); exact_mod_cast this
  refine le_of_mul_le_mul_left ?_ hd
  linarith

end

end CyclicIsogenyBounds.G.LegendreJHeight


namespace CyclicIsogenyBounds.G

open NumberField IntermediateField

theorem legendre_j_height_bound : LegendreJHeightBound := by
  intro F _ _ t htProp htAux
  by_cases hi : IsIntegral ℚ t
  · have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional hi
    have : NumberField ℚ⟮t⟯ := {}
    have hg : algebraMap ℚ⟮t⟯ F (AdjoinSimple.gen ℚ t) = t := AdjoinSimple.algebraMap_gen ℚ t
    have key := LegendreJHeight.legendre_j_affine_height_number_field ℚ⟮t⟯ (AdjoinSimple.gen ℚ t)
    have e1 := affine_height_embedding_invariance ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F)
      (256 * (AdjoinSimple.gen ℚ t ^ 2 - AdjoinSimple.gen ℚ t + 1) ^ 3 /
        (AdjoinSimple.gen ℚ t ^ 2 * (AdjoinSimple.gen ℚ t - 1) ^ 2))
    have e2 := affine_height_embedding_invariance ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F) (AdjoinSimple.gen ℚ t)
    simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg] at e1 e2
    rw [e1, e2]
    exact key
  · have h0 : affineHeight2 t = 0 := by
      show absLogHeight₁ t = 0
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hi, Real.log_one]
    rw [h0, mul_zero, zero_add]
    set j := 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2) with hjInvDef
    by_cases hj : IsIntegral ℚ j
    · exfalso
      apply hi
      have : FiniteDimensional ℚ ℚ⟮j⟯ := adjoin.finiteDimensional hj
      have : Algebra.IsAlgebraic ℚ ℚ⟮j⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮j⟯
      have hden : t ^ 2 * (t - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ htProp) (pow_ne_zero _ (sub_ne_zero.mpr htAux))
      have hrel : j * (t ^ 2 * (t - 1) ^ 2) = 256 * (t ^ 2 - t + 1) ^ 3 := by
        rw [hjInvDef]; exact div_mul_cancel₀ _ hden
      have halg : IsAlgebraic ℚ⟮j⟯ t := by
        refine ⟨Polynomial.C 256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
          Polynomial.C (AdjoinSimple.gen ℚ j) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2), ?_, ?_⟩
        · intro h
          have h' := congrArg (Polynomial.eval 0) h
          norm_num at h'
        · simp only [map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
            Polynomial.aeval_X, AdjoinSimple.algebraMap_gen, map_ofNat]
          linear_combination -hrel
      exact (halg.restrictScalars ℚ).isIntegral
    · show absLogHeight₁ j ≤ Real.log 6912
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hj, Real.log_one]
      exact Real.log_nonneg (by norm_num)

end CyclicIsogenyBounds.G
