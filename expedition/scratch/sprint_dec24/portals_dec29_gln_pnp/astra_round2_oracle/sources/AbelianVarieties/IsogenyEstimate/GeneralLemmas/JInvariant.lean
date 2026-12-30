import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.AssemblyStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G.JInvariantHeightBound

open Height MvPolynomial AdmissibleAbsValues

noncomputable section

variable {K : Type*} [Field K]

def mon (a b : ℕ) (c : K) : MvPolynomial (Fin 2) K :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

theorem mon_homog (a b : ℕ) (c : K) : (mon a b c).IsHomogeneous (a + b) :=
  isHomogeneous_monomial c (by simp)

theorem mon_eval (a b : ℕ) (c : K) (x : Fin 2 → K) :
    eval x (mon a b c) = c * x 0 ^ a * x 1 ^ b := by
  rw [mon, eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [mul_assoc]

theorem nrm_eq (v : AbsoluteValue K ℝ) (p : MvPolynomial (Fin 2) K) :
    (AddMonoidAlgebra.coeff p).sum (fun _ c => v c) = ∑ s ∈ p.support, v (p.coeff s) := rfl

theorem nrm_add (v : AbsoluteValue K ℝ) (p q : MvPolynomial (Fin 2) K) :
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

theorem nrm_mon (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) :
    ∑ s ∈ (mon a b c).support, v ((mon a b c).coeff s) ≤ v c := by
  classical
  calc ∑ s ∈ (mon a b c).support, v ((mon a b c).coeff s)
      ≤ ∑ s ∈ {Finsupp.single 0 a + Finsupp.single 1 b}, v ((mon a b c).coeff s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_monomial_subset) (fun _ _ _ => v.nonneg _)
    _ = v c := by rw [Finset.sum_singleton, mon, coeff_monomial, if_pos rfl]

theorem coeff_mon_le (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) (s : Fin 2 →₀ ℕ) :
    v ((mon a b c).coeff s) ≤ v c := by
  classical
  rw [mon, coeff_monomial]
  split_ifs
  · exact le_rfl
  · rw [map_zero]; exact v.nonneg _

def P0 : MvPolynomial (Fin 2) K :=
  mon 6 0 (256 : K) + mon 5 1 (-768) + mon 4 2 1536 + mon 3 3 (-1792) + mon 2 4 1536 +
    mon 1 5 (-768) + mon 0 6 256

def P1 : MvPolynomial (Fin 2) K :=
  mon 4 2 (1 : K) + mon 3 3 (-2) + mon 2 4 1

def pp : Fin 2 → MvPolynomial (Fin 2) K := ![P0, P1]

theorem pp_isHomogeneous : ∀ i, (pp (K := K) i).IsHomogeneous 6 := by
  intro i
  fin_cases i
  · simp only [pp, Fin.zero_eta, Matrix.cons_val_zero, P0]
    exact (((((((mon_homog 6 0 _).add (mon_homog 5 1 _)).add (mon_homog 4 2 _)).add
      (mon_homog 3 3 _)).add (mon_homog 2 4 _)).add (mon_homog 1 5 _)).add (mon_homog 0 6 _))
  · simp only [pp, Fin.mk_one, Matrix.cons_val_one, P1]
    exact ((mon_homog 4 2 _).add (mon_homog 3 3 _)).add (mon_homog 2 4 _)

theorem nrm_add_le (v : AbsoluteValue K ℝ) {p q : MvPolynomial (Fin 2) K} {A B : ℝ}
    (hp : ∑ s ∈ p.support, v (p.coeff s) ≤ A) (hq : ∑ s ∈ q.support, v (q.coeff s) ≤ B) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤ A + B :=
  (nrm_add v p q).trans (add_le_add hp hq)

theorem nrm_mon_le (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (mon a b (n : K)).support, v ((mon a b (n : K)).coeff s) ≤ n :=
  (nrm_mon v a b _).trans (v.apply_nat_le_self n)

theorem nrm_mon_neg_le (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (mon a b (-(n : K))).support, v ((mon a b (-(n : K))).coeff s) ≤ n :=
  (nrm_mon v a b _).trans (by rw [map_neg_eq_map]; exact v.apply_nat_le_self n)

theorem P0_eq : (P0 : MvPolynomial (Fin 2) K) =
    mon 6 0 ((256 : ℕ) : K) + mon 5 1 (-((768 : ℕ) : K)) + mon 4 2 ((1536 : ℕ) : K) +
      mon 3 3 (-((1792 : ℕ) : K)) + mon 2 4 ((1536 : ℕ) : K) + mon 1 5 (-((768 : ℕ) : K)) +
      mon 0 6 ((256 : ℕ) : K) := by
  simp only [P0, Nat.cast_ofNat]

theorem P1_eq : (P1 : MvPolynomial (Fin 2) K) =
    mon 4 2 ((1 : ℕ) : K) + mon 3 3 (-((2 : ℕ) : K)) + mon 2 4 ((1 : ℕ) : K) := by
  simp only [P1, Nat.cast_ofNat, Nat.cast_one]

theorem jInvariant_polynomial_norm_sum (v : AbsoluteValue K ℝ) (j : Fin 2) :
    ∑ s ∈ (pp (K := K) j).support, v ((pp j).coeff s) ≤ 6912 := by
  fin_cases j
  · show ∑ s ∈ (P0 : MvPolynomial (Fin 2) K).support, v (P0.coeff s) ≤ 6912
    rw [P0_eq]
    have := nrm_add_le v (nrm_add_le v (nrm_add_le v (nrm_add_le v (nrm_add_le v (nrm_add_le v
      (nrm_mon_le v 6 0 256) (nrm_mon_neg_le v 5 1 768)) (nrm_mon_le v 4 2 1536))
      (nrm_mon_neg_le v 3 3 1792)) (nrm_mon_le v 2 4 1536)) (nrm_mon_neg_le v 1 5 768))
      (nrm_mon_le v 0 6 256)
    refine this.trans (le_of_eq ?_)
    norm_num
  · show ∑ s ∈ (P1 : MvPolynomial (Fin 2) K).support, v (P1.coeff s) ≤ 6912
    rw [P1_eq]
    have := nrm_add_le v (nrm_add_le v (nrm_mon_le v 4 2 1) (nrm_mon_neg_le v 3 3 2))
      (nrm_mon_le v 2 4 1)
    refine this.trans ?_
    norm_num

theorem abs_coeff_add_le_one {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p q : MvPolynomial (Fin 2) K}
    (hp : ∀ s, v (p.coeff s) ≤ 1) (hq : ∀ s, v (q.coeff s) ≤ 1) :
    ∀ s, v ((p + q).coeff s) ≤ 1 :=
  fun s => by rw [MvPolynomial.coeff_add]; exact (hv _ _).trans (max_le (hp s) (hq s))

theorem abs_coeff_mon_natCast_le_one {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((mon a b (n : K)).coeff s) ≤ 1 :=
  fun s => (coeff_mon_le v a b _ s).trans (hv.apply_natCast_le_one (by simp) (by simp))

theorem abs_coeff_mon_neg_natCast_le_one {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((mon a b (-(n : K))).coeff s) ≤ 1 :=
  fun s => (coeff_mon_le v a b _ s).trans (by rw [map_neg_eq_map]; exact hv.apply_natCast_le_one (by simp) (by simp))

theorem absoluteValue_coeff_pp_bound {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (j : Fin 2) :
    ∀ s, v ((pp (K := K) j).coeff s) ≤ 1 := by
  fin_cases j
  · show ∀ s, v ((P0 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [P0_eq]
    exact abs_coeff_add_le_one hv (abs_coeff_add_le_one hv (abs_coeff_add_le_one hv (abs_coeff_add_le_one hv (abs_coeff_add_le_one hv (abs_coeff_add_le_one hv
      (abs_coeff_mon_natCast_le_one hv 6 0 256) (abs_coeff_mon_neg_natCast_le_one hv 5 1 768)) (abs_coeff_mon_natCast_le_one hv 4 2 1536))
      (abs_coeff_mon_neg_natCast_le_one hv 3 3 1792)) (abs_coeff_mon_natCast_le_one hv 2 4 1536)) (abs_coeff_mon_neg_natCast_le_one hv 1 5 768)) (abs_coeff_mon_natCast_le_one hv 0 6 256)
  · show ∀ s, v ((P1 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [P1_eq]
    exact abs_coeff_add_le_one hv (abs_coeff_add_le_one hv (abs_coeff_mon_natCast_le_one hv 4 2 1) (abs_coeff_mon_neg_natCast_le_one hv 3 3 2)) (abs_coeff_mon_natCast_le_one hv 2 4 1)

theorem bound_le (L : Type*) [Field L] [NumberField L] :
    mulHeightBound (pp (K := L)) ≤ 6912 ^ totalWeight L := by
  rw [mulHeightBound_eq]
  have hn : ∏ᶠ v : nonarchAbsVal (K := L),
      ⨆ j, max (⨆ s : (pp (K := L) j).support, v.val ((pp j).coeff s)) 1 = 1 := by
    refine (finprod_congr (g := fun _ => (1 : ℝ)) fun v => ?_).trans finprod_one
    have hv := isNonarchimedean _ v.prop
    exact le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => absoluteValue_coeff_pp_bound hv j s) zero_le_one)
      le_rfl) (Finite.le_ciSup_of_le 0 (le_max_right _ _))
  rw [hn, mul_one]
  calc (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (pp (K := L) j)).sum
        (fun _ c ↦ v c)).prod
      ≤ (archAbsVal.map fun _ ↦ (6912 : ℝ)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ => Real.iSup_nonneg fun j => by
            rw [nrm_eq]; exact Finset.sum_nonneg fun _ _ => v.nonneg _)
          (fun v _ => ciSup_le fun j => by rw [nrm_eq]; exact jInvariant_polynomial_norm_sum v j)
    _ = 6912 ^ totalWeight L := by simp [totalWeight]

theorem eval_pp_eq_jInvariant_pair (g : K) :
    (fun j => eval ![g, 1] (pp j)) = ![256 * (g ^ 2 - g + 1) ^ 3, g ^ 2 * (g - 1) ^ 2] := by
  funext j
  fin_cases j
  · simp [pp, P0, mon_eval]; ring
  · simp [pp, P1, mon_eval]; ring

theorem nf_log (L : Type*) [Field L] [NumberField L] (g : L) :
    logHeight₁ (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 + 6 * logHeight₁ g := by
  have h := logHeight_eval_le (pp_isHomogeneous (K := L)) ![g, 1]
  rw [eval_pp_eq_jInvariant_pair, ← logHeight₁_div_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  have hm : max (mulHeightBound (pp (K := L))) 1 ≤ 6912 ^ totalWeight L :=
    max_le (bound_le L) (one_le_pow₀ (by norm_num))
  have hb : Real.log (max (mulHeightBound (pp (K := L))) 1) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 := by
    calc Real.log (max (mulHeightBound (pp (K := L))) 1) ≤ Real.log (6912 ^ totalWeight L) :=
          Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
  push_cast at h
  linarith

theorem logHeight_legendre_jInvariant_le (L : Type) [Field L] [NumberField L] (g : L) :
    hgt (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤ 6 * hgt g + Real.log 6912 := by
  have h := nf_log L g
  rw [logHeightEqDegreeMulAbsHeight_holds L, logHeightEqDegreeMulAbsHeight_holds L] at h
  have hd : (0 : ℝ) < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L); exact_mod_cast this
  refine le_of_mul_le_mul_left ?_ hd
  linarith

end

end IsogenyEstimate.G.JInvariantHeightBound


namespace IsogenyEstimate.G

open NumberField IntermediateField

theorem jInvariantHeightBound₂_holds : JInvariantHeightBound₂ := by
  intro F _ _ t ht0 ht1
  by_cases hi : IsIntegral ℚ t
  · have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional hi
    have : NumberField ℚ⟮t⟯ := {}
    have hg : algebraMap ℚ⟮t⟯ F (AdjoinSimple.gen ℚ t) = t := AdjoinSimple.algebraMap_gen ℚ t
    have key := JInvariantHeightBound.logHeight_legendre_jInvariant_le ℚ⟮t⟯ (AdjoinSimple.gen ℚ t)
    have e1 := absHeightFieldMapInvariant_holds ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F)
      (256 * (AdjoinSimple.gen ℚ t ^ 2 - AdjoinSimple.gen ℚ t + 1) ^ 3 /
        (AdjoinSimple.gen ℚ t ^ 2 * (AdjoinSimple.gen ℚ t - 1) ^ 2))
    have e2 := absHeightFieldMapInvariant_holds ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F) (AdjoinSimple.gen ℚ t)
    simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg] at e1 e2
    rw [e1, e2]
    exact key
  · have h0 : hgt t = 0 := by
      show absLogHeight₁ t = 0
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hi, Real.log_one]
    rw [h0, mul_zero, zero_add]
    set j := 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2) with hjdef
    by_cases hj : IsIntegral ℚ j
    · exfalso
      apply hi
      have : FiniteDimensional ℚ ℚ⟮j⟯ := adjoin.finiteDimensional hj
      have : Algebra.IsAlgebraic ℚ ℚ⟮j⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮j⟯
      have hden : t ^ 2 * (t - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ (sub_ne_zero.mpr ht1))
      have hrel : j * (t ^ 2 * (t - 1) ^ 2) = 256 * (t ^ 2 - t + 1) ^ 3 := by
        rw [hjdef]; exact div_mul_cancel₀ _ hden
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

end IsogenyEstimate.G
