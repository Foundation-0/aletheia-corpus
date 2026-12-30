import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.TaylorBound
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.IteratedDerivationBound
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.RelationNorms
import AbelianVarieties.IsogenyEstimate.Elimination.Shears
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.ShearSizes

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.RelationPolyNorms

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

theorem kRel_le (δ : ℕ) (hδ : 1024 ≤ δ) : kRel δ + 1 ≤ δ ^ 15 := by
  have h1 : 11 ^ 10 ≤ δ ^ 4 := (show 11 ^ 10 ≤ 1024 ^ 4 by norm_num).trans (Nat.pow_le_pow_left hδ 4)
  have : kRel δ ≤ δ ^ 14 := by
    unfold kRel rho
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ h1
      _ = δ ^ 14 := by rw [← pow_add]
  have h3 : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
  calc kRel δ + 1 ≤ δ ^ 14 + δ ^ 14 := by omega
    _ ≤ δ ^ 15 := dpow_add_lt (by omega) (by norm_num) (by norm_num)

theorem polyNorm_relation_le (δ : ℕ) (hδ : 1024 ≤ δ) (N : Polynomial IntPolynomialTenVariables) (hNd : N.natDegree ≤ kRel δ)
    (hNi : ∀ i, mvNorm (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    pn N ≤ 2 ^ δ ^ 314 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  rw [coeffNormSum_eq_sum N _ Polynomial.supp_subset_range_natDegree_succ]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hNi i).trans ?_
  rw [Finset.card_range, smul_eq_mul]
  have hB : 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ δ ^ 313 := by
    have : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
      exact (Nat.add_le_add_left this _).trans (dpow_add_lt h2 (by norm_num) (by norm_num))
    exact tmul h2 le_rfl (pow_le_two_pow_pow h1 (le_two_pow_pow_of_le_pow this) le_rfl le_rfl) (by norm_num) (by norm_num)
  exact tmul h2 (le_two_pow_pow_of_le_pow ((Nat.succ_le_succ hNd).trans (kRel_le δ hδ))) hB (by norm_num) (by norm_num)

theorem T_le (δ T' : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) : T' + muE δ ≤ δ ^ 674 :=
  (Nat.add_le_add_right hT' _).trans (dpow_add_lt (by omega) (by norm_num) (by norm_num))

theorem polyNorm_combinedRelationPoly_le (δ T' c : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) (hc : c ≤ 3 * δ ^ 24)
    (lam : Fin 10 → IntPolynomialTenVariables) (hlamn : ∀ i, mvNorm (lam i) ≤ 2 ^ (δ ^ 2)) (N Pp : Polynomial IntPolynomialTenVariables) (α β' : IntPolynomialTenVariables)
    (hNd : N.natDegree ≤ kRel δ)
    (hNi : ∀ i, mvNorm (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14))
    (hk : Pp.natDegree ≤ δ ^ 43)
    (hPn : ∑ n ∈ Finset.range (Pp.natDegree + 1), mvNorm (Pp.coeff n) ≤ 2 ^ (δ ^ 892))
    (hαn : mvNorm α ≤ 2 ^ (δ ^ 1530)) (hβn : mvNorm β' ≤ 2 ^ (δ ^ 1530)) :
    pn (CombinedRelationPoly lam (muE δ) T' c N Pp α β') ≤ 2 ^ δ ^ 1533 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set T := T' + muE δ with hTdef
  have hT := T_le δ T' hδ hT'
  have hT1 : 1 ≤ T := by
    have : 1 ≤ muE δ := Nat.one_le_pow _ _ (by omega)
    omega
  have hδ674 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  set P := pn (taylorTailPolynomial (muE δ) T c) * (2 ^ (δ ^ 2)) ^ (2 * T) + 1 with hP
  have hXP := (polyNorm_X_mul_map_taylorTailPolynomial_le lam _ hM hlamn (muE δ) T c).trans (Nat.le_succ _)
  refine (coeffNormSum_Rprime_le lam (muE δ) T' c N Pp α β' P (by omega) hXP).trans ?_
  have hTf : T.factorial ≤ 2 ^ δ ^ 1348 := factorial_le_two_pow_pow h1 hT
  have hμf : (muE δ).factorial ≤ 2 ^ δ ^ 56 := factorial_le_two_pow_pow h1 (le_of_eq rfl)
  have hc3 : (c + 1) ^ 3 ≤ 2 ^ δ ^ 26 := by
    have : c + 1 ≤ δ ^ 25 := by
      have : 3 * δ ^ 24 + 1 ≤ δ * δ ^ 24 := by
        have := Nat.one_le_pow 24 δ (by omega); nlinarith
      have e : δ ^ 25 = δ * δ ^ 24 := by rw [← pow_succ']
      omega
    exact pow_le_two_pow_pow h1 (le_two_pow_pow_of_le_pow this) (show 3 ≤ δ ^ 1 by rw [pow_one]; omega) le_rfl
  have h100 : (100 * T) ^ T ≤ 2 ^ δ ^ 1349 := by
    have : 100 * T ≤ δ ^ 675 := by rw [← hδ674]; exact Nat.mul_le_mul (by omega) hT
    exact pow_le_two_pow_pow h1 (le_two_pow_pow_of_le_pow this) hT (by norm_num)
  have h3T : 3 * T + 1 ≤ 2 ^ δ ^ 675 := by
    refine le_two_pow_pow_of_le_pow ?_
    rw [← hδ674]; nlinarith
  have hMM : (2 ^ (δ ^ 2)) ^ (2 * T) ≤ 2 ^ δ ^ 677 := by
    have : 2 * T ≤ δ ^ 675 := by rw [← hδ674]; exact Nat.mul_le_mul (by omega) hT
    exact pow_le_two_pow_pow h1 (le_refl _) this (by norm_num)
  have hb1 : (c + 1) ^ 3 * (muE δ).factorial ≤ 2 ^ δ ^ 57 := tmul h2 hc3 hμf (by norm_num) (by norm_num)
  have hb2 : (c + 1) ^ 3 * (muE δ).factorial * T.factorial ≤ 2 ^ δ ^ 1349 :=
    tmul h2 hb1 hTf (by norm_num) (by norm_num)
  have hb3 : (c + 1) ^ 3 * (muE δ).factorial * T.factorial * (100 * T) ^ T ≤ 2 ^ δ ^ 1350 :=
    tmul h2 hb2 h100 (by norm_num) (by norm_num)
  have hb : pn (taylorTailPolynomial (muE δ) T c) ≤ 2 ^ δ ^ 1351 := (polyNorm_taylorTailPolynomial_le _ _ _).trans
    (tmul h2 h3T hb3 (by norm_num) (by norm_num))
  have hPb : P ≤ 2 ^ δ ^ 1353 :=
    add_le_two_pow_pow h2 (tmul (e := 1352) h2 hb hMM (by norm_num) (by norm_num)) (show 1 ≤ 2 ^ δ ^ 0 by simp) (by norm_num) (by norm_num)
  have hPk : P ^ Pp.natDegree ≤ 2 ^ δ ^ 1396 := pow_le_two_pow_pow h1 hPb hk (by norm_num)
  have hTk : T.factorial ^ Pp.natDegree ≤ 2 ^ δ ^ 1391 := pow_le_two_pow_pow h1 hTf hk (by norm_num)
  have hN := polyNorm_relation_le δ hδ N hNd hNi
  have f1 : T.factorial ^ Pp.natDegree * mvNorm α ≤ 2 ^ δ ^ 1531 := tmul h2 hTk hαn (by norm_num) (by norm_num)
  have f2 : T.factorial ^ Pp.natDegree * mvNorm α * pn N ≤ 2 ^ δ ^ 1532 :=
    tmul h2 f1 hN (by norm_num) (by norm_num)
  have g1 : (∑ n ∈ Finset.range (Pp.natDegree + 1), mvNorm (Pp.coeff n)) * T.factorial ^ Pp.natDegree ≤
      2 ^ δ ^ 1392 := tmul h2 hPn hTk (by norm_num) (by norm_num)
  have g2 : (∑ n ∈ Finset.range (Pp.natDegree + 1), mvNorm (Pp.coeff n)) * T.factorial ^ Pp.natDegree *
      P ^ Pp.natDegree ≤ 2 ^ δ ^ 1397 := tmul h2 g1 hPk (by norm_num) (by norm_num)
  have g3 := tmul h2 hβn g2 (show 1530 < 1531 by norm_num) (by norm_num)
  exact add_le_two_pow_pow h2 f2 g3 (by norm_num) (by norm_num)

theorem padic_step {F : Type*} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
    (ξ2 : Fin 10 → F) (hξ2 : ∀ i, Core.finitePlaceAbs p (ξ2 i) ≤ 1) (t : F) (ht : Core.finitePlaceAbs p t ≤ 1) (T' : ℕ)
    (Fx' : IntPolynomialTenVariables) (Rel A : Fin 10 → Polynomial IntPolynomialTenVariables) (s : Finset (Fin 10))
    (hcong : ∀ i < T', (Polynomial.C Fx' - ∑ j ∈ s, A j * Rel j).coeff i = 0)
    (hrel : ∀ j ∈ s, Core.finitePlaceAbs p (((Rel j).map (ev ξ2)).eval t) ≤ Core.finitePlaceAbs p t ^ T') :
    Core.finitePlaceAbs p (aeval ξ2 Fx') ≤ Core.finitePlaceAbs p t ^ T' := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.2 hcong
  have h := congrArg (fun P => (P.map (ev ξ2)).eval t) hQ
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  have e : aeval ξ2 Fx' = ∑ j ∈ s, ((A j).map (ev ξ2)).eval t * ((Rel j).map (ev ξ2)).eval t +
      t ^ T' * (Q.map (ev ξ2)).eval t := by
    rw [← h]; simp [ev]
  have hpos : 0 ≤ Core.finitePlaceAbs p t ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
  rw [e]
  refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F p _ _).trans (max_le ?_ ?_)
  · refine finitePlaceAbs_sum_le p _ _ _ hpos fun j hj => ?_
    rw [finitePlaceAbs_mul]
    have ha : Core.finitePlaceAbs p (((A j).map (ev ξ2)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact finitePlaceAbs_eval₂_le p ξ2 hξ2 _ t ht
    calc _ ≤ 1 * Core.finitePlaceAbs p t ^ T' := mul_le_mul ha (hrel j hj) (AbsoluteValue.nonneg _ _) zero_le_one
      _ = _ := one_mul _
  · show Core.finitePlaceAbs p _ ≤ _
    rw [finitePlaceAbs_mul, finitePlaceAbs_pow]
    have hq : Core.finitePlaceAbs p ((Q.map (ev ξ2)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact finitePlaceAbs_eval₂_le p ξ2 hξ2 _ t ht
    calc _ ≤ Core.finitePlaceAbs p t ^ T' * 1 := mul_le_mul_of_nonneg_left hq hpos
      _ = _ := mul_one _

def exI (z D1 : ℕ) (ι : Fin z → Fin D1) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if h : k.val < z then (ι ⟨k.val, h⟩).val else 0

theorem boxExponent_apply (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) :
    exI z D1 ι k = if h : k.val < z then (ι ⟨k.val, h⟩).val else 0 := by
  simp [exI]

theorem boxExponent_injective₂ (z D1 : ℕ) (hz : z ≤ 10) : Function.Injective (exI z D1) := by
  intro a b h
  funext k
  have := DFunLike.congr_fun h ⟨k.val, by omega⟩
  simp only [boxExponent_apply, k.isLt, dif_pos] at this
  exact Fin.ext this

theorem boxExponent_le (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) : exI z D1 ι k ≤ D1 := by
  rw [boxExponent_apply]; split_ifs <;> omega

theorem Psi_deg (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (exI z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc _ ≤ ∑ _k : Fin 10, D1 := Finset.sum_le_sum fun k _ => boxExponent_le z D1 ι k
    _ = 10 * D1 := by simp

theorem Psi_vars (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (exI z D1 ι) (1 : ℤ)).vars ⊆ sVars z := by
  rw [vars_monomial one_ne_zero]
  intro k hk
  rw [Finsupp.mem_support_iff, boxExponent_apply] at hk
  simp only [sVars, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h; exact hk (dif_neg h)

theorem Psi_norm (e : Fin 10 →₀ ℕ) : mvNorm (monomial e (1 : ℤ)) ≤ 1 := by
  classical
  rw [mvNorm, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  rfl

theorem coeff_sum_smul_monomial_boxExponent (z D1 : ℕ) (hz : z ≤ 10) (v : (Fin z → Fin D1) → ℤ) (ι0 : Fin z → Fin D1) :
    (∑ ι, v ι • monomial (exI z D1 ι) (1 : ℤ)).coeff (exI z D1 ι0) = v ι0 := by
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single ι0 (fun b _ hb => by rw [if_neg ((boxExponent_injective₂ z D1 hz).ne hb), mul_zero])
    (by simp)]
  simp

theorem vars_sum_smul_monomial_subset (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (exI z D1 ι) (1 : ℤ)).vars ⊆ sVars z := by
  classical
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun ι _ => ?_)
  rw [smul_eq_C_mul]
  refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) (Psi_vars z D1 ι))

theorem totalDegree_sum_smul_monomial_le (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (exI z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ =>
    (totalDegree_smul_le _ _).trans (Psi_deg z D1 ι))

theorem mvNorm_sum_smul_monomial_le (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) (B : ℕ) (hv : ∀ ι, (v ι).natAbs ≤ B) :
    mvNorm (∑ ι, v ι • monomial (exI z D1 ι) (1 : ℤ)) ≤ D1 ^ z * B := by
  refine ((normTotalDegreeSumLe_holds _ _ _ _).1).trans ?_
  calc _ ≤ ∑ _ι : Fin z → Fin D1, B := Finset.sum_le_sum fun ι _ => by
        rw [smul_eq_C_mul]
        refine (mvNorm_mul_le _ _).trans ?_
        calc _ ≤ (v ι).natAbs * 1 := Nat.mul_le_mul (mvNorm_C_le _) (Psi_norm _)
          _ ≤ B := by rw [mul_one]; exact hv ι
    _ = D1 ^ z * B := by simp

theorem vars_shearInv_subset (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (shearInv j c i).vars ⊆ {i, j} := by
  classical
  unfold shearInv
  split_ifs
  · refine (vars_sub_subset _).trans (Finset.union_subset ?_ ?_)
    · rw [vars_X]; simp
    · refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) ?_)
      rw [vars_X]; simp
  · rw [vars_X]; simp

end
end IsogenyEstimate.X.RelationPolyNorms
