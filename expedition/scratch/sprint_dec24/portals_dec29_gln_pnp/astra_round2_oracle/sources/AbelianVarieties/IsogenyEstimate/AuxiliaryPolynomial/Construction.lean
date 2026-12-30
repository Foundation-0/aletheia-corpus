import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.TaylorBound
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.IteratedDerivationBound
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.RelationNorms
import AbelianVarieties.IsogenyEstimate.Elimination.Shears
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.ShearSizes
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.ConstructionLemmas
import AbelianVarieties.IsogenyEstimate.Elimination.CountInteger

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.RelationPolyNorms

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

theorem cx_bind_shearInv_theta (δ z D1 T' : ℕ) (hδ : 1024 ≤ δ) (hz10 : z ≤ 10) (hyp124 : D1 ≤ δ ^ 673) (hD1 : 1 ≤ D1)
    (hT'le : T' ≤ δ ^ 673) (j2 w : Fin 10) (c1 c2 : Fin 10 → ℕ) (hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1)
    (hc2 : ∀ i, c2 i ≤ δ ^ 62 + 1) (v : (Fin z → Fin D1) → ℤ)
    (hvb : ∀ ι, |v ι| ≤ 2 ^ ((Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10) *
      (2 * δ ^ 1534 + (Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10)))) :
    HasDegreeAndNormLe (bind₁ (shearInv w c1) (bind₁ (shearInv j2 c2) (∑ ι, v ι • monomial (exI z D1 ι) (1 : ℤ))))
      (Theta δ) := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set Fx' : IntPolynomialTenVariables := ∑ ι, v ι • monomial (exI z D1 ι) (1 : ℤ) with hFx'
  have hD0 : 10 * D1 ≤ δ ^ 674 := by
    calc 10 * D1 ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) hyp124
      _ = δ ^ 674 := by rw [← pow_succ']
  have hdegF : Fx'.totalDegree ≤ δ ^ 674 := (totalDegree_sum_smul_monomial_le z D1 v).trans hD0
  have c1' : D1 ^ z ≤ δ ^ 6730 :=
    calc D1 ^ z ≤ D1 ^ 10 := Nat.pow_le_pow_right hD1 hz10
      _ ≤ (δ ^ 673) ^ 10 := Nat.pow_le_pow_left hyp124 10
      _ = δ ^ 6730 := by rw [← pow_mul]
  have hNu : Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8045 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have c2' : δ ^ 63 * T' ≤ δ ^ 736 := by
      calc _ ≤ δ ^ 63 * δ ^ 673 := Nat.mul_le_mul le_rfl hT'le
        _ = δ ^ 736 := by rw [← pow_add]
    have c3 : 10 * D1 + δ ^ 63 * T' + 1 ≤ δ ^ 737 := by
      have a1 : δ ^ 674 ≤ δ ^ 736 := Nat.pow_le_pow_right h1 (by norm_num)
      have a2 : 1 ≤ δ ^ 736 := Nat.one_le_pow _ _ (by omega)
      have a3 : 3 * δ ^ 736 ≤ δ ^ 737 := by
        calc 3 * δ ^ 736 ≤ δ * δ ^ 736 := Nat.mul_le_mul_right _ (by omega)
          _ = δ ^ 737 := by rw [← pow_succ']
      omega
    have c4 : 10 * T' ≤ δ ^ 674 := by
      calc 10 * T' ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) hT'le
        _ = δ ^ 674 := by rw [← pow_succ']
    have c5 : 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8044 := by
      calc _ ≤ δ ^ 674 * (δ ^ 737) ^ 10 := Nat.mul_le_mul c4 (Nat.pow_le_pow_left c3 10)
        _ = δ ^ 8044 := by rw [← pow_mul, ← pow_add]
    exact (Nat.add_le_add c1' c5).trans (dpow_add_lt h2 (by norm_num) (by norm_num))
  set NuX := Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 with hNuX
  have hE : NuX * (2 * δ ^ 1534 + NuX) ≤ δ ^ 16091 := by
    have : 2 * δ ^ 1534 + NuX ≤ δ ^ 8046 := by
      have : 2 * δ ^ 1534 ≤ δ ^ 1535 := by
        calc 2 * δ ^ 1534 ≤ δ * δ ^ 1534 := Nat.mul_le_mul_right _ h2
          _ = δ ^ 1535 := by rw [← pow_succ']
      exact (Nat.add_le_add this hNu).trans (dpow_add_lt h2 (by norm_num) (by norm_num))
    calc _ ≤ δ ^ 8045 * δ ^ 8046 := Nat.mul_le_mul hNu this
      _ = δ ^ 16091 := by rw [← pow_add]
  have hvb' : ∀ ι, (v ι).natAbs ≤ 2 ^ δ ^ 16091 := fun ι => by
    have h4 : (2 : ℤ) ^ (NuX * (2 * δ ^ 1534 + NuX)) ≤ 2 ^ δ ^ 16091 :=
      pow_le_pow_right₀ (by norm_num) hE
    have h5 := (hvb ι).trans h4
    rw [← Int.natCast_natAbs] at h5
    exact_mod_cast h5
  have h63 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (dpow_add_lt h2 (by norm_num) (by norm_num))
  have h15 : δ ^ 14 + 1 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 14 + 1 + 1 ≤ δ ^ 14 + δ ^ 14 by omega).trans (dpow_add_lt h2 (by norm_num) (by norm_num))
  have hF1 : mvNorm Fx' ≤ 2 ^ δ ^ 16092 :=
    (mvNorm_sum_smul_monomial_le z D1 v _ hvb').trans (tmul h2 (le_two_pow_pow_of_le_pow c1') le_rfl (by norm_num) (by norm_num))
  have hF2 : mvNorm (bind₁ (shearInv j2 c2) Fx') ≤ 2 ^ δ ^ 16093 :=
    (mvNorm_bind_shearInv_le j2 c2 _ hc2 Fx').trans (tmul h2 hF1 (pow_le_two_pow_pow h1 (le_two_pow_pow_of_le_pow h63) hdegF (show 63 + 674 ≤ 737 by norm_num))
      (by norm_num) (by norm_num))
  have hdegF2 : (bind₁ (shearInv j2 c2) Fx').totalDegree ≤ δ ^ 674 := by
    rw [totalDegree_bind_shearInv j2 c2 _ hc2]; exact hdegF
  refine ⟨?_, ?_⟩
  · rw [totalDegree_bind_shearInv w c1 _ hc1]
    refine hdegF2.trans ?_
    unfold Theta; exact Nat.pow_le_pow_right h1 (by norm_num)
  · refine (mvNorm_bind_shearInv_le w c1 _ hc1 _).trans ((tmul h2 hF2 (pow_le_two_pow_pow h1 (le_two_pow_pow_of_le_pow h15) hdegF2
      (show 15 + 674 ≤ 689 by norm_num)) (show 16093 < 16094 by norm_num) (by norm_num)).trans ?_)
    unfold Theta; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right h1 (by norm_num))

set_option maxHeartbeats 400000 in
theorem auxiliaryPolynomial_construction : X4c := by
  intro F _ _ y q z δ K ξ lam mu m hK hKδ hS w hw c1 hc1 c N Pp α β' hc hN0 hNd hNi hPv hPd hPn
    hαv hβv hαd hβd hαn hβn hbv hb0 hbd hNξ
  obtain ⟨hz10, hLP, hlamξ, hTri, hmξ⟩ := hS
  have hδ : 1024 ≤ δ := hK.trans hKδ
  have hK1 : 1 ≤ K := by omega
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  obtain ⟨hT'le, hsum, -, hyp124⟩ := sizes δ K hδ hK1 hKδ
  set b' := α * N.coeff 0 + β' * Pp.leadingCoeff with hb'
  have hb'ne : b' ≠ 0 := by
    intro h; rw [h, totalDegree_zero] at hb0; exact lt_irrefl _ hb0
  have hz2 : 2 ≤ z := by
    by_contra hz
    have e : sVars (z - 1) = ∅ := by ext i; simp [sVars]; omega
    rw [e, Finset.subset_empty] at hbv
    have e2 := (vars_eq_empty_iff_eq_C).1 hbv
    rw [e2, totalDegree_C] at hb0; exact lt_irrefl _ hb0
  set j2 : Fin 10 := ⟨z - 2, by omega⟩ with hj2
  have hj2w : j2 < w := by rw [Fin.lt_def]; simp only [j2]; omega
  have hbel : b'.vars ⊆ below j2 := hbv.trans (by
    intro i; simp only [sVars, below, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j2]; omega)
  obtain ⟨c2, hc2b, -, -, hLc2⟩ := E1a_holds 10 j2 b' hb'ne hbel ℚ 1 0 (Or.inl one_ne_zero)
  have hc2 : ∀ i, c2 i ≤ δ ^ 62 + 1 := fun i => (hc2b i).trans (by omega)
  set S2 : IntPolynomialTenVariables →+* IntPolynomialTenVariables := (bind₁ (shear j2 c2) : IntPolynomialTenVariables →ₐ[ℤ] IntPolynomialTenVariables).toRingHom with hS2
  set D1 := δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 with hD1
  set T' := K * (10 * D1) with hT'
  set μ := muE δ with hμ
  set k := Pp.natDegree with hk'
  have hk : k ≤ δ ^ 43 := le_trans (Nat.le_add_left _ _) (hPd k le_rfl)
  have hPW : ∀ n, (Pp.coeff n).totalDegree ≤ δ ^ 43 := fun n => by
    by_cases hn : n ≤ k
    · exact le_trans (Nat.le_add_right _ _) (hPd n hn)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hlam1 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => deg_le_one_of_hom _ (hLP.1 i).1
  have hbd' : ∀ p : IntPolynomialTenVariables, (((bind₁ lam : IntPolynomialTenVariables →ₐ[ℤ] IntPolynomialTenVariables) : IntPolynomialTenVariables →+* IntPolynomialTenVariables) p).totalDegree ≤ p.totalDegree :=
    fun p => (G4subst_holds _ _ p lam).2 hlam1
  have hX1 : HasLinearCoeffDegreeBound (Polynomial.X * (taylorTailPolynomial μ (T' + μ) c).map (bind₁ lam)) 0 (2 * μ + 5) :=
    Wd_mono (Wd_shift (Wd_mul (Wd_X 2) (Wd_map _ hbd' (hasLinearCoeffDegreeBound_taylorTailPolynomial μ (T' + μ) c)))
      (Polynomial.coeff_X_mul_zero _)) le_rfl (by omega)
  have hX0 : HasLinearCoeffDegreeBound (Polynomial.X * (taylorTailPolynomial μ (T' + μ) c).map (bind₁ lam)) (0 + 2 * (T' + μ)) 0 :=
    Wd_mul (Wd_X 0) (Wd_map _ hbd' (hasLinearCoeffDegreeBound_taylorTailPolynomial_zero μ (T' + μ) c))
  have hNW : HasLinearCoeffDegreeBound N (δ ^ 14) 0 := fun n => by simpa using (hNi n).2.1
  have hRW1 := combinedRelationPoly_hasLinearCoeffDegreeBound_gen lam μ T' c N Pp α β' 0 (2 * μ + 5) (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hX1 hαd hβd hNW hPW
  have hRW0 := combinedRelationPoly_hasLinearCoeffDegreeBound_gen lam μ T' c N Pp α β' (0 + 2 * (T' + μ)) 0 (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hX0 hαd hβd hNW hPW
  have hT := T_le δ T' hδ hT'le

  have hδ674 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hDall : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * (0 + 2 * (T' + μ)))) ≤ δ ^ 720 := by
    have e1 : k * (0 + 2 * (T' + μ)) ≤ δ ^ 718 := by
      calc _ ≤ δ ^ 43 * (δ * δ ^ 674) := Nat.mul_le_mul hk (by nlinarith)
        _ = δ ^ 718 := by rw [← pow_succ', ← pow_add]
    have a1 : δ ^ 62 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 14 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : δ ^ 43 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a4 : 5 * δ ^ 718 ≤ δ ^ 720 := by
      have : δ ^ 720 = δ ^ 2 * δ ^ 718 := by rw [← pow_add]
      rw [this]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have hlamn : ∀ i, mvNorm (lam i) ≤ 2 ^ (δ ^ 2) := fun i => (hLP.1 i).2
  have hRn := polyNorm_combinedRelationPoly_le δ T' c hδ hT'le hc lam hlamn N Pp α β' hNd (fun i => (hNi i).2.2) hk hPn hαn hβn
  have hN := polyNorm_relation_le δ hδ N hNd (fun i => (hNi i).2.2)
  have h63 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (dpow_add_lt h2 (by norm_num) (by norm_num))
  have hsubstTotalDegree : ∀ p : IntPolynomialTenVariables, (S2 p).totalDegree = p.totalDegree := fun p => sh_deg j2 c2 _ hc2 p
  have hsubstNormLe : ∀ p : IntPolynomialTenVariables, mvNorm (S2 p) ≤ mvNorm p * (δ ^ 62 + 1 + 1) ^ p.totalDegree :=
    fun p => sh_norm j2 c2 _ hc2 p
  have hsubstLead : ∀ j', j2 < j' → ∀ H : IntPolynomialTenVariables, Lead j' H → Lead j' (S2 H) :=
    fun j' h H hH => Lead_sh j2 c2 _ hc2 j' h H hH
  set base : Fin 10 → Polynomial IntPolynomialTenVariables := fun j =>
    if j = j2 then CombinedRelationPoly lam μ T' c N Pp α β' else if j = w then N else Polynomial.C (m j) with hbase
  set Rel : Fin 10 → Polynomial IntPolynomialTenVariables := fun j => (base j).map S2 with hRel
  have hcase : ∀ j : Fin 10, z - 2 ≤ j.val → j = j2 ∨ j = w ∨ (z ≤ j.val ∧ j ≠ j2 ∧ j ≠ w) := by
    intro j hj
    by_cases a : j = j2
    · exact Or.inl a
    · by_cases b : j = w
      · exact Or.inr (Or.inl b)
      · refine Or.inr (Or.inr ⟨?_, a, b⟩)
        have a' : j.val ≠ z - 2 := fun h => a (Fin.ext h)
        have b' : j.val ≠ w.val := fun h => b (Fin.ext h)
        omega
  have hb2 : base j2 = CombinedRelationPoly lam μ T' c N Pp α β' := by simp [hbase]
  have hbw : base w = N := by simp [hbase, (ne_of_lt hj2w).symm]
  have hbo : ∀ j, j ≠ j2 → j ≠ w → base j = Polynomial.C (m j) := fun j a b => by simp [hbase, a, b]
  have hnfact : ((((T' + μ).factorial ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  have hR0 : (Rel j2).coeff 0 = C (((T' + μ).factorial ^ k : ℕ) : ℤ) * bind₁ (shear j2 c2) b' := by
    show (Polynomial.map S2 (base j2)).coeff 0 = _
    rw [Polynomial.coeff_map, hb2, combinedRelationPoly_coeff0, map_mul, hS2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_C_right, b', hk']

  have hLead : ∀ j : Fin 10, z - 2 ≤ j.val → Lead j ((Rel j).coeff 0) := by
    intro j hj
    rcases hcase j hj with h | h | ⟨hjz, a, b⟩
    · rw [h, hR0]; exact lead_C_mul j2 _ hnfact _ ⟨hLc2, by rw [sh_deg j2 c2 _ hc2]; exact hb0⟩
    · rw [h]; show Lead w ((Polynomial.map S2 (base w)).coeff 0)
      rw [Polynomial.coeff_map, hbw]; exact hsubstLead w hj2w _ hN0
    · show Lead j ((Polynomial.map S2 (base j)).coeff 0)
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero]
      exact hsubstLead j (by rw [Fin.lt_def]; simp only [j2]; omega) _ (hTri j hjz).1
  have hAb : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0)) + (2 * μ + 5) ≤ δ ^ 63 := by
    have a1 : δ ^ 14 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 43 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : μ ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a4 : 5 ≤ δ ^ 62 := (show 5 ≤ δ by omega).trans (Nat.le_self_pow (by norm_num) δ)
    have a5 : 7 * δ ^ 62 ≤ δ ^ 63 := by rw [pow_succ]; nlinarith
    simp only [mul_zero, add_zero]; omega
  have hdeg : ∀ j : Fin 10, z - 2 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ δ ^ 63 * i := by
    intro j hj i hi
    show ((Polynomial.map S2 (base j)).coeff i).totalDegree ≤ _
    rw [Polynomial.coeff_map]
    rcases hcase j hj with h | h | ⟨hjz, a, b⟩
    · rw [h, hb2, hsubstTotalDegree]
      refine (hRW1 i).trans ?_
      calc _ ≤ (δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0))) * i + (2 * μ + 5) * i :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hi) _
        _ = _ := by ring
        _ ≤ δ ^ 63 * i := Nat.mul_le_mul_right _ hAb
    · rw [h, hbw, hsubstTotalDegree]
      refine (hNi i).2.1.trans ?_
      exact (Nat.pow_le_pow_right h1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hi)
    · rw [hbo j a b, Polynomial.coeff_C, if_neg (by omega)]; simp
  have hRn' : ∀ j : Fin 10, z - 2 ≤ j.val →
      ∑ i ∈ (Rel j).support, mvNorm ((Rel j).coeff i) ≤ 2 ^ (δ ^ 1534) := by
    intro j hj
    show pn (Polynomial.map S2 (base j)) ≤ _
    rcases hcase j hj with h | h | ⟨hjz, a, b⟩
    · rw [h, hb2]
      exact (polyNorm_map_shear_le j2 c2 _ hc2 _ (δ ^ 720) (Wd_mono hRW0 hDall le_rfl)).trans
        (tmul h2 hRn (pow_le_two_pow_pow h1 (le_two_pow_pow_of_le_pow h63) le_rfl (show 63 + 720 ≤ 783 by norm_num)) (by norm_num) (by norm_num))
    · rw [h, hbw]
      exact (polyNorm_map_shear_le j2 c2 _ hc2 _ (δ ^ 14) hNW).trans (tmono h1 (tmul (e := 315) h2 hN
        (pow_le_two_pow_pow h1 (le_two_pow_pow_of_le_pow h63) le_rfl (show 63 + 14 ≤ 77 by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
    · rw [hbo j a b, Polynomial.map_C]
      refine (coeffNormSum_C_le _).trans ((hsubstNormLe (m j)).trans (tmono h1 (tmul (e := 65) h2 (hTri j hjz).2.2
        (pow_le_two_pow_pow h1 (le_two_pow_pow_of_le_pow h63) ((hTri j hjz).2.1.trans (pow_one δ).symm.le) (show 63 + 1 ≤ 64 by norm_num))
        (by norm_num) (by norm_num)) (by norm_num)))

  have hρ : ∏ j ∈ upSet (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree ≤ δ ^ 86 := by
    have hup : upSet (n := 10) (z - 2) = insert j2 (insert w (upSet z)) := by
      ext j; simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j2, Fin.ext_iff]
      omega
    have hn1 : j2 ∉ insert w (upSet (n := 10) z) := by
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j2, Fin.ext_iff]; omega
    have hn2 : w ∉ upSet (n := 10) z := by
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hup, Finset.prod_insert hn1, Finset.prod_insert hn2]
    have e1 : ((Rel j2).coeff 0).totalDegree ≤ δ ^ 62 := by
      rw [hR0, totalDegree_C_mul_of_ne_zero _ hnfact, sh_deg j2 c2 _ hc2]; exact hbd
    have e2 : ((Rel w).coeff 0).totalDegree ≤ δ ^ 14 := by
      show ((Polynomial.map S2 (base w)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbw, hsubstTotalDegree]; exact (hNi 0).2.1
    have hcard : (upSet (n := 10) z).card ≤ 8 :=
      (Finset.card_le_card (fun j hj => by
        simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega :
          upSet (n := 10) z ⊆ upSet (n := 10) 2)).trans (by decide)
    have e3 : ∏ j ∈ upSet (n := 10) z, ((Rel j).coeff 0).totalDegree ≤ δ ^ 8 := by
      refine (Finset.prod_le_pow_card _ _ δ fun j hj => ?_).trans (Nat.pow_le_pow_right h1 hcard)
      have hjz : z ≤ j.val := by simpa [upSet] using hj
      have a : j ≠ j2 := fun h => by rw [h] at hjz; simp only [j2] at hjz; omega
      have b : j ≠ w := fun h => by rw [h] at hjz; omega
      show ((Polynomial.map S2 (base j)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero, hsubstTotalDegree]; exact (hTri j hjz).2.1
    calc _ ≤ δ ^ 62 * (δ ^ 14 * δ ^ 8) := Nat.mul_le_mul e1 (Nat.mul_le_mul e2 e3)
      _ = δ ^ 84 := by rw [← pow_add, ← pow_add]
      _ ≤ δ ^ 86 := Nat.pow_le_pow_right h1 (by norm_num)
  have hcount : T' * (∏ j ∈ upSet (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree) *
      (10 * D1 + δ ^ 63 * T' + 1) ^ (z - 2) < Fintype.card (Fin z → Fin D1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact count_ineq δ K z _ hδ hK1 hKδ hz2 hz10 hρ
  obtain ⟨v, hv0, hvb, Aj, -, -, hcong⟩ := elimination_count_integer 10 (z - 2) T' (δ ^ 63) (10 * D1) (δ ^ 1534) Rel
    (Fin z → Fin D1) (fun ι => monomial (exI z D1 ι) (1 : ℤ)) hLead hdeg (fun ι => Psi_deg z D1 ι)
    (fun ι => (Psi_norm _).trans Nat.one_le_two_pow) hRn' hcount

  beta_reduce at hcong
  set Fx' : IntPolynomialTenVariables := ∑ ι, v ι • monomial (exI z D1 ι) (1 : ℤ) with hFx'
  refine ⟨T', 10 * D1, by omega, rfl, hT'le, bind₁ (shearInv j2 c2) Fx', ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨ι0, hι0⟩ := Function.ne_iff.1 hv0
    have e := bind_shear_bind_shearInv j2 c2 _ hc2 Fx'
    rw [h0, map_zero] at e
    have := coeff_sum_smul_monomial_boxExponent z D1 hz10 v ι0
    rw [← hFx', ← e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact hι0 this.symm
  · classical
    refine (vars_bind₁ _ _).trans (Finset.biUnion_subset.2 fun i hi => (vars_shearInv_subset j2 c2 i).trans ?_)
    have hi' := vars_sum_smul_monomial_subset z D1 v hi
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi'
    · simp only [sVars, Finset.mem_filter, Finset.mem_univ, true_and, j2]; omega
  · rw [totalDegree_bind_shearInv j2 c2 _ hc2]; exact totalDegree_sum_smul_monomial_le z D1 v
  · exact cx_bind_shearInv_theta δ z D1 T' hδ hz10 hyp124 (by omega) hT'le j2 w c1 c2 hc1 hc2 v hvb
  · intro p hp hR
    have hpξ : ∀ i, Core.finitePlaceAbs p (ξ i) ≤ 1 := fun i => finitePlaceAbs_le_one_of_val p _ (hp i)
    have hξ2 : ∀ i, Core.finitePlaceAbs p ((fun i => aeval ξ (shearInv j2 c2 i)) i) ≤ 1 :=
      fun i => finitePlaceAbs_aeval_le p ξ hpξ _
    have hxa : ∀ i, Core.finitePlaceAbs p (xOf y q i) ≤ 1 := fun i => by
      rw [← hlamξ i]; exact finitePlaceAbs_aeval_le p ξ hpξ _
    have ht : Core.finitePlaceAbs p (q 0 - y 0) ≤ 1 := by rw [← ev_tPoly y q]; exact finitePlaceAbs_aeval_le p _ hxa _
    rw [aeval_bind₁]
    refine padic_step p _ hξ2 _ ht T' Fx' Rel Aj (upSet (z - 2)) hcong ?_
    have hev : ∀ P : Polynomial IntPolynomialTenVariables, ((P.map S2).map (ev fun i => aeval ξ (shearInv j2 c2 i))).eval
        (q 0 - y 0) = (P.map (ev ξ)).eval (q 0 - y 0) := by
      intro P; rw [Polynomial.map_map, hS2, comp_bind _ ξ (shear j2 c2) (aeval_shearInv_shear j2 c2 _ hc2 ξ)]
    intro j hj
    show Core.finitePlaceAbs p (((Polynomial.map S2 (base j)).map _).eval _) ≤ _
    rw [hev]
    have hpos : 0 ≤ Core.finitePlaceAbs p (q 0 - y 0) ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
    have hj' : z - 2 ≤ j.val := by simpa [upSet] using hj
    rcases hcase j hj' with h | h | ⟨hjz, a, b⟩
    · rw [h, hb2]; exact hR
    · rw [h, hbw, hNξ]; simpa using hpos
    · rw [hbo j a b, Polynomial.map_C, Polynomial.eval_C]
      show Core.finitePlaceAbs p (aeval ξ (m j)) ≤ _
      rw [(hmξ j hjz).1]; simpa using hpos

end
end IsogenyEstimate.X.RelationPolyNorms

namespace IsogenyEstimate.X

theorem auxiliaryPolynomial_construction_holds : IsogenyEstimate.X.X4c := IsogenyEstimate.X.RelationPolyNorms.auxiliaryPolynomial_construction

end IsogenyEstimate.X
