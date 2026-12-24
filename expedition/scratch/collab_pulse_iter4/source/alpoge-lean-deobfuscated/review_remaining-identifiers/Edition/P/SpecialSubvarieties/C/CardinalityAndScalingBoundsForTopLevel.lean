/- Reading edition
Proves closure of an integrality predicate under integer combinations, equivalence of
vanishing after scaling a rational polynomial, and cardinality estimates feeding a
top-level uniform theorem.
-/

import P.SpecialSubvarieties.D.DerivationDescentStatements
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework
import P.SpecialSubvarieties.T.TowerAndPolynomialGrowthCalculus
import P.SpecialSubvarieties.H.HeightsDegreesAndHomogenization
import P.MixedShimura.D.DerivativeRelationsAndContradiction

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Matrix Complex Siegel2 MixedShimura2 Filter Topology
open MvPolynomial (aeval rename)
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le le_E_succ_of_Le le_E_one_of_Le le_E up E_comp)
open MixedShimura2.Special2 (ComplexSubfield ht logRootDiscriminant2 LaurentPoly weights5 thetaCharAtLevel thetaRatioDirectionalDeriv thetaDirectionalDerivLogDeriv coordinateRatio DiagonalTorsion GlobalSections2)
open MixedShimura2.Special2.ResidueBox
open ZilberPink3.H (BoundedDyadicPoly permutationTags DyadicPolyClosure ThetaNullRelationsExist DerivativeCoefficientExpansion WeightLatticeBasis MonomialInvarianceUnderFlow ThetaNullHeightBound2 InvariantCoordinateProductMemField)
variable {g r M : ℕ}

theorem mem_sub_sum_smul {𝔲 : MixedShimura2.Sub r} {ι : Type} (s : Finset ι) {χ : UpperIndex r → ℤ} {e : ι → UpperIndex r → ℤ} (n : ℤ) (a : ι → ℤ) (h : IsBalancedRelation 𝔲 χ)
    (he : ∀ i, IsBalancedRelation 𝔲 (e i)) : IsBalancedRelation 𝔲 fun o => n * χ o - ∑ i ∈ s, a i * e i o := by
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.1, (he _).1, mul_zero, Finset.sum_const_zero, sub_zero]
  · push_cast
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.2 S hS, (he _).2 S hS, mul_zero, Finset.sum_const_zero, sub_zero]
theorem aeval_eq_zero_iff_of_scaled {σ : Type} {N : ℕ} {f : MvPolynomial σ ℚ} {P : MvPolynomial σ ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f) (z : σ → ℂ) : aeval z P = 0 ↔ aeval z f = 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, h, map_mul, map_pow, map_ofNat]
  exact mul_eq_zero_iff_left (pow_ne_zero _ two_ne_zero)
theorem cardinality_bounds_le_E {R μ n : ℕ} (hSpecial4 : ScaleAtLeast65536 R) (hg : g ≤ R) (hr : r ≤ R) (hM : M ≤ R) (hμ : μ ≤ R) (hn : n ≤ R) (T : CoordinateFamily (g + r)) :
    2 * Fintype.card (NonvanishingCoordinateChoice M T × (PreservesUpper g r M ⊕ weights5 r ⊕ Fin n)) + Fintype.card (Fin μ ⊕ FlowVariable g r M (weights5 r ⊕ Fin n)) ≤ E 11 R ∧
    slotDegree 5 R ≤ E 11 R ∧ 2 * slotDegree 2 R ≤ E 11 R ∧ E 10 R ≤ E 11 R ∧ Fintype.card (PreservesUpper g r M × PreservesUpper g r M) * (4 * (E 3 (E 11 R) *
      (Fintype.card (Option (Fin 4 × LayeredIndex g M)) * E 20 R + 1))) ≤ E 30 R := by
  classical
  have a : Le 5 R (slotDegree 5 R) := fun _ => le_rfl
  have b : Le 2 R (slotDegree 2 R) := fun _ => le_rfl
  have c : E 3 (E 11 R) ≤ E 20 R := by rw [E_comp]; exact up le_rfl
  have d := le_refl (E 20 R)
  generalize E 3 (E 11 R) = x at c
  refine ⟨le_E_succ_of_Le (k := 10) hSpecial4 ?_, up (le_E_one_of_Le hSpecial4 a.mono), up (le_E_one_of_Le hSpecial4 (Le.mul Le.discriminant_estimates_le_bound b).mono), up le_rfl,
    up (le_E_succ_of_Le (k := 20) hSpecial4 ?_)⟩ <;>
  repeat' first | (apply Le.parameterCoord; with_reducible assumption) | (apply Le.pairSub; with_reducible assumption) | (apply Le.of_nat2; decide) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.card_fin2 | apply Le.card_sum2 | apply Le.card_prod2 | apply Le.card_option2 | apply Le.card_subtype2 | apply Le.card_fun3)

attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree in
theorem top (h0 : GlobalSections2) (blockSumEmbedding : isBoundedMeasurable2) (go : growthFunctionExists 7) (dyadicPolyClosure_proof : DyadicPolyClosure) (hCover36 : ThetaNullRelationsExist) (exists_bounded_coefficient_matrix : DerivativeCoefficientExpansion) (ratIndicator : WeightLatticeBasis) (par : MonomialInvarianceUnderFlow) (height_bound_of_global_sections : ThetaNullHeightBound2)
    (inv : InvariantCoordinateProductMemField) (tan : TangentDeformationExists) : uniformFromCore := by
  classical
  rintro core g M lv r 𝔲 D R hRBounds μ hμ 𝒢 pr k k₁ _ _ a T hAdmissiblePair y t hTSpec rk periodPoints ⟨s, c, hScaledNOneLe, hTagCapacity, hFirstIndexCardLe⟩ hAbsSumLe wt
  have hT : T ∈ siegelBlockMatrices g r := periodPoints.1
  have hMLeR : M ≤ R := (le_E 95 M).trans hRBounds.1.1
  have hSpecial4 : ScaleAtLeast65536 R := lv.large_level.mono hMLeR
  have hGLeR : g ≤ R := (Nat.le_add_right g r).trans hRBounds.1.2
  have rR : r ≤ R := (Nat.le_add_left r g).trans hRBounds.1.2
  have h4 : 4 ∣ M := lv.dvd_of_le (by norm_num) (le_trans (by norm_num) ((logT.hundred_le_lam g).E 7))
  obtain ⟨c₀, nm⟩ : ∃ c₀ : NonvanishingCoordinateChoice M T, ∀ m ∈ s, MixedShimura2.co M T (some m, c₀.1 (some m)) = MixedShimura2.co M T (none, c₀.1 none) := by
    obtain ⟨_, 𝒯, hg⟩ := go g M lv
    choose c' hc' using ((blockSumEmbedding g r M _ 𝒯 hg).off T hT).2
    refine ⟨⟨fun o => if MixedShimura2.co M T (o, c o) = 0 then c' o else c o, fun o => ?_⟩, fun m hm => ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg hTagCapacity, if_neg ((hFirstIndexCardLe m hm).trans_ne hTagCapacity), hFirstIndexCardLe m hm]
  obtain ⟨f1, f2, hFirstConstraint, hConstraint, hJointConstraint⟩ := cardinality_bounds_le_E hSpecial4 hGLeR rR hMLeR hμ hRBounds.2.1 T
  obtain ⟨n, e₁, n0, nb, he₁, hExponentSpec⟩ := ratIndicator r R 𝔲 s hSpecial4 rR hRBounds.2.2.2 hScaledNOneLe
  obtain ⟨e₂, he₂, par⟩ := par g r M 𝔲 D R hSpecial4 hRBounds μ 𝒢 c₀.1 pr
  have pp : ∀ χ, IsBalancedRelation 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun m => (he₁ m).1, fun i => (he₂ i).1⟩
  have hInvComp := fun c => chartCoords_mem_of_balanced_products (fun e => inv g M lv r 𝔲 D R hRBounds T hT k e hTSpec rk) c pp
  have cn := co_none_eq_theta_constant2 (M := M) hT.1
  obtain ⟨x, hx⟩ : ∃ x : NonvanishingCoordinateChoice M T × (PreservesUpper g r M ⊕ weights5 r ⊕ Fin D.n) → k, ∀ c j, (x (c, j) : ℂ) = hNormSmul c.1 (Sum.elim e₁ e₂) T j :=
    ⟨fun j => ⟨_, hInvComp j.1.1 j.2⟩, fun _ _ => rfl⟩
  have hXCoordEq : ∀ b, (x (c₀, .inl (none, b)) : ℂ) = valueRatio M (c₀.1 none) (tau2 T) b := fun b => by
    rw [hx, hNormSmul, Sum.elim_inl, cn, cn, valueRatio]
  have gt : ∀ (c : NonvanishingCoordinateChoice M T) o b, (x (c, .inl (o, b)) : ℂ) = thetaCharAtLevel M (tau2 T) b (localLift T o) / thetaCharAtLevel M (tau2 T) (c.1 o) (localLift T o) :=
    fun c o b => (hx c _).trans (show MixedShimura2.co M T (o, b) / MixedShimura2.co M T (o, c.1 o) = _ by
      rw [co_eq_theta_mul_exp hT.1 o b, co_eq_theta_mul_exp hT.1 o (c.1 o), mul_div_mul_right _ _ (GaloisActionOnDomainPoints.ex_ne_zero _)])
  have om : ∀ (v : AbsoluteValue k ℝ) E' (c : NonvanishingCoordinateChoice M T) o, QuasiUltrametricBound v E' → v 2⁻¹ ≤ E' →
      (∀ b, v (x (c₀, .inl (none, b))) ≤ E' ∧ v (x (c₀, .inl (none, b)))⁻¹ ≤ E') → (∀ p, v (x (c, .inl p)) ≤ 1) →
      ∃ A : LayeredIndex g M → LayeredIndex g M → k, (∀ a b, v (A a b) ≤ E' ^ E 11 R) ∧
        ∀ w b, thetaRatioDirectionalDeriv M (tau2 T) (c₀.1 none) 0 w b = ∑ a, A b a * thetaRatioDirectionalDeriv M (tau2 T) (c.1 o) (localLift T o) w a :=
    fun v E' c o a1 a2 a3 hNonzero29 => (exists_bounded_coefficient_matrix g M R h4 lv.1 hSpecial4 hGLeR hMLeR _ hT.2 k (c₀.1 none) (c.1 o) (localLift T o)
      (fun b => x (c₀, .inl (none, b))) (fun b => x (c, .inl (o, b))) v E' hTSpec (cn _ ▸ c₀.2 none)
      (left_ne_zero_of_mul (co_eq_theta_mul_exp (M := M) hT.1 o _ ▸ c.2 o)) a1 a2 fun b => ⟨hXCoordEq b, gt c o b, hNonzero29 _, a3 b⟩).imp
      fun A h => ⟨fun a b => (h.1 a b).trans (pow_le_pow_right₀ a1.1 f2), h.2⟩
  obtain ⟨v, v1, v2⟩ := triv k
  choose A _ hA using fun o => om v 1 c₀ o ⟨le_rfl, Real.exp_zero ▸ v2⟩ (v1 _) (fun _ => ⟨v1 _, v1 _⟩) fun _ => v1 _
  obtain ⟨𝒟, W, sq, hWSpec⟩ := hCover36 g M R h4 lv.1 hSpecial4 hGLeR hMLeR {c | thetaConstantAtLevel M (tau2 T) c = 0} (c₀.1 none)
  have ok : KernelTestBounds.withinBounds ⟨T, c₀, Sum.elim e₁ e₂, 𝒟, W, a, ⟨_, hTSpec⟩, fun b => x (c₀, .inl (none, b)), x, A, DiagonalTorsion M 𝔲 T⟩ (E 11 R) := by
    refine ⟨hSpecial4.E 11, f1, hT, rfl, hXCoordEq, hx, hWSpec _ hT.2 rfl fun h => c₀.2 none ((cn _).trans h),
      fun c => ⟨(dyadicPolyClosure_proof _ _ _ _ 0).1 (sq c).1 f2, fun a b => (dyadicPolyClosure_proof _ _ _ _ 0).1 ((sq c).2 a b) f2⟩,
      fun χ => ⟨(pp χ).1, fun o => ?_⟩, ⟨n, sᶜ, .inl, n0, nb.trans f2, fun χ o => sub_eq_zero.1 (congrFun (hExponentSpec _
        (mem_sub_sum_smul sᶜ n (fun m => Sum.elim e₁ e₂ χ (some m)) (pp χ) fun m => (he₁ m).1) fun m hm => ?_) o)⟩, hA,
      fun w ⟨z, hOneLeZ2, hTopGram, hThreeTermRatio, hForallF⟩ => tan g M lv r R hRBounds.1 T hT c₀.1 c₀.2 w ⟨z, hOneLeZ2, hTopGram, hThreeTermRatio, fun f h => hForallF f (h.mono hConstraint)⟩, om,
      fun v c χ O hb hV h => abs_value_eq_one_of_valuation_eq_one v O hV (by_contra fun hn => h ⟨fun m => Sum.elim e₁ e₂ χ (some m), c.1, fun Z hZ => ?_,
        fun o c' => ?_, ?_⟩), fun Δ S a1 a2 a3 hNonzero29 => par _ T hAdmissiblePair c₀.2 Δ S a1 a2 a3 hAbsSumLe ?_ _ _ pp⟩
    · rcases χ with m | i
      exacts [((he₁ m).2.1 o).trans f2, ((he₂ i).2 o).trans (le_E 11 R)]
    · simp only [(he₁ _).2.2 m hm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_compl, hm, not_false_eq_true, if_true]
      ring
    · have := (pp χ).2 Z hZ
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (O.valuation_le_one_iff _).2 ((hV _).2 (hb (o, c')))
      rwa [hx, hNormSmul, Sum.elim_inl, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (c.2 o)))] at this
    · have e := prod_div_zpow_of_sum_eq_zero (fun o => MixedShimura2.co M T (o, c.1 o)) _ (pp χ).1 (c.2 none)
      rw [Fintype.prod_option, div_self (c.2 none), _root_.one_zpow, one_mul] at e
      rw [e]
      exact fun z => hn ((congrArg _ (hx c (.inr χ))).trans z)
    · rintro f ⟨⟨P, p1, p2⟩, hStep16⟩
      have e : ∀ T' : CoordinateFamily (g + r), aeval (Sum.elim (permutationTags a) (hNormSmul c₀.1 (Sum.elim e₁ e₂) T')) (rename (Sum.map id (Sum.map id .inr)) P) = 0 ↔
          aeval (Sum.elim (fun i => (a i : ℂ)) (hNormSmul c₀.1 e₂ T')) f = 0 := fun T' => by
        rw [MvPolynomial.aeval_rename, ← aeval_eq_zero_iff_of_scaled p1]
        exact iff_of_eq (congrArg (aeval · P = 0) (funext (by rintro (_ | _ | _) <;> rfl)))
      exact (hNonzero29 _ ((rename6 p2 _).mono (by omega) (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ one_le_two hFirstConstraint)) ((e T).2 hStep16)).mono
        fun s h => (e _).1 h
  have e1 : ht x ≤ _ := core g r M k _ _ _ _ _ _ ok subset_rfl t wt
  obtain ⟨p1, p2, hStep16⟩ := valuation_bound_nonneg_and_finrank_pos k wt
  have e2 := (chartCoords_height_comparison (c₀ := c₀.1) h0 periodPoints.2.2 c₀.2 (fun χ => (pp χ).1) (fun j => x (c₀, j)) (hx c₀)).2 (by
    rintro (_ | m)
    · exact .inl rfl
    by_cases hm : m ∈ s
    · exact .inl (nm m hm)
    refine .inr ⟨.inl m, (((he₁ m).2.2 m hm).trans (if_pos rfl)).trans_ne n0, ?_⟩
    rintro (_ | m') h
    · exact .inr rfl
    by_cases hm' : m' ∈ s
    · exact .inr (nm m' hm')
    · exact .inl (((he₁ m).2.2 m' hm').trans (if_neg fun e => h (congrArg some e))))
  have hSliceHeightLe : ht (fun j => x (c₀, j)) ≤ ht x := by
    rw [ht_eq x, Fintype.sum_prod_type, ht_eq]
    exact Finset.single_le_sum (f := fun c => ∑ j, boundedNormalizedHeight (x (c, j))) (fun _ _ => Finset.sum_nonneg fun _ _ => normHeight_nonneg _)
      (Finset.mem_univ c₀)
  have hCoordBound : ∀ b, boundedNormalizedHeight (x (c₀, .inl (none, b))) ≤ E 20 R * (logRootDiscriminant2 k + Module.finrank ℚ k) := fun b => by
    obtain ⟨u, hu⟩ : ∃ u : LayeredIndex g M × LayeredIndex g M → k, ∀ c, (u c : ℂ) = coordinateRatio (thetaConstantAtLevel M (tau2 T)) c :=
      ⟨fun c => ⟨_, by
        have := hInvComp (fun _ => c.2) (.inl (none, c.1))
        rwa [hNormSmul, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show x (c₀, .inl (none, b)) = u (b, c₀.1 none) from Subtype.ext ((hXCoordEq b).trans (hu (b, c₀.1 none)).symm)]
    exact (normHeight_le_tupleHeight u _).trans (height_bound_of_global_sections g M lv R ⟨hRBounds.1.1, hGLeR⟩ _ hT.2 k u hTSpec hu)
  have s0 := (normHeight_nonneg _).trans (hCoordBound (c₀.1 none))
  have z0 : boundedNormalizedHeight (0 : k) = 0 := by rw [boundedNormalizedHeight, Height.logHeight₁_zero, zero_div]
  have hOneLeZ2 : boundedNormalizedHeight (⟨_, hTSpec⟩ : k) = 0 := by
    have := (ZilberPink3.P.exists_root_of_pow_eq h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)).2
    push_cast at this
    exact (ZilberPink3.P.logHeight_eq_number_field h0 k ⟨_, hTSpec⟩).symm.trans this
  have hSumLeCard := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => embedding_forall_of_components (ζ := (⟨_, hTSpec⟩ : k)) (p := 0) (q := 0)
    (fun w => boundedNormalizedHeight w ≤ E 20 R * (logRootDiscriminant2 k + Module.finrank ℚ k)) (hOneLeZ2.trans_le s0)
    (fun b => ⟨hCoordBound b, by rw [boundedNormalizedHeight, Height.logHeight₁_inv]; exact hCoordBound b⟩) (fun _ => z0.trans_le s0) (fun _ => z0.trans_le s0) i
  rw [ht_eq (KernelTestBounds.extendedParameters2 _), Fintype.sum_sum_type] at e1
  replace e1 := e1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (ht_eq a).ge hSumLeCard) le_rfl) (Nat.cast_nonneg _))
  have a0 : 0 ≤ ht a := (Finset.sum_nonneg fun i _ => normHeight_nonneg (a i)).trans (ht_eq a).ge
  refine e2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hJointConstraint) (by positivity)))
  rw [nsmul_eq_mul, Finset.card_univ] at e1
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSliceHeightLe.trans (e1.trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))) (by norm_num)) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Option (Fin 4 × LayeredIndex g M))))
    (Nat.cast_nonneg (E 20 R))) (add_nonneg p2 a0)]
end ZilberPink3.matrixTracedHeight
