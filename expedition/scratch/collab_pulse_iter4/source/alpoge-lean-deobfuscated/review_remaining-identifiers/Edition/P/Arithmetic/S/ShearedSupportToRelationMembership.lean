/- Reading edition
Uses the exponent pattern of a Frobenius monomial and the shear identities to deduce
bounded membership in the energy power and relation submodules.
-/

import P.Arithmetic.F.FactoredQuotientMembershipCriteria

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

namespace ShearedSupportMembership

section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem index_weight_congr_on_support {ω ω' : ι → ℝ} {a : WittMultiIndex dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    indexWeight p ω a = indexWeight p ω' a := by
  simp only [indexWeight, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v hvMem => by rw [h v hvMem]

omit [Fact p.Prime] in
theorem index_weight_zero3 (a : WittMultiIndex dep) : indexWeight p (0 : ι → ℝ) a = 0 := by
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum]

theorem monomial_one_mem_weightAtMost {K : Type} [Field K] (ω : ι → ℝ) (a : WittMultiIndex dep) {γ : ℝ} (h : indexWeight p ω a ≤ γ) :
    (monomial a (1 : K) : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h

theorem mem_weight_at_most_of_le8 {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h
end deg

def embedCurvePolynomial {r m : ℕ} (w : CoordIndex (auxVarDepth r m)) : CoordIndex (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = AuxVar2.base_specialization then 1 else 0, w.1.2), w.2⟩

theorem index_weight_map_relation_coord (p : ℕ) {r m : ℕ} (A : WittMultiIndex (auxVarDepth r m)) :
    indexWeight p (1 : Fin 7 → ℝ) (Finsupp.mapDomain embedCurvePolynomial A) = indexWeight p (1 : AuxVar2 r → ℝ) A := by
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 hMeasureEq2; exact add_smul _ _ _

def hKPow (p r m : ℕ) : WittMultiIndex (auxVarDepth r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (auxZeroCoord (AuxVar2.u v j)) ((ex r j - 1) * p ^ m)

theorem u_zero_coord_eq_iff {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (auxZeroCoord (m := m) (AuxVar2.u v' j') : CoordIndex (auxVarDepth r m)) = auxZeroCoord (AuxVar2.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : CoordIndex (auxVarDepth r m) => w.1.1) h
    simpa [auxZeroCoord] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem tensor_exponents_at_u (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    hKPow p r m (auxZeroCoord (AuxVar2.u v j)) = (ex r j - 1) * p ^ m := by
  simp [hKPow, Finsupp.finsetSum_apply, Finsupp.single_apply, u_zero_coord_eq_iff, ite_and]

theorem tensor_exponents_eq_zero_off_u (p : ℕ) {r m : ℕ} (w : CoordIndex (auxVarDepth r m)) (hw : ∀ v j, auxZeroCoord (AuxVar2.u v j) ≠ w) :
    hKPow p r m w = 0 := by
  simp [hKPow, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

theorem frobenius_lift_eq_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (Int.castRingHom K) (uReducedPowerProduct r)) = monomial (hKPow p r m) 1 := by
  simp only [hKPow, monomial_sum_one, ← X_pow_eq_monomial, uReducedPowerProduct, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [wittFrobeniusSubstitution, aeval_X, wittVariables, WittVector.coeff_mk, auxVarDepth, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl

end ShearedSupportMembership

open ShearedSupportMembership in
theorem membership_of_sheared_support : membershipOfShearedSupport := by
  intro hR hSSpec p _ r s l m k Q hr hl hk hQLower hQSpec hFibreInterp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hSSpec p r m hr
  set D1 : ℝ := ((2 * baseMultiplicity m * (l + s) : ℕ) : ℝ) with hD1
  set paramD : ℕ := baseMultiplicity m * (l - (2 * s + 1)) with hGDef2
  have hTwoLeR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have hOneLeRCube : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have hRPowFour : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have hParamLeD : (paramD : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show paramD ≤ 2 * baseMultiplicity m * (l + s) by
      calc paramD ≤ baseMultiplicity m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * baseMultiplicity m * (l + s) := by ring)
  have hSizeCastEq : ((auxiliaryWeightBound r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [auxiliaryWeightBound]; push_cast; ring
  have hSizeLeK : ((auxiliaryWeightBound r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * baseMultiplicity m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have hOneLeK : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold auxiliaryWeightBound
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold baseMultiplicity; positivity)) (by omega))
  have hMulLe : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have hRD1Nonneg : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have hOneNonneg : ∀ l' : AuxVar2 r, (0 : ℝ) ≤ (1 : AuxVar2 r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : WittMultiIndex (auxVarDepth r m), (∀ w ∈ b.support, w.1.1 ∉ ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r))) →
      productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul,
      one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (AuxVar2.prodA : AuxVar2 r) ≠ AuxVar2.base_specialization := by simp [AuxVar2.prodA, AuxVar2.base_specialization]
  have key : ∀ a ∈ (additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m Q).support,
      productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial a 1) ∈
        (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {frobeniusLiftVar p _ r m AuxVar2.energy ^ paramD} ⊔
          auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k) * weightAtMost p (auxVarDepth r m) _ 1 (auxiliaryWeightBound r s l m) := by
    intro a ha
    obtain ⟨hs1, hMemSpec⟩ := h5 _ _ Q hD0 hQLower hQSpec
    have hWeightMem5 := mem_weightAtMost_iff.1 hs1 a ha
    have hMemA := mem_weightAtMost_iff.1 hMemSpec a ha
    rw [hx] at hWeightMem5
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r))) := ⟨_, rfl⟩
    obtain ⟨R, hRFilter⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r))) := ⟨_, rfl⟩
    have hSplit11 : A + R = a := by rw [hA, hRFilter]; exact Finsupp.filter_pos_add_filter_neg a _
    have hSupportPair : ∀ w ∈ A.support, w.1.1 ∈ ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have hRSupport : ∀ w ∈ R.support, w.1.1 ∉ ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r)) := by
      intro w hw; rw [hRFilter, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have hIndexEq6 : indexWeight p 1 A = indexWeight p (indicatorWeight2 {AuxVar2.prodA, AuxVar2.base_specialization}) a := by
      rw [← hSplit11, multiIndexWeight_add, index_weight_congr_on_support (ω' := 0) (a := R) (fun w hw => by simp [indicatorWeight2, hRSupport w hw]),
        index_weight_zero3, add_zero]
      exact index_weight_congr_on_support fun w hw => by simp [indicatorWeight2, hSupportPair w hw]
    have sigmaTensor : indexWeight p 1 a = indexWeight p 1 A + indexWeight p 1 R := by rw [← hSplit11, multiIndexWeight_add]
    have hWeightANonneg : 0 ≤ indexWeight p 1 A := indexWeight_nonneg hOneNonneg A
    have hIndexNonnegR : 0 ≤ indexWeight p 1 R := indexWeight_nonneg hOneNonneg R
    have hWeightALe : indexWeight p 1 A ≤ D1 := hIndexEq6 ▸ hMemA
    have hsplit : productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial a 1) =
        productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, hSplit11]
      rw [this, map_mul, hfix R hRSupport]
    have hMonomialMem : productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial A 1) ∈
        weightAtMost p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (6 * r ^ 4 * indexWeight p 1 A) :=
      h4 _ _ hWeightANonneg (monomial_one_mem_weightAtMost _ _ le_rfl)
    have hEvalRel : ev (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 7 => m + 1) (wittRelationValues2 p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m)
        (monomial (Finsupp.mapDomain embedCurvePolynomial A) 1) = productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := hSupportPair _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((wittRelationValues2 p _ r m (embedCurvePolynomial w).1.1).coeff w.1.2) ^ A w = productShiftEnd p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have hwEq4 : w = (⟨(AuxVar2.prodA, w.1.2), w.2⟩ : CoordIndex (auxVarDepth r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← hwEq4] at e
          rw [e]
          simp only [embedCurvePolynomial, hy, if_neg hab]
        · have hwEq4 : w = (⟨(AuxVar2.base_specialization, w.1.2), w.2⟩ : CoordIndex (auxVarDepth r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← hwEq4] at e
          rw [e]
          simp only [embedCurvePolynomial, hy, if_true]
      · intro b; simp
      · intro b m1 hMeasureEq2; exact pow_add _ _ _

    rcases hFibreInterp a ha with hz | hz
    ·
      have hmem : productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial A 1) ∈ auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k := by
        rw [← hEvalRel]
        unfold auxRelationSpace relationSpace
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain embedCurvePolynomial A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact mem_weightAtLeast_iff.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), index_weight_map_relation_coord, hIndexEq6]; exact hz
        · refine monomial_one_mem_weightAtMost _ _ ?_
          rw [index_weight_map_relation_coord]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (monomial_one_mem_weightAtMost _ _ ?_)
      linarith
    ·
      obtain ⟨g, hgDef⟩ : ∃ g, g = wittFrobeniusSubstitution p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) (uReducedPowerProduct r)) :=
        ⟨_, rfl⟩
      have hle : paramD • hKPow p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, auxZeroCoord (AuxVar2.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [tensor_exponents_at_u, hRFilter, Finsupp.filter_apply, if_pos (by simp [auxZeroCoord])]
          by_cases he : 2 ≤ ex r j
          · calc paramD * ((ex r j - 1) * p ^ m) = (ex r j - 1) * paramD * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [tensor_exponents_eq_zero_off_u p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - paramD • hKPow p r m := ⟨_, rfl⟩
      have hDecomp16 : paramD • hKPow p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have hMonomialEq : (monomial R (1 : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)) =
          g ^ paramD * monomial R' 1 := by
        rw [hgDef, frobenius_lift_eq_monomial, monomial_pow, one_pow, monomial_mul, one_mul, hDecomp16]
      have hWeightSplit : indexWeight p 1 R = paramD * indexWeight p 1 (hKPow p r m) + indexWeight p 1 R' := by
        rw [← hDecomp16, multiIndexWeight_add]
        simp only [indexWeight, map_nsmul, nsmul_eq_mul]
      have hWeightNonneg : 0 ≤ indexWeight p 1 (hKPow p r m) := indexWeight_nonneg hOneNonneg _
      have hIndexNonnegRest : 0 ≤ indexWeight p 1 R' := indexWeight_nonneg hOneNonneg _
      have hEnergyMem : frobeniusLiftVar p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m AuxVar2.energy ∈ weightAtMost p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 1 := by
        have := homogeneous_lift_exactWeight (p := p) (dep := auxVarDepth r m) (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (AuxVar2.energy : AuxVar2 r))
        exact mem_weightAtMost_iff.2 fun b hb => by rw [mem_exactWeight_iff.1 this b hb]; simp
      have hg : g ∈ weightAtMost p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (indexWeight p 1 (hKPow p r m)) := by
        rw [hgDef, frobenius_lift_eq_monomial]; exact monomial_one_mem_weightAtMost _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range paramD, frobeniusLiftVar p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m AuxVar2.energy ^ i * g ^ (paramD - 1 - i) :=
        ⟨_, rfl⟩
      have hGeomSum : S * (frobeniusLiftVar p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m AuxVar2.energy - g) = frobeniusLiftVar p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m AuxVar2.energy ^ paramD - g ^ paramD := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have hSMem : S ∈ weightAtMost p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (paramD + paramD * indexWeight p 1 (hKPow p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i polynomialCopy => ?_
        have hi' : i < paramD := Finset.mem_range.1 polynomialCopy
        refine mem_weight_at_most_of_le8 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hEnergyMem i) (pow_mem_weight_le hg (paramD - 1 - i)))
        have e1 : (i : ℝ) ≤ paramD := by exact_mod_cast hi'.le
        have e2 : ((paramD - 1 - i : ℕ) : ℝ) ≤ paramD := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have hMulLe2 := mul_le_mul_of_nonneg_right e2 hWeightNonneg
        linarith
      have hrel : frobeniusLiftVar p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m AuxVar2.energy - g ∈ auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k := by
        have := hR p r m k 6 hOneLeK
        have hRelSix : rel r 6 = X AuxVar2.energy - uReducedPowerProduct r := rfl
        rw [hRelSix] at this
        simp only [map_sub, map_X] at this
        rw [hgDef]
        exact this
      have hc : productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1 ∈
          weightAtMost p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (6 * r ^ 4 * indexWeight p 1 A + indexWeight p 1 R') :=
        mul_mem_weightAtMost hMonomialMem (monomial_one_mem_weightAtMost _ _ le_rfl)
      have heq : productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial a 1) =
          frobeniusLiftVar p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m AuxVar2.energy ^ paramD * (productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1) -
          (frobeniusLiftVar p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m AuxVar2.energy - g) *
            (S * (productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, hMonomialEq]
        linear_combination (productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1) * hGeomSum
      have hScaledLe : 6 * (r : ℝ) ^ 4 * indexWeight p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 :=
        mul_le_mul_of_nonneg_left hWeightALe (by positivity)
      have hScaledSubLe : (6 * (r : ℝ) ^ 4 - 1) * indexWeight p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 :=
        mul_le_mul_of_nonneg_left hWeightALe (by linarith)
      have hProdNonneg : 0 ≤ (paramD : ℝ) * indexWeight p 1 (hKPow p r m) := mul_nonneg (Nat.cast_nonneg _) hWeightNonneg
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (mem_weight_at_most_of_le8 ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (mem_weight_at_most_of_le8 ?_ (mul_mem_weightAtMost hSMem hc)))
      · rw [hSizeCastEq]; nlinarith
      · rw [hSizeCastEq]; nlinarith
  rw [← h1 Q, (additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hMonomialCoeff : (monomial a ((additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m Q).coeff a) : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)) =
      (additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hMonomialCoeff, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)

end ArithmeticCore.A
