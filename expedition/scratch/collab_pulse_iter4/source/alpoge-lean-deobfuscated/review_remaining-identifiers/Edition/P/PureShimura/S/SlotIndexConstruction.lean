/- Reading edition
Combines good reduction, group, form relation, small-element and Frobenius-lift inputs to
construct slot index data from a bounded diagonalising frame.
-/

import P.PureShimura.W.WeightTriangularityAndFrobeniusCosets
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.S.SmallElementAndPigeonholeSteps
import P.PureShimura.E.ExpansionAndTorusStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
section
variable {n l : ℕ} {H : Transfer4.WeightedLieData n l} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : SquareMatrix n R}
end
section
variable {p : ℕ} {e : Loc p} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l} {b h h' : SquareMatrix e.s.N e.K}
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p}
omit [Fact p.Prime] in
theorem slot_index_of_inputs (good : LocalGaugeReduction) (grp : GroupStructureAndHeckeTori) (red : IsogenyRelationAxioms) (formRelation_main_properties : FormalNeighborRelationAxioms) (galoisConjugation_of_inputs : FrobeniusTransportCompatible) (additional_joint_input_proof : DisplayLiftExists) (weight4 : SmallLieElementReachesForm) (exists_homogeneous_form2 : FrobeniusPowerCongruenceLift) : SlotIndexFromFrameBound :=
    fun D C g hGCond => by
  obtain ⟨cG, hG, good⟩ := good g.toTaggedSlotIndex
  obtain ⟨c1, -, grp⟩ := grp D C g hGCond
  obtain ⟨c2, -, red⟩ := red D C g hGCond
  obtain ⟨finiteness_branch_of_auxiliary_results, -, formRelation_main_properties⟩ := formRelation_main_properties D C g hGCond
  obtain ⟨slotConst, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D C g hGCond
  obtain ⟨widthConst, -, additional_joint_input_proof⟩ := additional_joint_input_proof D C g hGCond
  obtain ⟨powerConst, -, weight4⟩ := weight4 D C g hGCond
  obtain ⟨lowerConst, -, exists_homogeneous_form2⟩ := exists_homogeneous_form2 D C g hGCond
  obtain ⟨totalConst, hTotalConstEq⟩ : ∃ totalConst, totalConst = c1 + c2 + finiteness_branch_of_auxiliary_results + slotConst + widthConst + powerConst + lowerConst + cG + 3 := ⟨_, rfl⟩
  have := PureShimuraBounds2.Y.FieldInequalityAt.logDetDefect hTotalConstEq.le
  have hk : 0 < cG * totalConst := Nat.mul_pos hG (by omega)
  have le : totalConst ≤ cG * (cG * totalConst) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * totalConst), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y hYBox Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, hLeftData, powAct, _⟩ stageCost t1 t2 hB => ?_⟩
  have hScaledBound := coordWeight_mul_dvd (p := p) (c := cG) hk
  generalize cG * (cG * totalConst) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, hReduction⟩ := red p e eg (by omega)
  obtain ⟨n1, hStepSpec⟩ := formRelation_main_properties p e eg (by omega)
  replace galoisConjugation_of_inputs := galoisConjugation_of_inputs p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, hfPos, f1, f2, hfSpec⟩, hGoodSpec, levelProduct⟩ := good p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex eg) (by omega) Λ b ϱ B stageCost t1 t2 hB
  have hb : b ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := stageCost
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (G_mono2 le_rfl le_top a) (FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T _ trivial trivial))) (G_mono2 le_rfl le_top a')
  obtain ⟨Q, y⟩ := hYBox.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨G_mono2 le_top le_rfl a, k, G_mono2 le_top le_rfl c, k', G_mono2 le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero (by omega)) (inv_mem_and_mul_inv σ hW).1 i k))
  obtain ⟨h'', hYMem, s1⟩ := hYBox.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, hkBound, hkSpec⟩ := exists_coset_standard_form (twisted_preserves_condition hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := additional_joint_input_proof p e eg (by omega) Λ Q h'' b h hYMem (s1.symm.trans s2) hΛ ⟨k, hkBound, hkSpec⟩
  obtain ⟨w, hw, levelProduct⟩ := levelProduct (c * (B + 1))
  obtain ⟨z, hzSpec, hzAdmissible, hzPartition⟩ := levelProduct _ hΛ s2 ⟨k, G_mono2 le_top le_rfl hkBound, hkSpec⟩
  have hcGPos : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', hScaleBound, hDomainPair, on, fg⟩ := weight4 p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) hzSpec (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ hcGPos.ne', Real.rpow_neg_one]; exact hzAdmissible i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ hcGPos]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ hcGPos]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have hSigmaT1 := isUnit_of_mem_group σ t1.1
  have hSigmaOn := isUnit_of_mem_group σ on.2.2.2.2.1
  have hSigmaMul := ((isUnit_of_mem_group σ hΛ).map e.K.subtype.mapMatrix).mul (isUnit_exp2 hzSpec)
  have hHeightRel : RightTriangularEquivalent e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((RightTriangularEquivalent.of_dist_le2 (hSigmaT1.mul (isUnit_of_mem_group σ hw.1)) hSigmaMul (by rw [← Matrix.mul_assoc]; exact hzPartition)).trans (RightTriangularEquivalent.of_dist_le2 hSigmaOn hSigmaMul fg).symm).trans
      ⟨hSigmaOn, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have hHeightTransfer : ∀ η ∈ e.hImageMem4, ∀ c x h, FieldInequalityAt (Z.rightMulA η) c x h → RightTriangularEquivalent e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (hReduction _ _ _ _ az).2.2.2.2 η m c x h a
    RightTriangularEquivalent.trans ⟨isUnit_of_mul_isUnit_left (d ▸ hHeightRel.u), k, isUnit_of_mem_group σ a, b, d⟩ hHeightRel.symm
  have hGammaPowMem : ∀ n : ℕ, γ ^ n ∈ e.hImageMem4 ∧ γ ^ n ∈ levelCongruenceSet D p 3 := fun n => by
    have : γ ^ n ∈ levelCongruenceSet D p 3 := Nat.rec (pow_zero γ ▸ K.one_mem_levelSet) (fun n ih => pow_succ γ n ▸ K.levelSet_mul_mem ih hLeftData) n
    exact ⟨mem_good_of_mem_levelSet this, this⟩
  have it : ∀ n : ℕ, ∃ Q', HasBoundedDuplicationModel (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.rightMulA (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := hYMem
      exact ⟨Q, rel_self_of_heightBound a, by rw [pow_zero, mulRight_one]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have hOne := galoisConjugation_of_inputs 1
      rw [pow_one] at hOne
      obtain ⟨Q'', a3⟩ := (hOne Q').1 _ _ _ a2
      refine ⟨Q'', ((galoisConjugation_of_inputs n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← mulRight_mulRight]
      exact hYBox.powAct _ _ _ _ _ _ a' (((hOne P).2 _ powAct).2.1 _ (hGammaPowMem n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨hScaleBound, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, hHeightRel.u, L.harm.mul ((exists_constant_bound σ ℂ).mem_lieAut_of_mem_G on.2.2.2.2.1).2 (hasHomogeneousRepresentation_map4 Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp hEtaSpec => ?_, Nat.mul_pos hfPos hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans hScaledBound, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le hcGPos (Nat.cast_le.2 (by omega)))
  · have h1 := hYBox.uniq _ _ _ _ _ _ _ (hYBox.hk _ _ _ _ η pp.1.1 y) (hYBox.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j hEtaSpec (diag_entry_near_one hSigmaT1 hEtaSpec pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ hDomainPair).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ hDomainPair).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (hReduction _ _ _ _ az).1 η pp.1.1
    have h3 := (blockExpr_normalizer_torus_twist (μ := e.μ) σ hw hEtaSpec.2 (RingHom.id ℂ)).left hSigmaT1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (mul_inv_and_inv_mul hSigmaT1).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((hHeightTransfer η pp.1.1 _ _ _ a').trans h3).trans (hHeightRel.left ((isUnit_of_mem_group σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.survives j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have hfScaled := hfSpec.ultrafilterProd (cG * i)
    have hGoodPow := conj_map_pow_mem_torus hSigmaT1 hGoodSpec (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at hGoodPow
    rw [← mul_assoc] at hfScaled
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := hYBox.uniq _ _ _ _ _ _ _ (hYBox.hk _ _ _ _ _ (hGammaPowMem n).1 y) a' ((n1 _ _ (hStepSpec _ _ _ m0).1).2.2.1 _ (hGammaPowMem n).1) hfScaled
    obtain ⟨Z', hZNextSpec⟩ := (galoisConjugation_of_inputs n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ hDomainPair).2.2.1 _ (hGammaPowMem n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((galoisConjugation_of_inputs n Q).2 _ a).1 _ _ hZNextSpec).2.2 hDomainPair))
    obtain ⟨c', x', h', a1⟩ := (hReduction _ _ _ _ az).1 _ (hGammaPowMem n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, hmMem, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := hZNextSpec
    have h3 := (blockExpr_normalizer_torus_twist (μ := e.μ) σ hw hGoodPow (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left hSigmaT1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (mul_inv_and_inv_mul hSigmaT1).1, Matrix.one_mul] at h3
    have h5 := ((hHeightTransfer 1 gi.1 _ _ _ (by rw [mulRight_one]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((hHeightTransfer _ (hGammaPowMem n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, hFirstProp, hSecondProp, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have hThreeLtP : 3 < p := by omega
    obtain ⟨u'', hu2Spec, hu2Eq⟩ := exists_homogeneous_form2 p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := eq_of_congruent_all_levels hp.out hThreeLtP fun M l => congruentMod_iff_entry_bounds.2 fun q =>
      (congruentMod_iff_entry_bounds.1 (hmMem M l.1 l.2.2) q).symm.trans (congruentMod_iff_entry_bounds.1 (hu2Eq M l.1 l.2.2) q)
    have hActionEq : auxWidth p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [adelic_map_mul, Matrix.mul_assoc, ← show Z'.a = auxWidth p α₂ * (u' * Z.a) from e2, hSecondProp, ← Matrix.mul_assoc, K.padic_inv_mul_of_admissible k₁, Matrix.one_mul]
      rfl
    have hKCombined := K.levelSet_mul_mem hu2Spec hScaleBound
    obtain ⟨γ₀, hGamma0Spec, hGamma0Eq⟩ := K.exists_congruence_of_height (K.isogeny_trans (K.admissible_inv k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.finiteness_branch_of_auxiliary_results hThreeLtP) (by
      rw [← Matrix.mul_one (auxWidth p _), ← K.gen_mul_inv hThreeLtP hKCombined.1, ← Matrix.mul_assoc, hActionEq]
      exact K.levelSet_mul_mem (K.levelSet_mul_mem hScaleBound (hGammaPowMem n).2) (K.levelSet_inv_mem hThreeLtP hKCombined))
    have hZyEq : Z.y = act2 γ₀ y' := by
      rw [← K.mulVec_castInt_eq, ← hGamma0Eq, rational_action_mul, ← show Z'.y = normProduct.translateWitt α₂ y' from e1, hFirstProp, ← rational_action_mul, K.admissible_inv_mul k₁, rational_action_one]
      rfl
    refine ⟨fun N => γ₀.1 * u N, auxWidth p (castMap2 γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, hGamma0Spec, hZyEq, fun _ _ i j => by simp⟩), fun M a a' => congruentMod_iff_entry_bounds.2 fun q => ?_,
      by rw [← hGamma0Eq, Matrix.mul_assoc, hActionEq]⟩
    rw [show normProduct.queryKey (γ₀.1 * u M) = castMap2 γ₀ * normProduct.queryKey (u M) from castIntMatrix_mul _ _, adelic_map_mul]
    exact (entry_bound_sub_self (norm_nonneg _)).computable_nat_mul (congruentMod_iff_entry_bounds.1 (hmMem M a a') q) (norm_nonneg _) (K.entry_bound_one_castInt _) hmMem.int
end PureShimura2.LatticeModel
