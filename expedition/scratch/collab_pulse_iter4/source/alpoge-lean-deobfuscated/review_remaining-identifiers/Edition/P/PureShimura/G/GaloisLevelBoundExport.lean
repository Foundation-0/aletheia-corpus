/- Reading edition
Exports the Galois level bound statement by combining matrix arithmetic, height, Lie and
congruence inputs for the given scheme.
-/

import P.SpecialPoints.P.PolynomialExponentAndMatrixEntryBounds
import P.PureShimura.G.GaloisFixingSubgroupsAndLevels

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Module NumberField PureShimura2.L PureShimura2.LinearGroup PureShimura2.E Siegel2.FrobeniusProjectiveFiltration
open Transfer4 (RulePiece logT ForwardStep)
open scoped IntermediateField
theorem _root_.PureShimuraBounds2.EffectiveStabilizerBounds.bound_of_galois_inputs (f1 : ThetaMatrixArithmetic.pairedRowProduct) (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (t1 : StabilizerFixesCentralizerModLevel) (truncWittVars_of_not_dvd : SelfCorrespondencePreservesLeafSpace)
    (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (S : Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.PairedSubspaceWitnessFromTowerBounds S := by
  rintro D U₀ D' shiftedIndex weightedSections n hFlipConjugate cI hModelExists hSchemeBound iso ⟨c, _, core⟩ ⟨cP, _, rank_and_reduction_of_inputs⟩
  haveI : NumberField (⊥ : ComplexSubfield) := ⟨⟩
  have : (NumberField.discr (⊥ : ComplexSubfield)).natAbs ≤ weightedSections := by
    rw [discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℂ), discr_rat]; exact le_trans (by decide) hModelExists
  obtain ⟨c₁, _, hDiscrBound⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun W => (3 * (W + (NumberField.discr (⊥ : ComplexSubfield)).natAbs)) ^ cP) (b := PureShimuraBounds2.A 5 weightedSections)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hModelExists (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hModelExists | apply PureShimuraBounds2.Setup6.segmentProfile hModelExists | apply PureShimuraBounds2.Setup6.scale2 hModelExists | apply PureShimuraBounds2.Setup6.toPoint2 hModelExists)
  obtain ⟨c₂, _, hMixedPowerBound⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ cP) (b := PureShimuraBounds2.A 20 weightedSections)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hModelExists (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hModelExists | apply PureShimuraBounds2.Setup6.segmentProfile hModelExists | apply PureShimuraBounds2.Setup6.scale2 hModelExists | apply PureShimuraBounds2.Setup6.toPoint2 hModelExists)
  obtain ⟨c₃, _, hPairPowerBound⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂) (b := PureShimuraBounds2.A 30 weightedSections)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hModelExists (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hModelExists | apply PureShimuraBounds2.Setup6.segmentProfile hModelExists | apply PureShimuraBounds2.Setup6.scale2 hModelExists | apply PureShimuraBounds2.Setup6.toPoint2 hModelExists)
  obtain ⟨c₄, _, hProductPowerBound⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃) (b := PureShimuraBounds2.A 40 weightedSections)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hModelExists (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hModelExists | apply PureShimuraBounds2.Setup6.segmentProfile hModelExists | apply PureShimuraBounds2.Setup6.scale2 hModelExists | apply PureShimuraBounds2.Setup6.toPoint2 hModelExists)
  refine ⟨2 * c₄, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hModelExists (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hModelExists | apply PureShimuraBounds2.Setup6.segmentProfile hModelExists | apply PureShimuraBounds2.Setup6.scale2 hModelExists | apply PureShimuraBounds2.Setup6.toPoint2 hModelExists, fun y hy y' hy' k η U U' t B β e e' ψ hOneLeIndex h1 hAlphaPowBound h2 gp ex down slotDegree hIgnore => ?_⟩
  specialize rank_and_reduction_of_inputs y hy y' hy' k η U U' t B β e e' ψ hOneLeIndex h1 hAlphaPowBound h2 gp ex down slotDegree hIgnore
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have hTwoLeSum : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at rank_and_reduction_of_inputs ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at rank_and_reduction_of_inputs x0 hTwoLeSum
  have hUniformBound : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ cP → a ≤ (3 * W') ^ cP := fun d r W W' a hWidthBound periodVector3 cube_apply_eq_zero hScaleLe4 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at periodVector3 cube_apply_eq_zero hScaleLe4 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) cP).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : RationalSubspace D.n} {σ u}, (∀ a ∈ V, IsKilledByAd D z a) → (S.C D).GaloisCompatibleData σ z z u → IsTrivialModOnSubspace V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ HasIntegralScaling ψ q N := fun W r hWidthBound periodVector3 hRPos hThreeDvdR => by
    obtain ⟨cube_apply_eq_zero, hScaleLe4, hScaleSpec, hInitialBound⟩ := x0 W hWidthBound
    obtain ⟨p, v, E₁, P, p1, p2, hPointSpec⟩ := rank_and_reduction_of_inputs ⊥ r (by simp) hRPos
    replace p2 := (hUniformBound _ r W _ (p + E₁) hWidthBound le_self_add le_add_self (periodVector3.trans le_self_add) (by exact_mod_cast p2)).trans (hDiscrBound W hScaleSpec)
    obtain ⟨K, _, hDegreeLe, hCoreBound⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.map9.1, gp.map9.2.imp fun _ u => ⟨u.1.trans hScaleLe4, u.2⟩⟩, gp.fix_advice.1,
      fun i => (gp.fix_advice.2.1 i).trans (Int.ofNat_le.2 hScaleLe4), gp.fix_advice.2.2⟩ ex (down.imp fun _ u => ⟨u.1.trans hScaleLe4, u.2⟩) slotDegree
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, cartanForm_map_one, complement_mul_add, theta_structure_properties, -⟩ := hPointSpec 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right hThreeDvdR).symm⟩
    have hCorePowBound := (hCoreBound p E₁ x 𝔱 δ v.hp.1 cartanForm_map_one complement_mul_add theta_structure_properties).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', hPrimeNotDvd, hPrimeBound, hPointLift⟩ := rank_and_reduction_of_inputs K (r * p) (hDegreeLe.trans n.le_succ) (Nat.mul_pos hRPos v.hp.1.pos)
    replace hPrimeBound := (hUniformBound _ _ W _ (p' + E₂) hWidthBound le_add_self (hCorePowBound.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul periodVector3
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast hPrimeBound)).trans (hMixedPowerBound W hScaleSpec)
    have hProductCoprime := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 hPrimeNotDvd).coprime_mul_right_right
    have ne : p ≠ p' := fun e => hPrimeNotDvd (e ▸ dvd_mul_left p r)
    have hInfLeast := isLeast_csInf (s := {N | HasIntegralScaling ψ (p * p') N}) (exists_transfer_level minLie gp.map9.1.1 ex.1 slotDegree _)
    generalize sInf {N | HasIntegralScaling ψ (p * p') N} = N at hInfLeast
    obtain ⟨M₀, m1, hModulusBound, hModulusCoprime, hMul⟩ := nondegeneratePairBound (hProductCoprime.coprime_dvd_right hThreeDvdR) (N ^ c)
    obtain ⟨x, 𝔱, δ, cartanForm_map_one, complement_mul_add, theta_structure_properties, -, hFinalSpec2, -⟩ := hPointSpec M₀ ⟨m1, hModulusBound, hModulusCoprime.coprime_mul_right_right⟩
    obtain ⟨x', liftedIdeal, δ', -, hFirstBound17, hSecondBound17, hMulBound2, -, hTailSpec3⟩ := hPointLift M₀ ⟨m1, hModulusBound, hModulusCoprime.coprime_mul_left_right⟩
    replace complement_mul_add := complement_mul_add.le (E' := E₁ + E₂) le_self_add
    replace hFirstBound17 := hFirstBound17.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, hProductCoprime, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans hPrimeBound))) (hPairPowerBound W hScaleSpec), hInfLeast.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, hComp10, hComp11, hSizeBound9, hGLe4, hDoubleG, hDoubleBound, dyadic_theta_dependence2⟩ := (hCoreBound p _ x 𝔱 δ v.hp.1 cartanForm_map_one complement_mul_add
      (theta_structure_properties.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' liftedIdeal δ' N v'.hp.1 ne (hProductCoprime.coprime_dvd_right hThreeDvdR) hFirstBound17
        (hSecondBound17.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) hMulBound2 hInfLeast
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have hCastPowLe : ∀ a i, a ≤ Y ^ i → i ≤ 2 * cI + 4 → (a : ℝ) ≤ Y ^ (2 * cI + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x tVal δ}, DiagonalTorsion D y U t (E₁ + E₂) x tVal δ → tVal = 𝔱 ∨ tVal = liftedIdeal → ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (cI + 1) ∧ ∀ k'' : ComplexSubfield, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * cI + 4) →
          IsAdmissibleField S M 𝒢 k'' (Y ^ (2 * cI + 4)) x := fun T o => by
      obtain ⟨N', n1, hRegSpec⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 hRegSpec T.tor.1.1 (T.first_joint_of_inputs energyBounds)
      have hMulLeftLe := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) cI
      obtain ⟨k', ack_iterate_bound, hGenSpec8, a7⟩ := exists_field_extension_good S f1 lv c2 m0 zilber_pink_of_orthogonal_to_both eq_zero_of_posDef_conj a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => dyadic_theta_dependence2 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (operatorModel_of_mem_centralizer T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (operatorModel_of_mem_centralizer T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', ack_iterate_bound, hGenSpec8.trans (Nat.mul_le_mul_right Y (a2.trans hMulLeftLe)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast hCastPowLe _ _ hMulLeftLe (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp complement_mul_add (.inl rfl)
    obtain ⟨k₂, _, a3, hMulLeftLe⟩ := sp hFirstBound17 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 zilber_pink_of_orthogonal_to_both eq_zero_of_posDef_conj hAlphaPowBound
    obtain ⟨k₃, _, ack_iterate_bound, hGenSpec8⟩ := exists_field_extension_good S f1 lv c2 m0 zilber_pink_of_orthogonal_to_both eq_zero_of_posDef_conj hOneLeIndex h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => dyadic_theta_dependence2 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨truncWittVars_of_not_dvd D _ _ _ _ U (m g) gp.map9.1.1, fx (fun a u => gp.fix_advice.1.2 a u.1 ((ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 u.2))) (m g),
        hIgnore _ _ _ (mem_fixing_subgroup_iff2.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := hCastPowLe _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (ack_iterate_bound.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have hYLePow := hCastPowLe Y 1 (pow_one Y).ge (by omega)
    have hMulBound := hMul M hComp11 g1.2.2.1.1 hComp10
    obtain ⟨f1, f2, hFactorialBound, hConstraint, hSpec, hWeight, ι, Y', hPowLe, hImageBound, hImageSpec⟩ := g1
    have := hSchemeBound D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, hFactorialBound, hConstraint.trans hYLePow, hSpec.trans hYLePow, hWeight.trans hYLePow, ι, Y', hPowLe,
      hImageBound.trans hYLePow, hImageSpec⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (hGenSpec8 _ _ inferInstance le_sup_right
        (hInitialBound.trans (hCastPowLe W 1 (by rw [pow_one]; omega) (by omega))) a7) (hMulLeftLe _ inferInstance (le_sup_right.trans le_sup_left) a7) ne hComp10
      (by exact_mod_cast hCastPowLe (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (forwardStep_mono hFinalSpec2 le_self_add hMulBound)
      (forwardStep_mono hTailSpec3 le_add_self hMulBound) hDoubleG hDoubleBound
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) hGLe4.not_ge
  obtain ⟨W, hWidthBound, periodVector3, cube_apply_eq_zero⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans hTwoLeSum)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (hTwoLeSum.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, cartanForm_map_one, complement_mul_add, theta_structure_properties, j, hFinalSpec2⟩ := pair W 3 hWidthBound periodVector3 three_pos dvd_rfl
  obtain ⟨q', N', hFirstBound17, hSecondBound17, hMulBound2, j', hTailSpec3⟩ := pair (3 * W ^ c₃ + W) (3 * q) (hWidthBound.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at cartanForm_map_one)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (hFirstBound17.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos theta_structure_properties hMulBound2, 0, fun i l => ?_⟩, ?_⟩
  · convert ((hTailSpec3 i l).smul (a * N)).add ((hFinalSpec2 i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg cube_apply_eq_zero c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans complement_mul_add) (le_self_add.trans hSecondBound17)).trans (hProductPowerBound W (by omega))
end PureShimura2.GeometricPointStabilizers.R
