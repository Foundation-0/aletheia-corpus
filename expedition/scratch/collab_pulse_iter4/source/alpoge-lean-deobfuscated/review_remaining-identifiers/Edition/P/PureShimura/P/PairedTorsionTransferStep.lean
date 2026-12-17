/- Reading edition
Combines two torsion configurations and their integral approximations to show compatible
inverse transfers through a commuting stabilizer group, assuming the listed auxiliary
statements.
-/

import P.PureShimura.P.PadicProjectionsAndRootFields

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter NumberField
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 mem_tensor_iff2 norm_sub_le_of_le_of_le norm_add_le_of_le4)
open B (mem_fixing_subgroup_iff2 binaryEquiv)
variable {l : ℕ} [Fact l.Prime] {D : Datum2} {𝔱 V : RationalSubspace D.n} {N d : ℕ} {z : Vec2 D.n ℤ} {f : Polynomial ℤ}

theorem inv_mem_diagonalEqualizer {A : centralizerSet D.n ℚ_[l]} {W : SquareMatrix D.n ℚ_[l]} (u : IsUnit W) (h : W ∈ diagonal_equalizer_stable A) : W⁻¹ ∈ diagonal_equalizer_stable A := fun a m => by
  have e : A.map W.mulVecLin = A := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨b, i, rfl⟩; exact h b i)
    (EffectiveLieBound.A.finrank_map_eq_of_injective_on fun b _ => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero)
  obtain ⟨b, i, rfl⟩ := e.ge m
  rwa [mulVecLin_apply, mulVec_mulVec, (mul_inv_and_inv_mul_of_isUnit u).2, one_mulVec]
theorem exists_isTwistedConj_transfer (unipotentCriterion_holds : UnipotentCriterion) (hIgnore : LocalAlignmentMatrices) (hNormSmul : PrimeToPTorsionGeneration) (st : BoundedDiagonalTorsion) (hDiagLaws : rankInvariant) (subspace_conjugation_statement : CentralizerConjugationToTorus) {C : D.ThetaFamilyData} {k K : ComplexSubfield} {y} (R : CompatibleLAdicSystem C k y) {U t B e ω}
    (G : FrameworkConditions D y U t B) (realSquareMatrix : IsConjugateAtLevel D (toFamily2 D U)) (F : IsEquivariantEmbedding D U e) {p p'} {v : RulePiece p} {v' : RulePiece p'} {σ σ' : hgLe2 k} {E E' x x' w w' tPrime δ₀ δ' B₁ B₂ z' f' d'}
    (s : v.σ = σ) (s' : v'.σ = σ') (h : HasPrimeLocalData C y U t v E x w 𝔱 δ₀) (h' : HasPrimeLocalData C y U t v' E' x' w' tPrime δ') (T : SemisimpleElementData D 𝔱 B₁ z f d)
    (T' : SemisimpleElementData D tPrime B₂ z' f' d') (hFrobenius3 : eligible D.L e (intervalProjection2 e 𝔱)) (ca' : eligible D.L e (intervalProjection2 e tPrime)) (hIdem4 : intervalProjection2 e tPrime = intervalProjection2 e (tPrime ⊓ toFamily2 D U)) {modulus4 c₂ : ℕ}
    (down2 : D.PrimePowerOrbitLocalSpec (toFamily2 D U) modulus4) (ne : l ≠ p) (ne' : l ≠ p') (hMapEq43 : ¬ l ∣ modulus4) (nd : ¬ l ∣ d) (coordWeight : l ^ (c₂ + 3) ∣ N) (cn : R.natSmulCancels N σ' σ)
    (relfinrank_bounds_of_orbit_card : ∀ W, HasBoundedProjectiveCoords p w W → UniformPowerComparison c₂ (hsCompat l (toFamily2 D U)) ((hsCompat l 𝔱).map W.mulVecLin) (R.ϱ l σ)) (lv : logT p (3 * N)) (hLift28 : logT p' (3 * N))
    {ν : Place2 l} {τ : IsIntegralAutomorph} (hCompat40 : ν.IsProductDecomp τ) (hChartMem5 : τ ∈ hgLe2 K) (m₀ : isTwistedConj D.L e (intervalProjection2 e 𝔱) (intervalProjection2 e 𝔱) τ ω 1) :
    boundFn D.L e (hMem8 (queryKey (w (3 * N)).1)) ∧ boundFn D.L e (hMem8 (queryKey (w' (3 * N)).1))⁻¹ ∧ ∃ τ ∈ hgLe2 K, ∃ g ∈ neatCompatibleMonoid D.L e,
      isTwistedConj D.L e (intervalProjection2 e 𝔱) (intervalProjection2 e tPrime) τ ω ((hMem8 (queryKey (w' (3 * N)).1))⁻¹ * g * hMem8 (queryKey (w (3 * N)).1)) := by
  obtain ⟨s1, -, hStFun⟩ := st D U y G.map9.1.1
  obtain ⟨-, -, cm, -⟩ := hStFun e F
  have hLSqDvd : l ^ 2 ∣ 3 * N := ((pow_dvd_pow _ (by omega)).trans coordWeight).mul_left _
  obtain ⟨W, hWidthBound, hTwoMulDist, hTernaryWeights, -, hAddBound⟩ := exists_ladic_alignment_matrix hIgnore st hNormSmul R G realSquareMatrix F s h ne ν.κ
  obtain ⟨W', -, v2, v3, hValSpec, hValBound⟩ := exists_ladic_alignment_matrix hIgnore st hNormSmul R G realSquareMatrix F s' h' ne' ν.κ
  obtain ⟨π, hπ⟩ := blockProjectionMatrix s1.1.2.1 down2 hMapEq43
  have hMulInv := mul_inv_and_inv_mul_of_isUnit hTwoMulDist.1.1.1
  have hMulVecInv : ∀ a, W *ᵥ W⁻¹ *ᵥ a = a ∧ W⁻¹ *ᵥ W *ᵥ a = a := fun a => by simp only [mulVec_mulVec, hMulInv, one_mulVec, and_self]
  have hTernaryAux := inv_mem_diagonalEqualizer hTwoMulDist.1.1.1 hTernaryWeights
  have hDistMul := hTwoMulDist.inv2.mul v2
  obtain ⟨g, g1, g2⟩ := subspace_conjugation_statement _ D.L _ ⟨_, D.mem⟩ _ π _ ((hsCompat _ (tPrime ⊓ toFamily2 D U)).map (W⁻¹ * W').mulVecLin) (W⁻¹ * R.ϱ _ σ * W) (W⁻¹ * R.ϱ _ σ' * W)
    c₂ (truncWittVars_of_not_dvd T nd) hπ
    (cast_mem_normalizer_padicSpan ((sup_eq_and_ad_mem st G h).2 _ ((T.ker _).1.2 (ad_mulVec_self _)))) (fun a m => by
      obtain ⟨_, ⟨i, b, j, rfl⟩, q⟩ := relfinrank_bounds_of_orbit_card W hWidthBound _ (hTernaryWeights a m)
      refine ⟨b, ⟨(hMulVecInv b).2 ▸ hTernaryAux _ i, (mulBound T).ge j⟩, ((hMulVecInv (a - b)).2 ▸ norm_mulVec_le_of_norm_le_one (norm_and_inv_le_one hTwoMulDist.1).2 _).trans ?_⟩
      rw [mulVec_sub]
      refine q.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_mulVec_le_of_norm_le_one (norm_and_inv_le_one hTwoMulDist.1).1 _)) (by positivity))
      rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, (hMulVecInv _).1])
    ((hNBoundReal (by positivity)).2 (by
      rw [← sub_mul, ← mul_sub]
      exact (hProd5 (norm_and_inv_le_one hTwoMulDist.1).1 _).trans ((norm_mul_le_of_norm_le_one (norm_and_inv_le_one hTwoMulDist.1).2 _).trans (((hNBoundReal (norm_nonneg _)).1 (EffectiveLieBound.B.congr_symm2 cn _)).trans (norm_le_of_prime_pow_dvd coordWeight)))))
    (Submodule.map_le_iff_le_comap.2 (padicSpan_le fun b m => mul_mem hTernaryAux v3 _ (cast_mem_padicSpan m.2))) (by
      rintro _ ⟨a, m, rfl⟩
      refine ⟨padicSpan_le (S := LinearMap.eqLocus ((W⁻¹ * R.ϱ l σ' * W).mulVecLin ∘ₗ (W⁻¹ * W').mulVecLin) (W⁻¹ * W').mulVecLin) (fun b m => ?_) m, ?_⟩
      · simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, (hMulVecInv _).1, hValSpec b m.1]
      · rintro _ ⟨b, j, rfl⟩
        refine (harm.monoElt hDistMul.1.1.2 a b).symm.trans ((congrArg _ ?_).trans (mulVec_zero _))
        refine padicSpan_le (S := tensor2 D.L a) (fun b j => mem_tensor_iff2.2 ?_) j
        rw [ad_mul_vec_antisymm, mem_tensor_iff2.1 (padicSpan_le (S := tensor2 D.L (indexMap2 b)) (fun a m => mem_tensor_iff2.2 ?_) m), neg_zero]
        obtain ⟨-, _, _, _, _, _, -, i, -⟩ := h'
        rw [ad_ratCast_eq_map, ratMatrix_mulVec_cast2, (i.tor.2.1 a).1 m.1 b j.1]; exact funext fun _ => Rat.cast_zero) (by
      rw [A.finrank_map_eq_of_injective_on fun b _ j => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 hDistMul.1.1.1).ne_zero j, finrank_padicSpan, mulBound T]
      refine (Submodule.finrank_mono (s := hsCompat l (toFamily2 D U) ⊓ hsCompat l 𝔱) (t := hsCompat l (𝔱 ⊓ toFamily2 D U)) fun a m => mem_padicSpan_iff.2 fun φ => ⟨mem_padicSpan_iff.1 m.2 φ, mem_padicSpan_iff.1 m.1 φ⟩).trans ?_
      have i := Submodule.finrank_sup_add_finrank_inf_eq 𝔱 (toFamily2 D U)
      have j := Submodule.finrank_sup_add_finrank_inf_eq tPrime (toFamily2 D U)
      rw [(sup_eq_and_ad_mem st G h).1, hDiagLaws D _ _ _ _ _ _ _ _ _ _ T T'] at i
      rw [(sup_eq_and_ad_mem st G h').1] at j
      rw [finrank_padicSpan]; omega)
  have gg : TaggedIndex D.L ν.κ e g := commuting_of_small g1 (padicSpan_le (S := (commutantSubalgebra ν.κ e).toSubmodule.comap (adLinear D.L _)) fun b m => by
    show Commute (ν.κ.mapMatrix (ad D.L _ (indexMap2 b))) e
    rw [ad_map_ringHom]
    refine cm _ (mem_normalizer_iff4.2 fun _ m' => (Submodule.span_le (p := (degreeBlock (toFamily2 D U)).comap (ad D.L ℂ (ν.κ ∘ indexMap2 b)).mulVecLin)).2 ?_ m')
    rintro _ ⟨a, i, rfl⟩
    show ad D.L ℂ (ν.κ ∘ indexMap2 b) *ᵥ permutationTags (countable_algebraicClosure_rat a) ∈ degreeBlock (toFamily2 D U)
    rw [← comp_ratCast_eq (κ := ν.κ), ← comp_ad_mulVec2]
    exact comp_mem_complexify (hπ.2.2.2.2 _ (cast_mem_padicSpan m) _ (cast_mem_padicSpan i)))
  obtain ⟨x1, hx1Spec⟩ := hAddBound _ lv
  obtain ⟨y1, y2⟩ := hValBound _ hLift28
  rw [← EffectiveLieBound.B.padic_cast_map_eq_complex ν.κ, ← EffectiveLieBound.B.padic_cast_map_eq_complex ν.κ]
  refine ⟨x1.boundedNormalizedHeight, boundFn_inv y1.boundedNormalizedHeight, τ, hChartMem5, _, mul_mem (mul_mem
    (y1.inner_frame_apply_eq_matrix_sum unipotentCriterion_holds v2 (norm_sub_rev W' _ ▸ y2 hLSqDvd)) (hTwoMulDist.inner_frame_apply_eq_matrix_sum unipotentCriterion_holds x1 (hx1Spec hLSqDvd))) ((x1.mul gg).inner_frame_apply_eq_matrix_sum unipotentCriterion_holds x1 (by
      rw [← mul_sub_one]; exact (norm_mul_le_of_norm_le_one (norm_intMatrix_le_one _) _).trans (A.norm_sub_one_le_sq g1))), ?_⟩
  convert transfer_after_mul hCompat40 hFrobenius3 ca' boundFn_one m₀ (hDistMul.inv2.mul gg) (hIdem4 ▸ intervalProjection_le fun b m => ?_) using 1
  · rw [← map_inv_of_isUnit2 y1.1.1.1, mul_one, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hTwoMulDist.1.1.1)]
    simp only [← Matrix.map_mul, mul_assoc, (mul_inv_and_inv_mul_of_isUnit x1.1.1.1).2, mul_one, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 x1.1.1.1),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 y1.1.1.1)]
  · obtain ⟨a, i, j⟩ := g2.ge ⟨_, cast_mem_padicSpan m, rfl⟩
    refine ⟨e *ᵥ (ν.κ ∘ a), ⟨_, comp_mem_complexify ((mulBound T).le i.2), rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, (hDistMul.inv2.mul gg).boundedNormalizedHeight.2.1, ← mulVec_mulVec, ← comp_mulVec, ← mulVec_mulVec, show g *ᵥ a = _ from j,
      mulVecLin_apply, mulVec_mulVec, (mul_inv_and_inv_mul_of_isUnit hDistMul.1.1.1).2, one_mulVec, comp_ratCast_eq]
end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
