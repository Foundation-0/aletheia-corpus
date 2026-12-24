/- Reading edition
Assembles torus, contraction and diagonalization inputs to find a prime ℓ and a
finite-index level where ℓ-adic Frobenius images conjugate into a common integral lattice,
then deduces the main scheme statement.
-/

import P.PureShimura.P.PrimeReductionStatementsAndAssembly
import P.PureShimura.T.TopLevelAssemblyOfInputs
import P.PureShimura.P.PrimePowerTransferOfGaloisElements

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.N
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 norm_sub_le_of_le_of_le norm_add_le_of_le4)
variable {n l p : ℕ} [Fact l.Prime] {L : LieLattice2 n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : SquareMatrix n ℂ} {g g' W : SquareMatrix n ℚ_[l]} {U : RationalSubspace n}
  {a b : Vec2 n ℚ_[l]} {𝔰 admissibleSet eligibleB : centralizerSet n ℂ}
variable {D : Datum2} {𝔱 V : RationalSubspace D.n} {N d E : ℕ} {z t : Vec2 D.n ℤ} {f : Polynomial ℤ} {C : D.ThetaFamilyData} {k : ComplexSubfield} {y x : Vec2 D.n ℝ}
variable {v : RulePiece p} {w : ℕ → IntGL D.n} {δ₀ : SquareMatrix D.n ℚ} {e : SquareMatrix D.n ℂ}
theorem tor (ta : FixesCombinedOffsets) (D : Datum2) : ∃ c, ∀ {C : D.ThetaFamilyData} {y V t p} {v : RulePiece p} {E x w 𝔱 δ₀}, HasPrimeLocalData C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ toFamily2 D V ⊔ D.lieCenter V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ SemisimpleElementData D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => mem_centralizer_iff2.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem exists_ladic_alignment_matrix (hIgnore : LocalAlignmentMatrices) (st : BoundedDiagonalTorsion) (hNormSmul : PrimeToPTorsionGeneration) (R : CompatibleLAdicSystem C k y) {σ : hgLe2 k} (G : FrameworkConditions D y V t N) (realSquareMatrix : IsConjugateAtLevel D (toFamily2 D V)) (F : IsEquivariantEmbedding D V e)
    (s : v.σ = σ) (h : HasPrimeLocalData C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, HasBoundedProjectiveCoords p w W ∧ TaggedIndex D.L κ e W ∧
      W ∈ diagonal_equalizer_stable (hsCompat l (toFamily2 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ indexMap2 a = W *ᵥ indexMap2 a) ∧ ∀ M, logT p M → TaggedIndex D.L κ e (toPadicSquareMatrix (queryKey (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - toPadicSquareMatrix (queryKey (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨hStep16, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, hWidthBound, periodVector3, -, -, cube_apply_eq_zero⟩ := hIgnore D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ hStep16 (s ▸ m) k l ne
  have hm := fun M q => ((canonical_heights_holds3 D 3).2 _ (((canonical_heights_holds3 D 3).1 _).1 (k.action_entry_compatible M q).1).1).2.2.1
  have h1 : ∀ M, logT p M → ∀ a ∈ toFamily2 D V, queryKey (w M).1 *ᵥ a ∈ toFamily2 D V := fun M q => by
    rw [← ((hNormSmul D).choose_spec y V t N G realSquareMatrix).2.2.1]
    refine (Submodule.span_le (p := (D.shiftDerivation _).comap (queryKey (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, harm.monoElt (hm M q) a b⟩
  have h2 : ∀ M, logT p M → TaggedIndex D.L κ e (toPadicSquareMatrix (queryKey (w M).1)) := fun M q => ⟨integralAuto_iff.2 ⟨isAut_map_ringHom (Rat.castHom ℚ_[l]) (hm M q), norm_intMatrix_le_one _, _,
    (map_mul (ratMatrixCastHom ℚ_[l]) _ _).symm.trans ((congrArg _ (cast_integral_matrix_inv_products (w M)).1).trans (map_one _)), norm_intMatrix_le_one _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.padic_cast_map_eq_complex]; exact ((st D V y G.map9.1.1).2.2 e F).2.2.2.2.2 _ (k.action_entry_compatible M q).1 (h1 M q)⟩
  exact ⟨W, hWidthBound, ⟨periodVector3, mem_of_projective_coords hWidthBound v.hp.1 hStep16 ne _ fun M q => (h2 M q).2⟩, mem_of_projective_coords hWidthBound v.hp.1 hStep16 ne _ fun M q => cast_mem_stabilizer (h1 M q), cube_apply_eq_zero,
    fun M q => ⟨h2 M q, fun d => ((hNBoundReal (norm_nonneg _)).1 (hWidthBound M q)).trans (norm_le_of_prime_pow_dvd d)⟩⟩
end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.N
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.N
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter NumberField
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 mem_tensor_iff2 norm_sub_le_of_le_of_le norm_add_le_of_le4)
open B (mem_fixing_subgroup_iff2 binaryEquiv)
variable {l : ℕ} [Fact l.Prime] {D : Datum2} {𝔱 V : RationalSubspace D.n} {N d : ℕ} {z : Vec2 D.n ℤ} {f : Polynomial ℤ}
theorem sup_eq_and_ad_mem {C : D.ThetaFamilyData} {y t p} {v : RulePiece p} {E x w δ₀} (st : BoundedDiagonalTorsion) (G : FrameworkConditions D y V t N) (h : HasPrimeLocalData C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ toFamily2 D V = toFamily2 D V ⊔ hScaledBound D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ toFamily2 D V, ad D.L ℚ a *ᵥ b ∈ toFamily2 D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.map9.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [ad_add, add_mulVec]
  · rw [mem_centralizer_iff2.1 (s2.ge m.1) s p, G.fix_advice.2.2 c' q c m.2, add_zero]
  · rw [ad_mul_vec_antisymm c', mem_centralizer_iff2.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.N
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.N
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter NumberField
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 mem_tensor_iff2 norm_sub_le_of_le_of_le norm_add_le_of_le4)
open B (mem_fixing_subgroup_iff2 binaryEquiv)
variable {l : ℕ} [Fact l.Prime] {D : Datum2} {𝔱 V : RationalSubspace D.n} {N d : ℕ} {z : Vec2 D.n ℤ} {f : Polynomial ℤ}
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
  obtain ⟨W, hWidthBound, periodVector3, cube_apply_eq_zero, -, hCompare12⟩ := exists_ladic_alignment_matrix hIgnore st hNormSmul R G realSquareMatrix F s h ne ν.κ
  obtain ⟨W', -, v2, v3, hValSpec, hValBound⟩ := exists_ladic_alignment_matrix hIgnore st hNormSmul R G realSquareMatrix F s' h' ne' ν.κ
  obtain ⟨π, hπ⟩ := blockProjectionMatrix s1.1.2.1 down2 hMapEq43
  have hApprox50 := mul_inv_and_inv_mul_of_isUnit periodVector3.1.1.1
  have hMulVecInv : ∀ a, W *ᵥ W⁻¹ *ᵥ a = a ∧ W⁻¹ *ᵥ W *ᵥ a = a := fun a => by simp only [mulVec_mulVec, hApprox50, one_mulVec, and_self]
  have hTernaryAux := inv_mem_diagonalEqualizer periodVector3.1.1.1 cube_apply_eq_zero
  have hDistMul := periodVector3.inv2.mul v2
  obtain ⟨g, g1, g2⟩ := subspace_conjugation_statement _ D.L _ ⟨_, D.mem⟩ _ π _ ((hsCompat _ (tPrime ⊓ toFamily2 D U)).map (W⁻¹ * W').mulVecLin) (W⁻¹ * R.ϱ _ σ * W) (W⁻¹ * R.ϱ _ σ' * W)
    c₂ (truncWittVars_of_not_dvd T nd) hπ
    (cast_mem_normalizer_padicSpan ((sup_eq_and_ad_mem st G h).2 _ ((T.ker _).1.2 (ad_mulVec_self _)))) (fun a m => by
      obtain ⟨_, ⟨i, b, j, rfl⟩, q⟩ := relfinrank_bounds_of_orbit_card W hWidthBound _ (cube_apply_eq_zero a m)
      refine ⟨b, ⟨(hMulVecInv b).2 ▸ hTernaryAux _ i, (mulBound T).ge j⟩, ((hMulVecInv (a - b)).2 ▸ norm_mulVec_le_of_norm_le_one (norm_and_inv_le_one periodVector3.1).2 _).trans ?_⟩
      rw [mulVec_sub]
      refine q.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_mulVec_le_of_norm_le_one (norm_and_inv_le_one periodVector3.1).1 _)) (by positivity))
      rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, (hMulVecInv _).1])
    ((hNBoundReal (by positivity)).2 (by
      rw [← sub_mul, ← mul_sub]
      exact (hProd5 (norm_and_inv_le_one periodVector3.1).1 _).trans ((norm_mul_le_of_norm_le_one (norm_and_inv_le_one periodVector3.1).2 _).trans (((hNBoundReal (norm_nonneg _)).1 (EffectiveLieBound.B.congr_symm2 cn _)).trans (norm_le_of_prime_pow_dvd coordWeight)))))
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
  obtain ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := hCompare12 _ lv
  obtain ⟨y1, y2⟩ := hValBound _ hLift28
  rw [← EffectiveLieBound.B.padic_cast_map_eq_complex ν.κ, ← EffectiveLieBound.B.padic_cast_map_eq_complex ν.κ]
  refine ⟨x1.boundedNormalizedHeight, boundFn_inv y1.boundedNormalizedHeight, τ, hChartMem5, _, mul_mem (mul_mem
    (y1.inner_frame_apply_eq_matrix_sum unipotentCriterion_holds v2 (norm_sub_rev W' _ ▸ y2 hLSqDvd)) (periodVector3.inner_frame_apply_eq_matrix_sum unipotentCriterion_holds x1 (scaled_C_zero_add_beta_le_C_zero_aux hLSqDvd))) ((x1.mul gg).inner_frame_apply_eq_matrix_sum unipotentCriterion_holds x1 (by
      rw [← mul_sub_one]; exact (norm_mul_le_of_norm_le_one (norm_intMatrix_le_one _) _).trans (A.norm_sub_one_le_sq g1))), ?_⟩
  convert transfer_after_mul hCompat40 hFrobenius3 ca' boundFn_one m₀ (hDistMul.inv2.mul gg) (hIdem4 ▸ intervalProjection_le fun b m => ?_) using 1
  · rw [← map_inv_of_isUnit2 y1.1.1.1, mul_one, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 periodVector3.1.1.1)]
    simp only [← Matrix.map_mul, mul_assoc, (mul_inv_and_inv_mul_of_isUnit x1.1.1.1).2, mul_one, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 x1.1.1.1),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 y1.1.1.1)]
  · obtain ⟨a, i, j⟩ := g2.ge ⟨_, cast_mem_padicSpan m, rfl⟩
    refine ⟨e *ᵥ (ν.κ ∘ a), ⟨_, comp_mem_complexify ((mulBound T).le i.2), rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, (hDistMul.inv2.mul gg).boundedNormalizedHeight.2.1, ← mulVec_mulVec, ← comp_mulVec, ← mulVec_mulVec, show g *ᵥ a = _ from j,
      mulVecLin_apply, mulVec_mulVec, (mul_inv_and_inv_mul_of_isUnit hDistMul.1.1.1).2, one_mulVec, comp_ratCast_eq]
end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.N
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.N
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter NumberField
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 mem_tensor_iff2 norm_sub_le_of_le_of_le norm_add_le_of_le4)
open B (mem_fixing_subgroup_iff2 binaryEquiv)
variable {n l : ℕ} [Fact l.Prime] {D : Datum2} {C : D.ThetaFamilyData} {k : ComplexSubfield} {y : Vec2 D.n ℝ} {R : CompatibleLAdicSystem C k y} {σ : hgLe2 k}
variable (R) in
def GaloisRealizationCondition (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (e : SquareMatrix D.n ℂ) (K : ComplexSubfield) (𝔰 : centralizerSet D.n ℂ) (N : ℕ) (s : hgLe2 k) (ω : SquareMatrix D.n ℂ) : Prop :=
  ∀ p (v : RulePiece p) (σ : hgLe2 k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → HasPrimeLocalData C y U t v E x w 𝔱 δ₀ → logT p M → N ∣ M →
    boundFn D.L e (hMem8 (queryKey (w M).1))⁻¹ ∧ ∃ τ ∈ hgLe2 K, ∃ g ∈ neatCompatibleMonoid D.L e, isTwistedConj D.L e 𝔰 (intervalProjection2 e 𝔱) τ ω ((hMem8 (queryKey (w M).1))⁻¹ * g * 1)
theorem one2 (slotDegree : LocalGaloisTwistExistence) (ap : LocalIntegrality2) (hDiagInput : CentralizerConjugacyUnderPerturbation) (unipotentCriterion_holds : UnipotentCriterion) (hIgnore : LocalAlignmentMatrices) (hNormSmul : PrimeToPTorsionGeneration) (st : BoundedDiagonalTorsion) (ta : FixesCombinedOffsets) (sl : BoundedSymplecticDiagonalization) {U t B₀ e 𝔰 ω} {K K' : ComplexSubfield}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, indexMap2 x ∈ lAdicLieSpan l C k y) (G : FrameworkConditions D y U t B₀) (realSquareMatrix : IsConjugateAtLevel D (toFamily2 D U)) (F : IsEquivariantEmbedding D U e) (hFrobenius3 : eligible D.L e 𝔰)
    (m : ω ∈ goodSet4 D.L e 𝔰) (fd : FiniteDimensional ℚ K') (levelStepCount : K ≤ K') (eK : ∀ i j, e i j ∈ K') (baseChangeSubmodule : ∀ ν ∈ exists_lattice_matrix_factorization D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (hRPos17 : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (hgLe2 k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, GaloisRealizationCondition R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨scaleChain, -, -, sc, hSc, -⟩ := (st D U y G.map9.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, admissibleSet, hModLoc, hTau, hCompat40, m₀, z₀, g₀, i₀, t₀⟩ := (slotDegree D.n).choose_spec D.L e 𝔰 (killing_det_ne_zero D.mem) scaleChain hFrobenius3 ω m K' r fd hRPos17 eK baseChangeSubmodule
  obtain ⟨a, hNormLe, m₁, z₁⟩ : ∃ a : Vec2 D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ admissibleSet ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ admissibleSet := by
    obtain ⟨j, hj⟩ := (eventually_norm_pow_mul_lt (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, comp_smul5 (κ := ν.κ) _ a₀ ▸ admissibleSet.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [comp_smul5, ad_smul, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ relativeMass))
  choose e' he using fun i j => hTau _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, hVMem⟩ : ∃ V : centralizerSet D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← comp_mulVec]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have hPiMem : ∀ b, π *ᵥ b ∈ V := fun b => by rw [hVMem, comp_mulVec, mulVec_mulVec, scaleChain.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [hVMem, Lie.monoElt, comp_ad_mulVec2, mulVec_mulVec, ← scaleChain.2.2.1 _ ((hVMem a).1 p), ← mulVec_mulVec, (hVMem b).1 q]
  have A₀ := boundFn_of_mem_closure i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have hAMem : a ∈ V := by rw [hVMem, ← e₀]; exact idempotent_fixes_image A₀ ((hFrobenius3.1 _).1 p₀).1
  have hInf : ∀ b ∈ V ⊓ tensor2 D.L a, ν.κ ∘ b ∈ admissibleSet := fun b q => z₁ _ ((hVMem b).1 q.1) ((comp_ad_mulVec2 _ _).symm.trans (hK6.2 q.2))
  obtain ⟨β, hBeta, hβ⟩ := exists_scaled_trace_projection (sV a hAMem) fun x p q => by
    have i := boundFn_inv A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (mul_inv_and_inv_mul_of_isUnit A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, idempotent_fixes_image i ((hVMem x).1 p), comp_ad_mulVec2, ad_equivariant i ((hVMem a).1 hAMem) ((hVMem x).1 p), j]
    have := mulVec_eq_zero_of_sq_separable (hFrobenius3.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a hAMem x p), hK6.2 q, mulVec_zero])
    exact hK6.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, hXZero, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, BoxInputIndex D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.mem_of_algebraMap_mem_span (B := ℂ) (intervalProjection_le (U := U) (fun b q => ?_) (hSc.ge ⟨_, (hVMem a).1 hAMem⟩))
    rw [← comp_ratCast_eq (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (comp_mem_of_span _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, hAlg13, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, comp_mulVec, B.padic_cast_map_eq_complex, mulVec_mulVec, hz, smul_mulVec, ← comp_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, mem_fixing_subgroup_iff2.2 f⟩,
      eq_of_taggedMatrixLimit (R := R) (σ := ⟨ρ, mem_fixing_subgroup_iff2.2 f⟩) mk lm ▸ hAlg13⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, hModLoc, fun G₀ finiteIndex => ?_⟩
  have := hrZeroCond (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.haAux7 R l) finiteIndex x₀ hXZero (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, hFirst, hTwoLe⟩ := ((eventually_norm_pow_mul_lt (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M hM cn h lv hNoPrimeFactor => ?_⟩
  obtain ⟨W, -, periodVector3, -, hW, hCompare12⟩ := exists_ladic_alignment_matrix hIgnore st hNormSmul R G realSquareMatrix F hM h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans hNoPrimeFactor) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.map9.1.1 F T le
  obtain ⟨a', c, hAlg13, c0, hC⟩ := hs _ (B.haAux7 R l σ) fun i i' => ((B.congr_iff_mem_kernel.2 cn l i i').trans (norm_le_of_prime_pow_dvd dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := hDiagInput _ D.L l ⟨_, D.mem⟩ V β a hAMem _ (hPiMem a') sV hBeta hNormLe (fun b q b' q' => hK6.1 (by
    obtain ⟨u, u1, hLeMul3⟩ := t₀.1.ge (hInf b q)
    obtain ⟨u', hMemCover2, u4⟩ := t₀.1.ge (hInf b' q')
    refine (comp_ad_mulVec2 (κ := ν.κ) _ _).trans ?_
    rw [← hLeMul3, ← u4]
    exact (ad_equivariant A₀ ((hFrobenius3.1 _).1 u1).1 ((hFrobenius3.1 _).1 hMemCover2).1).symm.trans (by rw [((hFrobenius3.1 _).1 hMemCover2).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at hC
    nlinarith [mul_le_mul_of_nonneg_left (A.norm_mulVec_le2 π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have hCommute := fun g (g1 : IsCongruenceAdjointElement D.L V g) => commuting_of_small (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    ad_map_ringHom ν.κ b ▸ scaleChain.2.2.1 _ ((hVMem b).1 q)
  obtain ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := hCompare12 M lv
  have hApprox50 := mul_inv_and_inv_mul_of_isUnit periodVector3.1.1.1
  rw [← B.padic_cast_map_eq_complex ν.κ]
  refine ⟨boundFn_inv x1.boundedNormalizedHeight, τ, mem_fixing_subgroup_iff2.2 fun b q => let ⟨c, u⟩ := hTau b (levelStepCount q); u ▸ hCompat40 c, _, mul_mem (mul_mem (x1.inner_frame_apply_eq_matrix_sum unipotentCriterion_holds periodVector3 (norm_sub_rev W _ ▸
    scaled_C_zero_add_beta_le_C_zero_aux ((pow_dvd_pow _ hTwoLe).trans hNoPrimeFactor))) ((hCommute g g1).inner_frame_apply_eq_matrix_sum unipotentCriterion_holds (hCommute 1 A.one_mem7) (A.norm_sub_one_le_sq g1))) i₀, ?_⟩
  convert transfer_after_mul hCompat40 hFrobenius3 ca' A₀ t₀ (periodVector3.inv2.mul (hCommute g g1)) (intervalProjection_le fun b q => ?_) using 1
  · rw [← map_inv_of_isUnit2 x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (mul_inv_and_inv_mul_of_isUnit x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, hApprox50.1, one_mulVec]⟩
  have u1 : a'' ∈ hsCompat l 𝔱 := (mulBound T).le (mem_tensor_iff2.2 (by
    have := ad_mulVec_eq_zero_of_fixed3 hAlg13 (hW _ ((T.ker _).1.2 (ad_mulVec_self _)))
    rw [ad_smul, smul_mulVec, smul_eq_zero_iff_right c0, ← harm.monoElt periodVector3.1.1.2] at this
    rw [ad_mul_vec_antisymm, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 periodVector3.1.1.1).ne_zero this, neg_zero]))
  have hLeMul3 : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [comp_mulVec, comp_mulVec, mulVec_mulVec, mulVec_mulVec, periodVector3.boundedNormalizedHeight.2.1]
  have hMemCover2 := fun b (q : b ∈ hsCompat l 𝔱) => (ca'.1 _).1 ⟨_, comp_mem_complexify (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨hPiMem (W *ᵥ indexMap2 b), hK6.1 ((comp_ad_mulVec2 (κ := ν.κ) _ _).trans (by
    rw [hLeMul3, hLeMul3]
    exact (ad_equivariant periodVector3.boundedNormalizedHeight (hMemCover2 _ u1).1 (hMemCover2 _ (cast_mem_padicSpan q)).1).symm.trans ((congrArg _ ((hMemCover2 _ (cast_mem_padicSpan q)).2 _ ⟨_, comp_mem_complexify u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, hInf c' i, ?_⟩
  rw [mulVecLin_apply, ← comp_mulVec, ← mulVec_mulVec, show g *ᵥ c' = _ from j', comp_mulVec, hLeMul3, mulVec_mulVec, map_inv_of_isUnit2 periodVector3.1.1.1, (mul_inv_and_inv_mul_of_isUnit periodVector3.boundedNormalizedHeight.1).2,
    one_mulVec, comp_ratCast_eq]

theorem main_of_inputs5 (slotDegree : BoundedFrobeniusPrime → LocalGaloisTwistExistence) (ap : LocalIntegrality2) (hDiagInput : CentralizerConjugacyUnderPerturbation) (unipotentCriterion_holds : UnipotentCriterion) (hPrimeBound11 : GaloisTwistNormalization) (wf : WellFormed) (hIgnore : LocalAlignmentMatrices) (hNormSmul : PrimeToPTorsionGeneration) (st : BoundedDiagonalTorsion) (ta : FixesCombinedOffsets) (sl : BoundedSymplecticDiagonalization)
    (S : Scheme2) : ZetaZerosReduction S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ hBZero G e K G₀ F fd finiteIndex => ?_⟩
  by_cases h : ∃ p, ∃ v : RulePiece p, ∃ E x w 𝔱 δ₀, HasPrimeLocalData (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, hFrobenius3, -, -, hSl, sF⟩ := sl D U y e 𝔱 _ z f d G.map9.1.1 F T le
  have scaleChain := ((st D U y G.map9.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, hOmega, hOmegaAux⟩, -⟩ := (wf D.n).choose_spec D.L e _ (killing_det_ne_zero D.mem) scaleChain hFrobenius3
  haveI := (kerFixedField T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (hgLe2 k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, GaloisRealizationCondition R U t e K (intervalProjection2 e 𝔱) N s ω := by
    clear hOmegaAux
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r hrZeroCond
      obtain ⟨l, lp, hModLoc, a⟩ := one2 (R := R) (slotDegree ch) ap hDiagInput unipotentCriterion_holds hIgnore hNormSmul st ta sl (rk D y k U hBZero G.map9.1) G (ty D U y G.map9.1).1 F hFrobenius3 (hOmega (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (hSl i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) hrZeroCond
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => hOmega (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos hrZeroCond lp.pos)
      have hPos := Nat.mul_pos lp.pos P0
      refine ⟨l * P, hPos, (lp.coprime_iff_not_dvd.2 hModLoc).mul_left cp.coprime_mul_right_right, fun G₀ finiteIndex => ?_⟩
      obtain ⟨j, g, hJ, hg⟩ := a _ (Subgroup.index_inf_ne_zero finiteIndex (B.kernel_index_le R hPos).1)
      obtain ⟨N, i, diagScale, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero finiteIndex (B.kernel_index_le R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left diagScale)
      have p1 := zpow_mem (pow_mem_congruence_of_dvd hJ.2 (Nat.pos_of_dvd_of_pos diagScale (pow_pos P0 i)) (diagScale.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (pow_mem_congruence_of_dvd hJ.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have hStep16 : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (diagScale.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem hJ.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv hNoPrimeFactor => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans hNoPrimeFactor)
        rw [hStep16]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.congruenceSubgroup_le_of_dvd (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.congruenceSubgroup_le_of_dvd (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans hNoPrimeFactor)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, diagScale, s, ms, hs⟩ := a G₀ finiteIndex
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos diagScale (pow_pos P0 j), fun p v σ E x w tPrime δ₀ q n c h => fin hPrimeBound11 scaleChain hFrobenius3 hOmegaAux fun ω m =>
    ⟨boundFn_one, hs ω m p v σ E x w tPrime δ₀ _ q (B.congr_iff_mem_kernel.1 c) h (logT_three_mul v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent.N
