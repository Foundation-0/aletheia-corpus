/- Reading edition
Derives effective Ackermann-scale bounds for subspace triple, prime reduction, Galois
comparison, level bound, and transport step witnesses by combining unipotent
approximation, torsion generation, and height constant estimates.
-/

import P.PureShimura.L.LadicFrobeniusLevelAssembly
import P.PureShimura.U.UniformConstantBoundsAssembly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.B
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open SubdataAndModularForms (hMem8)
open Filter Topology
variable {S : Scheme2}
theorem exists_subspace_triple_const_bound {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) (minLie : F.MinimalLieDomainProperties) (hMax2 : SpectrumCardTangentBound) (unipotentCriterion_holds : UnipotentCriterion) (log : LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (main_step_holds : LocalAlignmentMatrices) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (correctedSubmonoid : GenericElementIsStrip)
    (hRecovery2 : Ext S → TopElementMaximizesSpectrum S) (x : Ext S) (rk : LAdicLieSpanContains S) {D U₀} (s : Top.boundedSubspaceWithPrime D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (hundred_le_lam : ∀ y ∈ D.X, y ∈ project2 U₀ → SourceHypotheses.Condition D r₀ y) {c c' ζ} (_ : c' ≤ bitBound) (hIgnore : PureShimuraBounds2.QuantitativeReduction.auxiliaryPrimeGeneratorCondition S D r₀ c c' ζ) (hRelation3 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.envelopeAuxConst S D c)
    (id : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.discriminantConst D c) : ∃ c ≤ PureShimuraBounds2.A 12 bitBound, PureShimuraBounds2.Setup6.subspaceTripleConst S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, hIgnore⟩ := hIgnore
  obtain ⟨c₁, _, hRelation3⟩ := hRelation3
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, hrZeroCond, r1, hRelation3⟩ := hRelation3 y k η hi hh
  have scaled_C_zero_add_beta_le_C_zero_aux : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i b2 hConstructCost hFirstCard m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (add_le_pow_succ_add scaled_C_zero_add_beta_le_C_zero_aux r1 ((Real.log_le_self (by positivity)).trans (natCast_le_pow_self3 scaled_C_zero_add_beta_le_C_zero_aux _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have hStep16 := lt_prime_of_factorial_dvd w hFirstCard (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, hIgnore, -, ce, -⟩ := hIgnore p w y γ b2 (hundred_le_lam y hi.1 hy) ((mem_kernel_iff_sameValueAt (R := R) (by omega) mk).1 m) (by omega)
    (hConstructCost ▸ mem_fixing_subgroup_iff2.1 σ.2 _ hz) (hRelation3 p w (mt (·.mul_right _) hFirstCard) (hConstructCost ▸ mem_fixing_subgroup_iff2.1 σ.2)) (hConstructCost ▸ mk)
  obtain ⟨θ, e1, e2, e3, ⟨N, n1, j, neg_one_zpow_mul_self3⟩, N', hSubLe7, hPeriodFirst, hPeriodSecond⟩ := ce x.ar.1
  obtain ⟨frobElem, -, d1, d2, ⟨_, -, d3⟩, -⟩ := hIgnore.frob
  have hFixed : realMatrix δ *ᵥ z = z := realSpan_le_iff (W := (realMatrix δ).mulVecLin.eqLocus .id).2 (fun a h => (realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (d2 a h))) hIgnore.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z hIgnore.tor.1.1 θ N N' (p ^ j) e3.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (map_mem_adjoin (Rat.castHom ℝ) e1) ((isHom_intMatrixToReal (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) hFixed)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((hScalarAction D).1 𝔱 δ (Submodule.ext fun b =>
      mem_centralizer_iff2.trans (hIgnore.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) neg_one_zpow_mul_self3 hPeriodFirst hPeriodSecond
  have t := main_step_holds D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk hIgnore
  obtain ⟨W', -, hScaleLe4, hWPrimeRelation, hWPrimeBound, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o size2 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast pow_le_pow_mul5 (add_le_pow_succ_add p2 (add_le_pow_succ_add p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast hSubLe7))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, hWidthBound, periodVector3, cube_apply_eq_zero, -⟩ := t l o
  have u := hWidthBound.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {hMem8 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, hAlg13, rfl⟩ := exists_log_scaled_pow log size2 (mul_pos c0 frobElem)
    rw [← ad_map_ringHom, ad_smul]
    refine semiconj_adjoin ?_ _ (map_mem_adjoin v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l _)).2 a hAlg13).1 q))
    rintro _ rfl
    refine ⟨hMem8 δ ^ f, pow_mem (map_mem_adjoin (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← padic_cast_map_eq_complex v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map cube_apply_eq_zero v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => correctedSubmonoid D U y _ (main_statement_of_component_inputs D U y ex.1).1 (mem_normalizer_complexify_iff.2 (Submodule.span_mono (Set.image_mono (normalizer_partner_le_normalizer minLie ex.1 ex.2.1))
    (mem_normalizer_complexify_iff.1 (mem_normalizer_iff4.2 (mulVec_mem_of_mem_adjoin2 (restrictedStabilizer (matchesActivity_rho R mk) (x.hIgnore.2.2.2.2.1 D σ y γ _ mk (admissible_minimal_subspace hi.1)) v.κ) (ad_map_ringHom v.κ a ▸ map_mem_adjoin v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)).2 a size2).1)))))) (separable_minpoly_of_semiconj (sep.map (f := Rat.castHom ℂ)) ((aeval_map_ringHom3 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (spectrumCard_le_of_rep_bound hMax2 log hScalarAction v e (fun τ => hRecovery2 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) size2 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconj_adjoin (W := W.map v.κ) (𝒜 := curve_valuation_ratio_cases D (hMem8 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (commute_generators_of_uniformization v.κ periodVector3 ω h).symm⟩]) π m
    have := (RationalPeriodMap.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (hWidthBound.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (hWidthBound.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hWidthBound.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (kernel_index_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 frobElem) o
  rw [← pow_mul] at h
  rw [← spectrumCount_pow_eq i unipotentCriterion_holds log (show σ ∈ K R (3 ^ 2) from top.1) e o', spectrumCount_pow_eq_conj i hScalarAction hScaleLe4 hWPrimeRelation hWPrimeBound e, ← spectrumCount_pow_eq_conj v.κ hScalarAction hWidthBound periodVector3 cube_apply_eq_zero e]
  obtain ⟨a', q, q0, hAlg13, e'⟩ := exists_log_scaled_pow log size2 o'
  refine rank_idempotent_le D.mem (ad_map_ringHom v.κ a ▸ map_mem_adjoin v.κ (Algebra.adjoin_le ?_ (rep_mem_adjoin_of_log log h hAlg13))) (isHom_intMatrixToReal _ (haAux7 R l _).1.2)
    ((haAux7 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', ad_smul]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end PureShimura2.EffectiveLieBound.B
namespace PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence B Filter Topology
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel DiscriminantBoundOfDefinition PolynomialBoundOfLogDescent)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open GeometricPointStabilizers.R (supported_on_mono integralSize_mono2 forwardStep_mono span_le_of_real_mem conj_mem_degreeBlock bracket_mem_complexSpan mem_degreeBlock2 complexMatrix_mulVec_ratToComplex map_mulVec2 complexMatrix_map_ringEquiv)
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open PureShimura2.LT (hLowBound3 ad_ratToComplex ratToComplex_ad_mulVec)
open SubdataAndModularForms (hMem8)
open scoped IntermediateField
variable {S : Scheme2}
theorem exists_prime_reduction_witness_bound {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) (hBaseInput15 : StripCentralizerStructure) (hFlatRep : FixedVectorCommutation) (log : LogarithmExistence) (hIndex2 : NumberFieldGaloisIndex) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) (ty : TorusDecompositionFacts) {D U₀}
    (gen : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.orbitConst D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ bitBound) (r2 : 2 < r₀) (hundred_le_lam : ∀ y ∈ D.X, y ∈ project2 U₀ → SourceHypotheses.Condition D r₀ y)
    {c c' mm} (_ : c' ≤ bitBound) (hIgnore : PureShimuraBounds2.QuantitativeReduction.exceptionalPrimeFieldCondition S D r₀ c c' mm) : ∃ c ≤ PureShimuraBounds2.A 9 bitBound, PureShimuraBounds2.Setup6.primeReductionWitness S D U₀ mm c r₀ := by
  obtain ⟨-, hIgnore⟩ := hIgnore
  obtain ⟨b, _, hNormSmul⟩ := gen
  obtain ⟨w⟩ := (projectiveNumerator r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.map9.1).1
  obtain ⟨g1, ⟨N, n1, neg_one_zpow_mul_self3⟩, -⟩ := hNormSmul y U t B g m
  have n0 := neg_one_zpow_mul_self3.1
  obtain ⟨r, k₁, _, hrZeroCond, localSubring, reducedPoly, chainDim, h⟩ := hIgnore y k η _ t ((B + 1) * N) (hundred_le_lam y i.1 hy) i o g1 (of_rational_approx (by positivity) (B + 1) (by simp) fun a =>
    (neg_one_zpow_mul_self3.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [matrixCentralizer], h⟩) fun j => (g.fix_advice.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have hOFirst := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hBNonneg2 : (0 : ℝ) ≤ B := B.cast_nonneg
  have scaled_C_zero_add_beta_le_C_zero_aux : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    pow_le_pow_mul5 (le_of_eq_of_le (by push_cast; ring) (add_le_pow_succ_add (scaled_C_zero_add_beta_le_C_zero_aux p q) (weight_polynomial_matrix_bound (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (mul_le_pow_add7 (scaled_C_zero_add_beta_le_C_zero_aux p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (pow_le_pow_mul5 (weight_polynomial_matrix_bound (a := B + 2) (by simp only [X]; linarith)) b))
        (weight_polynomial_matrix_bound (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := scaled_C_zero_add_beta_le_C_zero_aux 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, log_mul_le x0 hrZeroCond (by omega) (localSubring.trans h0) (log_le_pow_self x0 _), inferInstance,
    reducedPoly.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (hIndex2 k₁).2 q O σ p fun e => n ((chainDim q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn hCase7 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (haAux7 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ mem_fixing_subgroup_iff2.1 σ.2 a (l j)) (e ▸ hγ)
    ((mem_kernel_iff_sameValueAt (by omega) hγ).1 cn) (hFlatRep D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (ad_embed_eq_zero_iff w.κ).1 (reg2 hBaseInput15 main_statement_of_component_inputs g m ((hCase7.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.map9.1)
        ((ad_embed_eq_zero_iff _).2 (ad_mulVec_eq_zero_of_fixed hA p)) ((ad_embed_eq_zero_iff _).2 (ad_mulVec_eq_zero_of_fixed hA q)) (embed_comp_ratVec w.κ (matrixCentralizer t) ▸ (ad_embed_eq_zero_iff _).2 p') (embed_comp_ratVec w.κ (matrixCentralizer t) ▸ (ad_embed_eq_zero_iff _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨lt_prime_of_factorial_dvd v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (scaled_C_zero_add_beta_le_C_zero_aux p p.cast_nonneg)) (by omega))⟩
end PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 norm_sub_le_of_le_of_le norm_add_le_of_le4)
theorem bound_of_height_const {D : Datum2} {c : ℕ} (h : PureShimuraBounds2.Setup6.heightConst7 D c) : ∀ {C : D.ThetaFamilyData} {y V t p} {v : RulePiece p} {E x w 𝔱 δ₀}, N.HasPrimeLocalData C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ toFamily2 D V ⊔ D.lieCenter V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ SemisimpleElementData D 𝔱 N z f d := fun ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => mem_centralizer_iff2.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
namespace PureShimura2.EffectiveLieBound.IsCheapDecodable
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Finset
open Transfer4 (queryKey Lower2 logT)
open E (toPadicSquareMatrix)
open GeometricPointStabilizers (EntriesBounded2 hHeightAux4 indexMap2 toFamily2)
open PadicLevelBounds (pairConsistencyIndicator FiniteGrowthAlgebra padicGL shiftedCoordEval std_properties)
open PadicLevelBounds.Ab (FinitenessEstimates)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one norm_add_le_of_le4 norm_sub_le_of_le_of_le unitBallSubring integralAuto_iff)
open PrimePowerGaloisDescent (norm_intMatrix_le_one norm_le_of_prime_pow_dvd norm_and_inv_le_one mul_inv_and_inv_mul_of_isUnit)
theorem inv_conj_pow {G : Type} [Group G] (u x : G) (k : ℕ) : (u⁻¹ * x * u) ^ k = u⁻¹ * x ^ k * u := by
  simpa using conj_pow (a := u⁻¹) (b := x) (i := k)
theorem pow_mulVec_fixed2 {n : ℕ} {A : SquareMatrix n ℚ} {b : Vec2 n ℚ} (h : A *ᵥ b = b) (k : ℕ) : A ^ k *ᵥ b = b := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ, ← mulVec_mulVec, h, i]
theorem exists_galois_comparison_bound {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) (hbMem : UnipotentConjugationSeparation) (hIgnore : LocalAlignmentMatrices) (hNormSmul : PrimeToPTorsionGeneration) (st : BoundedDiagonalTorsion) (S : Scheme2) (haStep : GeometricPointStabilizers.UnipotentApproximationInput) (ty : GeometricPointStabilizers.TorusDecompositionFacts) (D : Datum2) (hn : D.n ≤ bitBound)
    (hk : (killingMatrix2 D.L ℤ).det.natAbs ≤ bitBound) (ta : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.heightConst7 D c) {mm : ℕ} (hOrbitBound3 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.torusElementWitness D mm c) : ∃ c ≤ PureShimuraBounds2.A 12 bitBound, PureShimuraBounds2.Setup6.galoisComparisonWitness S D mm c := by
  classical
  obtain ⟨c₁, _, ta⟩ := ta
  obtain ⟨c₂, _, hOrbitBound3⟩ := hOrbitBound3
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (killingMatrix2 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, by subst hc; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ hLast h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := PrimePowerGaloisDescent.bound_of_height_const ta h.to_combined_input
  have nm := (PrimePowerGaloisDescent.N.sup_eq_and_ad_mem st G h.to_combined_input).2 _ ((ta.ker _).1.2 (ad_mulVec_self _))
  obtain ⟨hStep16, r₀, γ, c, e', δ, mk, hOffDiag, ⟨mp, height_bound_of_offdiag⟩, hExtra⟩ := h
  rw [hLast] at mk
  obtain ⟨d₂, d2, d3, hOrbitBound3⟩ := hOrbitBound3 𝔱 x _ z f d₁ hOffDiag.tor.1 ta mp
  obtain ⟨N₁, n1, down2⟩ := G.map9.2
  obtain ⟨tg, ce, -⟩ := st D U y G.map9.1.1
  have hMemImage : ∀ M, logT p M → std_properties (w M) ∈ FinitenessEstimates D := fun M q => ((canonical_heights_holds3 D 3).2 _ (((canonical_heights_holds3 D 3).1 _).1 (hOffDiag.action_entry_compatible M q).1).1).2.2
  have h1 : ∀ M, logT p M → ∀ a ∈ toFamily2 D U, queryKey (w M).1 *ᵥ a ∈ toFamily2 D U := fun M q => by
    rw [← ((hNormSmul D).choose_spec y U t B G (ty D U y G.map9.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.shiftDerivation _).comap (queryKey (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (hExtra.2.2.1 M q).2 a i, _, (hExtra.2.2.1 M q).2 b j, harm.monoElt (hMemImage M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (FiniteGrowthAlgebra D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ FinitenessEstimates D ∧ g.1 *ᵥ matrixCentralizer t = matrixCentralizer t :=
    ⟨⟨⟨{g | g ∈ FinitenessEstimates D ∧ g.1 *ᵥ matrixCentralizer t = matrixCentralizer t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set pairConsistencyIndicator, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, HasBoundedProjectiveCoords p w W ∧
    ¬ UniformPowerComparison (2 * D.n) (hsCompat l (toFamily2 D U)) ((hsCompat l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have hundred_le_lam : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : padicGL D.n l, (IsBoundedConjugator u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * shiftedCoordEval l α ∈ rangeSubfield2 D.n l ∧
        ∀ l' : pairConsistencyIndicator, l' ≠ l → shiftedCoordEval l' α ∈ rangeSubfield2 D.n l' ∧ ‖(shiftedCoordEval l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ FinitenessEstimates D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ Lower2 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • queryKey A ∧
        s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer z)} ∧ ¬ ‖(u⁻¹ * shiftedCoordEval l (s ^ mm) * u).1‖ ≤ 1) ∧ ∀ N, logT p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((shiftedCoordEval l (std_properties (w N)))⁻¹.1 * toPadicSquareMatrix (queryKey (γ N)) * (shiftedCoordEval l (std_properties (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 countable_mvPolynomial2 => by
    obtain ⟨nd, W, hWidthBound, hWSpec⟩ := (hB l).1 m
    obtain ⟨W', hWAuxSpec, periodVector3, -, -, cube_apply_eq_zero⟩ := hIgnore D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ hStep16 mk hOffDiag l (hundred_le_lam l m).2
    obtain rfl := projectiveCoords_unique hWidthBound hWAuxSpec v.hp.1 hStep16 (hundred_le_lam l m).2
    have hScaleLe4 := PrimePowerGaloisDescent.mem_of_projective_coords hWidthBound v.hp.1 hStep16 (hundred_le_lam l m).2 _ fun M q => PrimePowerGaloisDescent.cast_mem_stabilizer (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, hFrame7, sj, hBoundSpec6⟩ := hOrbitBound3 l M nd.1.1.1.2 M0 countable_mvPolynomial2
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 exists_lower_bound_of_four_places.2.1.isUnit
    have hMemCompare := levelStepCount.1 (show shiftedCoordEval l (s ^ mm) ∈ rangeSubfield2 D.n l by
      rw [map_pow]; exact pow_mem (gl_conj_mem_variation exists_lower_bound_of_four_places (l.2.coprime_iff_not_dvd.1 (mulVec_eq_zero_of_det_ne_zero.of_dvd_right (dvd_mul_right _ _)).symm)) mm)
    obtain ⟨π, pj⟩ := PrimePowerGaloisDescent.blockProjectionMatrix (l := l) tg.1.2.1 down2 nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, hOneLeZ2, dvd_of_hat_eq_zero, hDetNe22⟩ := hbMem _ D.L l ⟨_, D.mem⟩ (by have := (hundred_le_lam l m).1; omega) (by
        rw [← killingMatrix_mapMatrix (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (shiftedCoordEval l (s ^ mm)).1 (PrimePowerGaloisDescent.truncWittVars_of_not_dvd ta nd.1.1.1.1) pj (PrimePowerGaloisDescent.cast_mem_normalizer_padicSpan nm) (PrimePowerGaloisDescent.heightAux_mul (PrimePowerGaloisDescent.heightAux_mul (PrimePowerGaloisDescent.heightAux_inv periodVector3) r1) periodVector3)
      (integralAuto_iff.2 ⟨isAut_map_ringHom (Rat.castHom ℚ_[l]) (show D.Hom D (s ^ mm).1 from (FinitenessEstimates D).pow_mem (x := s) s1 mm).1, hMemCompare.1, _, (shiftedCoordEval l (s ^ mm)).mul_inv, hMemCompare.2⟩)
      (PrimePowerGaloisDescent.mulBound (l := l) ta ▸ PrimePowerGaloisDescent.padicSpan_le (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ indexMap2 b = indexMap2 b by rw [← mulVec_mulVec, ← mulVec_mulVec, cube_apply_eq_zero b a, mulVec_mulVec, (mul_inv_and_inv_mul_of_isUnit periodVector3.1.1).2, one_mulVec],
          (PrimePowerGaloisDescent.ratMatrix_mulVec_cast2 _ b).trans (congrArg indexMap2 (pow_mulVec_fixed2 (s2 b a) mm))⟩) (PrimePowerGaloisDescent.mulBound (l := l) ta ▸ hBoundSpec6) fun a => hWSpec fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict hScaleLe4) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 periodVector3.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, b1, b2⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨hScaleLe4 _ b1.1, _, PrimePowerGaloisDescent.mulBound (l := l) ta ▸ b1.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (norm_mulVec_le_of_norm_le_one (norm_and_inv_le_one periodVector3).1 _).trans (b2.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_mulVec_le_of_norm_le_one (norm_and_inv_le_one periodVector3).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (mul_inv_and_inv_mul_of_isUnit periodVector3.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := dvd_of_hat_eq_zero.isUnit_exp
    simp only [← hu, ← coe_units_inv, hNBoundReal zero_le_one, hNBoundReal (pow_nonneg l.1.cast_nonneg D.n)] at hDetNe22
    refine ⟨u, ⟨⟨hDetNe22.1, hDetNe22.2.1⟩, fun M M0 countable_mvPolynomial2 => ?_⟩, ⟨s, s1, q, A, s2, mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, hFrame7, sj, hDetNe22.2.2.2⟩, fun N lv coordWeight => ?_⟩
    · have relativeMass : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, hAlpha, -, hFinal⟩ := haStep D _ y l M Z tg M0 countable_mvPolynomial2 hOneLeZ2 dvd_of_hat_eq_zero _ (inv_pos.2 relativeMass)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : pairConsistencyIndicator, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, hAlpha _ (ce ▸ G.fix_advice.1.1)⟩, mem_of_norm_sub_one_lt_one ?_, fun l' a => ⟨gl_conj_mem_variation a2 (nd l' a j), hPolar (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le hDetNe22.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ relativeMass).1 (by rw [mul_one]; exact (norm_lt_iff_entries (inv_pos.2 relativeMass)).2 hFinal))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = shiftedCoordEval l (std_properties (w N)) := ⟨_, rfl⟩
      have weight_one : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨norm_intMatrix_le_one _, norm_intMatrix_le_one _, (hNBoundReal (norm_nonneg _)).1 (hWidthBound N lv)⟩
      rw [← o, show ω⁻¹.1 * toPadicSquareMatrix (queryKey (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - toPadicSquareMatrix (queryKey (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (mul_inv_and_inv_mul_of_isUnit periodVector3.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact norm_add_le_of_le4 hDetNe22.2.2.1 (norm_conj_le_of_scaled ⟨hDetNe22.1, hDetNe22.2.1⟩ (((norm_mul_le_of_norm_le_one weight_one.2.1 _).trans (norm_sub_le_of_le_of_le ((hProd5 (norm_and_inv_le_one periodVector3).1 _).trans ((hProd5 (norm_and_inv_le_one r1).1 _).trans
        ((hProd5 (norm_and_inv_le_one periodVector3).2 _).trans weight_one.2.2))) (norm_add_le_of_le4 ((norm_mul_le_of_norm_le_one (norm_and_inv_le_one r1).1 _).trans weight_one.2.2) ((hProd5 weight_one.1 _).trans
          ((hNBoundReal (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((norm_le_of_prime_pow_dvd coordWeight).trans_eq (mul_one _).symm)))
  have hPowCardLe : ∀ T : Finset pairConsistencyIndicator, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 hLeMul3 hMemCover2 using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (hundred_le_lam l (hT m)).1; omega)).mul_left (wittAdditionPullback (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : logT p N := hN ▸ PrimePowerGaloisDescent.logT_three_mul v.hp.1 hStep16 (v.hp.1.coprime_iff_not_dvd.1 (wittAdditionPullback (l := ⟨p, v.hp.1⟩) (fun a => (hundred_le_lam _ (hT a)).2 rfl) _).symm)
    have hNSqValid : logT p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have hPowDvd : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : pairConsistencyIndicator => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := exists_pow_eval_lower_bound 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (FiniteGrowthAlgebra D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ FinitenessEstimates D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ Lower2 d s.1 :=
      ⟨⟨⟨{s | s ∈ FinitenessEstimates D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ Lower2 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', lower_mul2 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [queryKey], by simp [queryKey]⟩, fun _ => Iff.rfl⟩
    obtain ⟨𝒯, hT'⟩ : ∃ 𝒯 : Submonoid (FiniteGrowthAlgebra D.n), ∀ r, r ∈ 𝒯 ↔ ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer z)} ∧ s ^ mm = r :=
      ⟨⟨⟨{r | ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer z)} ∧ s ^ mm = r}, by
        rintro _ _ ⟨a, a1, a2, rfl⟩ ⟨b, b1, b2, rfl⟩
        exact ⟨a * b, mul_mem a1 b1, mul_mem a2 b2, Commute.mul_pow (Units.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b2
          (Algebra.commute_of_mem_adjoin_self a2).symm)) mm⟩⟩, 1, one_mem _, one_mem _, one_pow _⟩, fun _ => Iff.rfl⟩
    have hIterate := exists_element_with_prescribed_unboundedness 𝒯 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, hFrame7, sj, hBoundSpec6⟩ := hLeMul3 l m
      have coordWeight : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : pairConsistencyIndicator => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have countable_algebraicClosure_rat : ∀ a ∈ T, q.Coprime a := fun a b => mulVec_eq_zero_of_det_ne_zero.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (coordWeight a b c)).mul_left _)
      exact ⟨s ^ mm, (hT' _).2 ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (mulVec_eq_zero_of_det_ne_zero.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (countable_algebraicClosure_rat a b).pow_right _), exists_lower_bound_of_four_places⟩, sj, rfl⟩, hBoundSpec6, fun a b c => by
          rw [map_pow, ← inv_conj_pow]; exact pow_mem (conj_mem_variation (u1 a b).1 (coordWeight a b c) (hPolar hFrame7 (a.2.coprime_iff_not_dvd.1 (countable_algebraicClosure_rat a b).symm))) mm⟩
    clear hLeMul3 hB hIgnore hOrbitBound3 ta hNormSmul st hbMem
    obtain ⟨ω, o⟩ : ∃ ω, ω = std_properties (w (N ^ 2)) := ⟨_, rfl⟩
    have weight_one : ∀ l : pairConsistencyIndicator, shiftedCoordEval l ω ∈ rangeSubfield2 D.n l := fun l => o ▸ levelStepCount.2 ⟨norm_intMatrix_le_one _, norm_intMatrix_le_one _⟩
    have hComp10 := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨hMemImage _ hNSqValid, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg matrixCentralizer (hExtra.2.2.1 _ hNSqValid).1)⟩)) g1)
    have hNormBound : ∀ l : pairConsistencyIndicator, ‖(N : ℚ_[l])‖ * ‖(shiftedCoordEval l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(shiftedCoordEval l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (norm_le_of_prime_pow_dvd (hPowDvd l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (ackermann_bound_add_one_le_of_lt (inv_mem (weight_one l)) (norm_left_le_of_mul (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (norm_left_le_of_mul (weight_one l) (ackermann_bound_add_one_le_of_lt ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (levelStepCount.1 (mul_mem (weight_one l) ((g2 l).2 m))).imp (mul_le_one₀ (PadicLevelBounds.AdelicCongruence.norm_natCast_le_one7 N) (norm_nonneg _)) (mul_le_one₀ (PadicLevelBounds.AdelicCongruence.norm_natCast_le_one7 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := exists_int_of_padic_norm_le fun l => (norm_pair_quad_smul N (ω * g).1).trans_le (hNormBound l).1
    obtain ⟨A₂, e2⟩ := exists_int_of_padic_norm_le fun l => (norm_pair_quad_smul N (ω * g)⁻¹.1).trans_le (hNormBound l).2
    obtain ⟨A₃, e3⟩ := exists_int_of_padic_norm_le (X := (ω * g)⁻¹.1 * queryKey (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [pair_quad_conj, map_mul]
      by_cases m : l ∈ T
      · have := (hProd5 (levelStepCount.1 ((g2 l).1 m)).1 _).trans ((norm_mul_le_of_norm_le_one (levelStepCount.1 ((g2 l).1 m)).2 _).trans (hMemCover2 l m _ hNSqValid (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (hPowDvd l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := levelStepCount.1 (mul_mem (weight_one l) ((g2 l).2 m))
        exact (hProd5 this.1 _).trans ((norm_mul_le_of_norm_le_one this.2 _).trans (norm_intMatrix_le_one _))
    have := height_bound_of_offdiag N _ lv hComp10.1 hComp10.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [e3, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (SquareMatrix D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * toPadicSquareMatrix B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := hIterate J (mem_powerset.1 m)
    obtain ⟨s₀, s1, -, hDecomp⟩ := (hT' s).1 s1
    obtain ⟨mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, d, hFrame7, hBoundSpec6⟩ := (hS s₀).1 s1
    have hValEq : s₀.1 ^ mm * queryKey (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s₀ ^ mm * (std_properties (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [hDecomp, ← o, mul_assoc, inv_mul_cancel_left])
    have hConjEq : ∀ l, (u l)⁻¹.1 * toPadicSquareMatrix (s * g).1 = ((u l)⁻¹ * shiftedCoordEval l s * u l * ((u l)⁻¹ * shiftedCoordEval l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * shiftedCoordEval l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s₀.1, d, mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, hFrame7, hBoundSpec6, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (norm_left_le_of_mul ((g2 l).1 (mem_powerset.1 m a)) (hConjEq l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [hValEq]; simp [queryKey]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (matrix_norm_le_iff zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (hProd5 (norm_intMatrix_le_one A) _).trans (levelStepCount.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← hConjEq, mul_assoc, show toPadicSquareMatrix _ * toPadicSquareMatrix _ = _ from (map_mul (ratMatrixCastHom ℚ_[l]) _ _).symm, ← hValEq, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, PrimePowerGaloisDescent.norm_natCast_eq_one_of_not_dvd4 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (hPowDvd l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (hPowCardLe T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have theta_mem_projective_cone : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.evalRight.1 d2) down2.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (hPowCardLe _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.evalRight.2.1.trans theta_mem_projective_cone) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end PureShimura2.EffectiveLieBound.IsCheapDecodable
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter NumberField
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 mem_tensor_iff2 norm_sub_le_of_le_of_le norm_add_le_of_le4)
open B (mem_fixing_subgroup_iff2 binaryEquiv)
theorem exists_level_bound_witness {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) (ch : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.globalConst c) (hIndex2 : NumberFieldGaloisIndex) (derivation_eq_fderiv_chart : FrobeniusValuationExistence) (unipotentCriterion_holds : UnipotentCriterion) (hPrimeBound11 : GaloisTwistNormalization) (hIgnore : LocalAlignmentMatrices) (hNormSmul : PrimeToPTorsionGeneration) (st : BoundedDiagonalTorsion) (hDiagLaws : rankInvariant)
    (sl : BoundedSymplecticDiagonalization) (subspace_conjugation_statement : CentralizerConjugationToTorus) (S : Scheme2) (ty : TorusDecompositionFacts) {f₀ : ℕ} (_ : f₀ ≤ bitBound) (D : Datum2) (hn : D.n ≤ bitBound) {mm : ℕ} (relfinrank_bounds_of_orbit_card : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.galoisComparisonWitness S D mm c)
    (tr : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.heightConst7 D c) : ∃ c ≤ PureShimuraBounds2.A 20 bitBound, PureShimuraBounds2.Setup6.levelBoundWitness S D mm f₀ c := by
  obtain ⟨c₁, _, ch⟩ := ch
  obtain ⟨c₂, _, relfinrank_bounds_of_orbit_card⟩ := relfinrank_bounds_of_orbit_card
  obtain ⟨c₃, _, tr⟩ := tr
  obtain ⟨c₄, h₄, wf⟩ := exists_wellformed_constant_pow D.n
  obtain ⟨hFirst, h₅, hStronger⟩ := PadicLevelBounds.HasBoundedProjectiveCoords.exists_bounded_constant ((D.n + 1) ^ (D.n + 1))
  replace h₄ : c₄ ≤ PureShimuraBounds2.A 1 bitBound := h₄.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  replace h₅ : hFirst ≤ PureShimuraBounds2.A 6 bitBound := h₅.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * hFirst + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, by subst e₆; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h hChartSpec9 => ?_⟩
  have hTy := (ty D U y G.map9.1).1
  obtain ⟨s1, -, mulVec_eq_zero_of_det_ne_zero⟩ := st D U y G.map9.1.1
  obtain ⟨scaleChain, -, cm, -⟩ := mulVec_eq_zero_of_det_ne_zero e F
  obtain ⟨le, B', z, f, d, b', T⟩ := bound_of_height_const tr h.to_combined_input
  obtain ⟨-, hSl, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.map9.1.1 F T le
  obtain ⟨fd, fr, hStructure, st'⟩ := kerFixedField T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := binaryEquiv F₁
  have hApply2 := hStronger F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.right_base_of_compatible_forms.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.right_base_of_compatible_forms.2.2.2.2 _ (hStructure σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, hDegBound, hLeE, relfinrank_bounds_of_orbit_card⟩ := relfinrank_bounds_of_orbit_card k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  replace h := h.to_combined_input
  obtain ⟨nReg, nb, down2⟩ := G.map9.2
  obtain ⟨⟨Ω, hOmega, weight_one, hOmegaSpec⟩, -⟩ := wf D.L e _ (killing_det_ne_zero D.mem) scaleChain hSl
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * nReg := ⟨_, rfl⟩
  have hStep16 := h.1
  have hrZeroCond : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.evalRight.1; have := down2.1; rw [hr]; positivity
  have hK6 := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => hChartSpec9 _ (weight_one ω.2)
  choose l u _ l1 routing_lower_bound hSpanLe11 locUnif using fun ω : Ω => ch (hgLe2 F₁ ⊓ hgLe2 K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (EffectiveLieBound.B.fixing_antitone le_sup_left) (EffectiveLieBound.B.fixing_antitone le_sup_right)⟩ (fun ρ m => ⟨mem_fixing_subgroup_iff2.2 fun a i => (congrArg (τ ω)
      (mem_fixing_subgroup_iff2.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (hgLe2 K).mul_mem ((hgLe2 K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(hIndex2 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (hIndex2 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have coordWeight : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' torusAlt δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := bound_of_height_const tr h'
    obtain ⟨-, ca', -, hCa, -⟩ := sl D U y e torusAlt _ z' f' d' G.map9.1.1 F T' le'
    have lv := logT_three_mul v.hp.1 hStep16 fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have hLog := logT_three_mul v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin hPrimeBound11 (a := hMem8 (queryKey (w (3 * N)).1)) (a' := (hMem8 (queryKey (w' (3 * N)).1))⁻¹) scaleChain hSl hOmegaSpec fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := binaryEquiv (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', hTauExt, algebraicCoord⟩, -⟩ := derivation_eq_fderiv_chart _ (u ω) (F₁ ⊔ K)
    have hAgree : ∀ {A : ComplexSubfield}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ hgLe2 A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (algebraicCoord a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (mem_fixing_subgroup_iff2.1 j a m))
    exact PrimePowerGaloisDescent.N.exists_isTwistedConj_transfer unipotentCriterion_holds hIgnore hNormSmul st hDiagLaws subspace_conjugation_statement R G hTy F s s' h h' T T' hSl ca' hCa down2 (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (coordWeight ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (coordWeight ω) cn
      (fun W => relfinrank_bounds_of_orbit_card _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (routing_lower_bound ω)) lv hLog hTauExt
      (mem_fixing_subgroup_iff2.2 fun a m => (hAgree le_sup_right (hSpanLe11 ω).2 a m).trans (mem_fixing_subgroup_iff2.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => hAgree le_sup_left (hSpanLe11 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have relativeMass : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have hLogNonneg := Real.log_nonneg q0
    have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
    have theta_mem_projective_cone : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hApply2.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.evalRight.2.1.trans ‹_›)) (hDegBound.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have hLogLe := Real.log_le_log (Nat.cast_pos.2 hrZeroCond) (Nat.cast_le.2 y2)
    have hLogLeSum := Real.log_le_log (by positivity) (Nat.cast_le.2 (hLeE.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at hLogLe hLogLeSum
    have hIndexLe : ((hgLe2 F₁ ⊓ hgLe2 K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((hIndex2 F₁).1.trans_le fr) ((hIndex2 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at locUnif
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using hOmega)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((locUnif ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (EffectiveLieBound.B.natCast_le_pow_self3 scaled_C_zero_add_beta_le_C_zero_aux _) (by linarith))) _)) _
    push_cast at hLogLeSum hLogLe theta_mem_projective_cone ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]
end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
namespace PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence B Filter Topology
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel DiscriminantBoundOfDefinition PolynomialBoundOfLogDescent)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open GeometricPointStabilizers.R (supported_on_mono integralSize_mono2 forwardStep_mono span_le_of_real_mem conj_mem_degreeBlock bracket_mem_complexSpan mem_degreeBlock2 complexMatrix_mulVec_ratToComplex map_mulVec2 complexMatrix_map_ringEquiv)
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open PureShimura2.LT (hLowBound3 ad_ratToComplex ratToComplex_ad_mulVec)
open SubdataAndModularForms (hMem8)
open scoped IntermediateField
open PadicLevelBounds (IsIntegralWithDenom productCoeff Condition)
open PadicLevelBounds (IsIntegralWithDenom productCoeff Condition)
open PadicLevelBounds.exponentialTransportMatrix (inj normalize_permutation_endpoints compatibility_holds)
open GeometricPointStabilizers.R (semisimple_commutantSpan exists_transfer_level)
theorem transport_step_witness_one {S : Scheme2} (lv : F.CanonicalHeights2) (minLie : F.MinimalLieDomainProperties) (estimates_of_bounded_fibers : UnitOrbitFiniteness) (val : DiscreteValueAndLogHeightBounds) (main_step_holds : LocalAlignmentMatrices) (log : LogarithmExistence) (wf : WellFormed) (ta : FixesCombinedOffsets) (exists_iterated_contraction : BoundedSymplecticDiagonalization) (main_statement_of_component_inputs : BoundedDiagonalTorsion)
    (gen : PrimeToPTorsionGeneration) (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) (hOrbitCard4 : SourceHypotheses.GaloisPreservesIntegerSteps S) (ty : TorusDecompositionFacts) (D' D : Datum2) (mm : ℕ) : PureShimuraBounds2.Setup6.transportStepWitness S D D' mm 1 := by
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex hSlotDegree ev ⟨hStep16, r₀, γ, c, f, δ₁, mk, hIgnore, -, -, hSelected, hStepLog, -⟩ hChartSpec9 hCase7 m0 H M hSecondFactor
  rw [ev] at mk
  rw [pow_one]
  have htU := gp.map9.1.1
  obtain ⟨scaleChain, ae, ce, -, hAeExtra, ge⟩ := (main_statement_of_component_inputs D U y htU).2.2 e hSlotDegree.fac.1
  obtain ⟨_, hNormSmul⟩ := gen D
  obtain ⟨g1, -, g2, hComp10⟩ := hNormSmul y U t B gp (ty D U y gp.map9.1).1
  have height_bound_of_offdiag : D.lieCenter 𝔱 = 𝔱 := Submodule.ext fun b => mem_centralizer_iff2.trans (hIgnore.tor.2.1 b).symm
  obtain ⟨N, hRegN, down2⟩ := hIgnore.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N hIgnore.tor.1 height_bound_of_offdiag hIgnore.reg.1 down2 hIgnore.tor.2.2
  obtain ⟨⟨hInst⟩, hReach, -⟩ := exists_iterated_contraction D U y e 𝔱 _ _ _ _ htU hSlotDegree.fac.1 T (hSelected.trans (sup_le_sup_left inf_le_left _))
  clear hNormSmul tt T
  have hSlotApply := compatibility_holds hSlotDegree htU.1.2.1 (semisimple_commutantSpan minLie htU) (semisimple_commutantSpan minLie ex.1)
  have hw : ∀ γ ∈ D.level2 3, D.Hom D (queryKey γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have hCommute : ∀ M, logT p M → Commute (hMem8 (queryKey (w M).1)) e := fun M u => ge _ (hIgnore.action_entry_compatible M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.shiftDerivation _).comap (queryKey (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, hLeMul3, rfl⟩
      exact Submodule.subset_span ⟨_, (hStepLog M u).2 a u1, _, (hStepLog M u).2 b hLeMul3, harm.monoElt (hw _ (hIgnore.action_entry_compatible M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : Place2 l), l ≠ p → ∃ W : SquareMatrix D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, logT p M → RationalPeriodMap u.toVal (u.ν M) (W - hMem8 (queryKey (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {hMem8 δ}, π * π = π →
        ∃ π' : SquareMatrix D'.n ℂ, RationalPeriodMap u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := main_step_holds D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ hStep16 mk hIgnore l lp
    have size2 := log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := exists_logs_intertwining size2.1 (log _ _ l _ ⟨_, D'.mem⟩ (haAux7 R' l σ)).1 m0
    obtain ⟨id, hFlatRep⟩ := hCase7.2 l u A' lp a2
    replace hFlatRep := hFlatRep U' ex
    have cm := commute_limit_of_commute u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 hStep16.ne).mul_left ((cp l lp).pow_left j)⟩) hCommute
    have hm := isHom_intMatrixToReal u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, lieNormalizer D.L (D.partner y) ≤ lieNormalizer D.L V → u.κ ∘ A ∈ lieNormalizer D.L (degreeBlock V) := fun h => mem_normalizer_complexify_iff.2 (Submodule.span_mono (Set.image_mono h)
      (mem_normalizer_complexify_iff.1 (mem_normalizer_iff4.2 (ad_map_ringHom u.κ A ▸ mulVec_mem_of_mem_adjoin2 (restrictedStabilizer (matchesActivity_rho R mk) (hOrbitCard4 D _ y γ _ mk (admissible_minimal_subspace htU.1.1)) u.κ) (map_mem_adjoin u.κ (size2.2 A a1).1)))))
    have b1 : ∀ a ∈ degreeBlock U, ad D'.L ℂ (u.κ ∘ A') *ᵥ hMem8 β *ᵥ a = hMem8 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (span_le_of_real_mem (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (hMem8 β).mulVecLin).eqLocus ((hMem8 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (toPadicMatrix β) (indexMap2 a) fun j => (congrArg (_ *ᵥ ·) (PadicLevelBounds.AdelicCongruence.comp_mulVec_eq_map_mulVec2 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [PadicLevelBounds.AdelicCongruence.comp_mulVec_eq_map_mulVec2, ad_map_ringHom, embed_comp_ratVec, show (toPadicMatrix β).map u.κ = hMem8 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have b2 : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := hAeExtra.ge ⟨z, rfl⟩
      have neg_one_zpow_mul_self3 := ce _ (n0 (normalizer_partner_le_normalizer minLie htU gp.map9.1.2.1))
      rw [← normalize_permutation_endpoints hSlotDegree.psi.1 q, hSlotDegree.psi.2 a h, mulVec_mulVec, ((main_statement_of_component_inputs D' U' y' ex.1).2.2 e' hSlotDegree.fac.2).2.2.1 _ hFlatRep.1, ← mulVec_mulVec, b1 a h,
        ← hSlotDegree.psi.2 _ (mem_normalizer_iff4.1 (n0 (idealizer_antitone_of_le minLie htU gp.map9.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact normalize_permutation_endpoints hSlotDegree.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← neg_one_zpow_mul_self3, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (estimates_of_bounded_fibers _ _ D.L D'.L _ hInst e e' (ψ * W.map u.κ) (hMem8 δ) _ (killing_det_ne_zero D.mem)
      ⟨scaleChain, hSlotApply.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (mem_normalizer_iff4.2 (bracket_mem_complexSpan (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, hSelected u, b, le_sup_left (a := toFamily2 D U) v, rfl⟩)) s hs)), (span_le_of_real_mem (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (complexMatrix_mulVec_ratToComplex δ a).trans (congrArg _ ((hIgnore.tor.2.2 a).1 h))) hs, hFlatRep.2.2 _ (hSlotDegree.fac.2.2.2.prop.2.1 (hSlotApply.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (isHom_intMatrixToReal (Rat.castHom ℂ) hIgnore.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← padic_cast_map_eq_complex u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, hSlotDegree.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), hSlotApply.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, hSlotApply.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine b2 _ ((mulVec_mulVec _ _ _).trans (conj_mem_degreeBlock (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← embed_comp_ratVec u.κ, ← PadicLevelBounds.AdelicCongruence.comp_mulVec_eq_map_mulVec2]
    exact (ad_embed_eq_zero_iff _).2 (ad_mulVec_eq_zero_of_fixed a1 (fx a h))
  obtain ⟨N₁, n1, hOneLeZ2⟩ := gradedProjector hIgnore.sep.1
  obtain ⟨N₂, neg_one_zpow_mul_self3, _, dvd_of_hat_eq_zero⟩ := exists_transfer_level minLie htU ex.1 hSlotDegree 1
  rw [one_pow, mul_one] at dvd_of_hat_eq_zero
  obtain ⟨X, N₃, hX, hSubLe7, hDetNe22⟩ := exists_integral_factorization (inj hSlotApply) (fun i j => isAlgebraic_of_isIntegral_mul neg_one_zpow_mul_self3 (dvd_of_hat_eq_zero i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, hMEq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have countable_mvPolynomial2 := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have hMMValid : logT p (M * M₁) := ⟨mul_pos hSecondFactor.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), hSecondFactor.2.1.mul_right _, hSecondFactor.2.2.mul_left countable_mvPolynomial2⟩
  obtain ⟨hg, cg, st, hStepLog, lc⟩ := And.intro (hIgnore.action_entry_compatible _ hMMValid).1 (And.intro (hCommute _ hMMValid) (And.intro (hIgnore.step _ hMMValid) (And.intro (hStepLog _ hMMValid).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ hMMValid))))))
  clear loc hCommute
  generalize w (M * M₁) = g at *
  have e1 : queryKey g.1 * queryKey g⁻¹.1 = 1 := (cast_integral_matrix_inv_products g).1
  have mm : ∀ A B : SquareMatrix D.n ℚ, hMem8 (A * B) = hMem8 A * hMem8 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have e3 : hMem8 (queryKey g.1) * hMem8 (queryKey g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have hUnit := IsUnit.of_mul_eq_one _ e3
  obtain ⟨mp, t1, t2, hMapEq⟩ := conjugate_torus_data (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨hIgnore.tor.1, height_bound_of_offdiag, hIgnore.tor.2.2⟩ down2 rfl rfl
  have hMapLe : 𝔱.map (queryKey g.1).mulVecLin ≤ toFamily2 D U ⊔ hScaledBound D U t := Submodule.map_le_iff_le_comap.2 fun a h => hStepLog a (hSelected h)
  rw [← PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨hom_mul (hom_mul (hw _ hg) hIgnore.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ hMapEq ▸ hIgnore.sep⟩,
    hComp10 _ ⟨t1.1.1, g1.1.2.1, realSpan_le_realSpan_iff.2 hMapLe t1.1.2.2⟩, hMapLe⟩, ⟨d, by omega, hCase7.1, j, fun π hπ e2 a hA2 i => ?_⟩,
    isAnalyticallyIrreducible_map_mulVecLin wf scaleChain hReach hChartSpec9 (hw _ hg).1 hUnit cg, forwardStep_mono st.2 (by omega) (dvd_mul_right _ _), forwardStep_mono st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := semiconj_adjoin (W := hMem8 (queryKey g.1)) (𝒜 := Algebra.adjoin ℂ {hMem8 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 e3, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := hUnit.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have hInvApply := integral_smul_mulVec (integral_complexMatrix_intMatrix g⁻¹.1) (integral_smul_mulVec (N := 1) hDetNe22 (by rwa [Nat.cast_one, one_smul]))
  have hApply := hn ▸ integral_smul_mulVec dvd_of_hat_eq_zero (integral_smul_mulVec (integral_complexMatrix_intMatrix g.1) (integral_smul_mulVec (hOneLeZ2 π₀ h0 e0) hInvApply)) i
  have hK6 : hMem8 (queryKey g.1) *ᵥ hMem8 (queryKey g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, e3, one_mulVec, mulVec_mulVec, hX]
  generalize hMem8 (queryKey g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, hMem8 (queryKey g.1) = G at hInvApply hApply hK6 sc hUnit cg lc
  have hVecEq : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (projectiveNumerator 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u hStep16.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, hSlotDegree.psi.1])
    have r : e * π * e = e * π := hUnit.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact normalize_permutation_endpoints hSlotDegree.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, hK6, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', hVal⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (isAlgebraic_of_isIntegral_mul n0 hApply)) fun l _ u lp => by
    obtain ⟨W, -, -, hProd5, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, hMEq, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (norm_natCast_eq_one_of_not_dvd4 u.toVal _) (u.ν.nonneg _)
    refine exists_scheme_bound_of_orthogonality q ((one_le_inv₀ s0).2 (norm_natCast_eq_one_of_not_dvd4 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => valuation_bound_of_integral_smul2 projectiveNumerator _ (dvd_of_hat_eq_zero i) ⟨_, hn⟩ n0)
      (fun i => valuation_bound_of_integral_smul2 projectiveNumerator _ (hOneLeZ2 π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) hProd5 a1 (valuation_bound_of_integral_smul2 projectiveNumerator _ hInvApply ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (projectiveNumerator 3).2.1 _ _ (by rw [hK6, mulVec_mulVec, hSlotDegree.psi.1]; exact hA2 i)) i
    field_simp
    exact s1
  rw [hVecEq]
  simp only [Pi.smul_apply, smul_eq_mul] at hApply hVal ⊢
  refine isIntegral_of_coprime_multiples (countable_mvPolynomial2.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul hApply using 1
    have := congrArg (Nat.cast : ℕ → ℂ) hMEq
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul hVal using 1
    push_cast
    ring
end PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
