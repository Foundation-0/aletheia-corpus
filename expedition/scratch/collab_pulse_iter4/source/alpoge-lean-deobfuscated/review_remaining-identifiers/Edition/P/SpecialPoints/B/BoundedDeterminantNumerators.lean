/- Reading edition
Bounds coefficients in monomial power representations and clears determinant denominators
with controlled degree and polynomial complexity before assembling the resulting
estimates.
-/

import P.SpecialPoints.B.BoundedLocalCoordinateRings

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C.LocalCoordinateBounds
open MvPolynomial hiding funext
open Matrix hiding map
open PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P Fintype
open MatrixGroup (AuxiliaryBounds AlgNumbers)
open M (SubFamily FrobeniusNorm HasBoundedModelData)
open AlgebraicHeight (permutation_expansion_mono)
open scoped Classical
variable {T : AuxiliaryBounds} {m : T.termModel} {R b N n : ℕ} {F : ℕ → ℕ} {x : T.X}

theorem embedInterval (s : FrobeniusNorm m b) (k : RingHom.ker (aeval m.z : MvPolynomial m.κ AlgNumbers →ₐ[AlgNumbers] T.R) = .span {P | productCoeff R P ∧ aeval m.z P = 0}) (l : R ≤ b)
    {u v : Fin n → T.R} (unitaryLieAlgebra : ∀ j, SubFamily m b (u j)) (hvMem7 : ∀ j, v j ∈ T.fixedPoints m.Γ) {c} (h : c ∈ m.χ) {e : ℕ} (w : m.generatorMonomial c ^ e = ∑ j, v j * u j) :
    ∃ (e : ℕ) (v : Fin n → T.R), (∀ j, SubFamily m (A 15 b) (v j)) ∧ m.generatorMonomial c ^ e = ∑ j, v j * u j := by
  choose U hNeg MatrixInvDetDerivative using unitaryLieAlgebra
  choose V UniformBoundStatement using fun j => (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval AlgNumbers m.z).le ((m.full _).1 (hvMem7 j)))
  obtain ⟨r, y, g, p⟩ := Submodule.mem_span_set'.1 (k.le (show monomial c 1 ^ e - ∑ j, V j * U j ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_pow, map_sum, map_mul, ← monomial_value_eq_aeval, UniformBoundStatement, ← MatrixInvDetDerivative, w, sub_self]))
  obtain ⟨e, z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := normSq2 (f := Sum.elim U fun i => (g i).1) (c := Sum.elim V y) (e := e) s.1 s.2.1 (by simp)
    (Sum.rec hNeg fun i => permutation_expansion_mono (g i).2.1 l) (monomial_bound_of_mem_support s h) (by
      rw [Fintype.sum_sum_type]; exact (congrArg _ p).trans (add_sub_cancel _ _))
  refine ⟨e, fun j => aeval m.z (z (.inl j)), fun j => ⟨_, hOneLeZ2 _, rfl⟩, ?_⟩
  simpa only [Fintype.sum_sum_type, map_add, map_pow, map_sum, map_mul, ← monomial_value_eq_aeval, Sum.elim_inl, Sum.elim_inr, ← MatrixInvDetDerivative, fun i => (g i).2.2,
    mul_zero, Finset.sum_const_zero, add_zero] using congrArg (aeval m.z) dvd_of_hat_eq_zero
theorem corresponds_mono {a : complementDigitSum m n} {f} (h : Corresponds R m a (SubFamily m R) f) (l : R ≤ b) : Corresponds b m a (SubFamily m b) f :=
  let ⟨e, p, Φ, q, r, t⟩ := h; ⟨e, p.trans l, Φ, q, polynomial_representation_mono r l, t⟩
theorem exists_bounded_det_numerator (s : HasBoundedModelData m b) (hNPos4 : N ≤ b) (a : complementDigitSum m n) (h : a.Support2 x) {f : SquareMatrix N T.F} (o : ∀ i j, Corresponds b m a (SubFamily m b) (f i j)) : ∃ u,
    T.extendedDegree (b * N * (T.k * (T.n + 1) + 2)) u ∧ SubFamily m (A 6 b) u ∧ T.φ f.det * T.ι (m.z (a.I 0) * m.J a.I) ^ (b * N) = T.ι u := by
  have r := subfamily_bounds_of_model_bounds s.1
  have : ∀ i j, ∃ Φ, T.extendedDegree (b * (T.k * (T.n + 1) + 2)) Φ ∧ SubFamily m (A 3 b) Φ ∧ T.ι Φ = T.ι (m.z (a.I 0) * m.J a.I) ^ b * T.φ (f i j) := fun i j => by
    obtain ⟨e, p, Φ, -, q, d, t⟩ := o i j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le p
    refine ⟨Φ * (m.z (a.I 0) * m.J a.I) ^ k, ?_, r.mul (r.le (i := 0) q) (r.pow (r.mul (j := 0) (poly_bound_generator (c := algebraMap AlgNumbers T.R) s.1.1 (a.I 0))
      (s.2 a.I)) (Setup6.standardProductBasis (Nat.le_add_left _ _))), by rw [map_mul, map_pow, ← t]; ring⟩
    convert isHomogeneous_mul d (isHomogeneous_pow (isHomogeneous_mul (m.hOneLeZ2 _) (jacobian_degree_of_supported a h)) k) using 1
    ring
  choose Φ d q t using this
  refine ⟨(of Φ).det, fun z y => ?_, r.det ((card_fin N).trans_le hNPos4) q, ?_⟩
  · simp only [AlgHom.map_det]
    rw [show (T.ev (z • y)).mapMatrix (of Φ) = z.1 ^ (b * (T.k * (T.n + 1) + 2)) • (T.ev y).mapMatrix (of Φ) from
      Matrix.ext fun i j => d i j z y, det_smul, card_fin, ← pow_mul, mul_right_comm]
  · rw [T.ι.map_det, T.φ.map_det, show T.ι.mapMatrix (of Φ) = T.ι (m.z (a.I 0) * m.J a.I) ^ b • T.φ.mapMatrix f from Matrix.ext t,
      det_smul, card_fin, ← pow_mul, mul_comm]

theorem assemble_local_coordinate_estimates (c2 : scaleFactor5.LocalChartsExist) (el : LinearGroup.SpecialPointFixingAutomorphism) (unipotentCriterion_holds : AlgebraicRelationProperty) (fs : BoundedFrameMatrixExists) (va : DiscreteValueAndLogHeightBounds) (pt : DomainPointsHaveHermitianLifts) (hMeasureExists : ChartDerivations2) (ln : BoundedLocalDataPrimes) (fr : LocalStructureStatement) (ta : SemisimpleTorsionApproximation) (hk : equivariantFrameComparison)
    (gb : existsNormalizedJetFrame) (kl : realizedFrameIdentities) (g : MonotoneWithAckermannLowerBound F) (noether_normalization2 : M.PrimeAvoidanceFiniteness F) (partitionEntropy : M.BoundedIntegralProps F) (generic_derivative_bound_of_inputs : genericDerivativeBound F) (hFirstCond : boundedPairingNumerators F) (hSum8 : boundedTransformNumerators F) : boundedFrameReductionCover (hxPolar F) := by
  intro T D o C m is R s l H ν 𝒬 E₀ R' q hScaleChain sh hPairing lR sq hFinalCondition
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := hMeasureExists D K
  obtain ⟨ψ, hPsi⟩ := ln T D o C m is K μ
  have B := hScaleChain.2.1.1.1
  have n0 := hScaleChain.2.1.1.2.1
  have hNLeR : s.N ≤ R := sh.sz.1.1
  have du := fun a x h => exists_bounded_derivative_numerator (n := s.m) (x := x) g noether_normalization2 generic_derivative_bound_of_inputs partitionEntropy hScaleChain.2.1 a h
  have l1 : F R ≤ F^[8] R := J.ground_iterate_mono_count g (a := 1) (by decide) R
  have hAIterLeIterNinetyNine : A 30 (F^[8] R) ≤ hxPolar F R := ValuationMatrixBounds.A_iterate_le_iterate (k := 99) g R
  have hAFourLeIterNinetyNine : A 4 R' ≤ hxPolar F R' := ValuationMatrixBounds.A_iterate_le_iterate (i := 0) (k := 99) g R'
  have hThreeMulRLeFR : 3 * R ≤ F R := (Setup6.up (Setup6.segmentProfile B (j := 0) (le_trans (by decide) B) le_rfl)).trans (g.le R)
  generalize F^[8] R = b at du l1 hAIterLeIterNinetyNine
  have hThreeLeR : 3 ≤ R := le_trans (by decide) B
  have hBConditions : HasBoundedModelData m b := ⟨frobenius_norm_mono2 hScaleChain.2.1.1 (by omega), fun I => polynomial_representation_mono (hScaleChain.2.1.2 I) (by omega)⟩
  have hBLeRPrime : b ≤ R' := ((Setup6.standardProductBasis le_rfl).trans hAIterLeIterNinetyNine).trans lR
  suffices ∀ x, ∃ c 𝓔, ∃ a : FrameReduction o m H 𝒬 E₀, GaussianFiltrationData o ψ a.toSubringExtensionData a.P c 𝓔 ∧ (a.E = fun y => 𝓔.map (μ.val y)) ∧ T.ev x a.u ≠ 0 ∧
      SubFamily m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, boundedChartPresentation (hxPolar F R') ρ a.P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgNumbers T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)) by
    choose c 𝓔 a a2 a3 a1 hMulLeftLe ack_iterate_bound using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨chartUnit_invariant _, a1 x⟩
    refine ⟨r, fun i => a (x i), hPsi.cm, fun i j g π p => by
      simpa only [a3] using hkReal unipotentCriterion_holds va pt hk hPsi (a2 (x i)) (a2 (x j)) g π p, fun c k => ?_, fun j => ack_iterate_bound _⟩
    obtain ⟨e, v, v1, v2⟩ := h c k
    obtain ⟨e, v, v1, v2⟩ := embedInterval (frobenius_norm_mono2 hBConditions.1 (Setup6.standardProductBasis le_rfl)) (noether_normalization2 T m R hScaleChain.2.1.1).1 (Setup6.standardProductBasis l1) (fun j => hMulLeftLe (x j)) v1 k v2
    exact ⟨e, v, fun j => polynomial_representation_mono (v1 j) ((Setup6.up Setup6.A_comp_eq_add.le).trans hAIterLeIterNinetyNine), v2⟩
  intro x
  obtain ⟨a₀, hBasePoint⟩ := ((va T).2.2 m s.m).1 (hPairing.1.trans o.can.2.symm) x
  obtain ⟨c, hc, hCSpec⟩ := hPsi.co _ a₀
  obtain ⟨L, hLCondition, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, w, β, hAuxSystem, hs, hSmallNorm, -, hw⟩ := gb T D o m K μ ψ _ a₀ c x L hPsi hc hCSpec hBasePoint hL s E₀ hPairing
  obtain ⟨τ, hTauSpec⟩ := ta D s l H ν 𝒬 E₀ sh.toTaggedSlotIndex hPairing T o m K μ ψ a₀ c x L P₀ _ hPsi hCSpec hBasePoint hL hAuxSystem hSmallNorm
  obtain ⟨hKLower, hKUpper⟩ := kl D K μ _ c _ L P₀ _ _ hSmallNorm
  choose G hOneLe11 G2 using fun u a (h : u.length ≤ 3) j => hFirstCond T D o C m is R s E₀ K μ ψ a₀ c hScaleChain hPairing hPsi ⟨x, hBasePoint⟩ hc hCSpec u a (w j) (β j) h
    ((hw j).1.trans (by decide))
  have hWeightEstimate := hSum8 T D o C m is R s E₀ K μ ψ a₀ c hScaleChain hPairing hPsi ⟨x, hBasePoint⟩ hc hCSpec l H ν 𝒬 sh w β fun i => (hw i).1
  replace hOneLe11 : ∀ u a h, ψ ∘ G u a h = c.row u a ᵥ* ((killingMatrix2 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (β i))ᵀ) := fun u a h =>
    funext fun j => (hOneLe11 u a h j).trans (by rw [blockMinGram, dotProduct_mulVec, ← vecMul_vecMul]; rfl)
  generalize (of fun i => c.row (w i) (β i)) = 𝓔 at hSmallNorm hTauSpec hKLower hOneLe11 hWeightEstimate
  obtain ⟨Z, hOneLeZ2, dvd_of_hat_eq_zero⟩ : ∃ Z : SquareMatrix s.N T.F, Z.det ∈ L ∧ 𝓔 * ((killingMatrix2 D.L μ.M)⁻¹ * 𝓔ᵀ * Z.map ψ) = 1 :=
    ⟨_, (congrArg (· ∈ L) (L.subtype.map_det (of fun i j => (P₀.c i * P₀.c j).trace))).mp (Subtype.prop _),
      by simp only [← Matrix.mul_assoc]; exact hKLower⟩
  have hCoeffEqVecMul : ∀ u a h k, (P₀.jets u a k : T.F) = (G u a h ᵥ* Z) k := fun u a h k => ψ.injective (by
    rw [ψ.map_vecMul, hOneLe11, ← realized_jet_row_eq hSmallNorm, vecMul_vecMul, vecMul_vecMul, dvd_of_hat_eq_zero, vecMul_one]; rfl)
  let f : SquareMatrix s.N T.F := of fun i => G (w i) (β i) ((hw i).1.trans (by decide))
  have hFMulZEqOne : f * Z = 1 := Matrix.ext fun i k => (hCoeffEqVecMul _ _ _ k).symm.trans (by
    rw [(hw i).2.1, Pi.single_apply, one_apply, apply_ite Subtype.val]; exact if_congr eq_comm rfl rfl)
  have hEntryBound : ∀ i j, Corresponds b m a₀ (SubFamily m b) (f i j) := fun i j => corresponds_mono (G2 _ _ _ j) l1
  clear_value f
  have fd : Z.det * f.det = 1 := by rw [mul_comm, ← det_mul, hFMulZEqOne, det_one]
  obtain ⟨u, u1, hUMiddle, hULast⟩ := exists_bounded_det_numerator hBConditions (by omega) a₀ hBasePoint hEntryBound
  replace hULast : T.φ Z.det * T.ι u = T.ι (m.z (a₀.I 0) * m.J a₀.I) ^ (b * s.N) := by rw [← hULast, ← mul_assoc, ← map_mul, fd, map_one, one_mul]
  obtain ⟨k, hRingInput, hKSpec⟩ := ((m.periodPoints2 _).1 ⟨x, rfl⟩).1
  obtain ⟨a, ρ, υ, rfl, hPointCondition, unitaryLieAlgebra, cs, hRingHomBound, r1, r2, h⟩ := ring pt hBConditions a₀ hBasePoint hRingInput (by
      rw [AuxiliaryBounds.termModel.generatorMonomial, Finsupp.prod, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i p => (map_pow _ _ _).trans_ne (pow_ne_zero _ (hKSpec i p)))
    (((hL _).1 hOneLeZ2).elim fun _ v => right_ne_zero_of_mul ((val_mul52 v (hULast.trans (map_pow _ _ _).symm)).trans_ne
      ((map_pow _ _ _).trans_ne (pow_ne_zero _ hBasePoint)))) u1 (Setup6.segmentProfile hBConditions.1.1 (j := 0) le_rfl (hNLeR.trans (by omega : R ≤ b))) hUMiddle (hAIterLeIterNinetyNine.trans lR)
    (by simp; omega) sq (fun z p => hFinalCondition z (AlgebraicHeight.alg_bound_mono p hAIterLeIterNinetyNine)) (du a₀ x hBasePoint)
  obtain ⟨e1, e2, hPairingBound, hProjection⟩ := h _ rfl
  have hNPos4 : card (Fin s.N) ≤ b := by simp; omega
  have S := evaluated_polynomial_bound_system (c := algebraicToField T) (ρ := υ) hBConditions.1.1 (by simp; omega)
  have sZ : ∀ i j, polyQbar b (algebraicToField T) υ 13 (Z i j) := fun i j => by
    rw [show Z = Z.det • f.adjugate by
      rw [← mul_one f.adjugate, ← hFMulZEqOne, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, fd, one_smul]]
    exact S.mul (S.le (hProjection _ hULast)) (S.adjoin_eq_ev hNPos4 (fun i j => hPairingBound _ (hEntryBound i j)) i j)
  have hShortCoeffPoly : ∀ u a, u.length ≤ 3 → ∀ k, polyQbar b (algebraicToField T) υ 15 (P₀.jets u a k) := fun u a h k =>
    (hCoeffEqVecMul u a h k).symm ▸ S.ofReal_dotProduct hNPos4 (fun j => S.le (hPairingBound _ (corresponds_mono (G2 u a h j) l1))) fun j => sZ j k
  obtain ⟨hSystemConclusion, sc⟩ := christoffel_structure_level_bounds (S.comap2 L.subtype) (by omega) (a.hn.trans_le hBConditions.1.2.2.2.1) hAuxSystem (fun i j y p t =>
    (congrArg (polyQbar b _ υ _) ((hs i).2 y)).mpr ((e2 i).2.2 j _ (by omega) t)) hShortCoeffPoly
    (fun b p q => Subtype.ext (ψ.injective (hKUpper b p q))) fun i => ⟨_, _, (hw i).1, (hw i).2.1⟩
  have sτ : ∀ Q ∈ 𝒬, (τ Q).totalDegree ≤ R ∧ ∀ e, polyQbar b (algebraicToField T) υ 24 ((τ Q).coeff e) := fun Q p => by
    obtain ⟨W, v⟩ := (mem_range_map_iff_coeffs_subset (f := ψ)).2 fun y t =>
      let ⟨e, _, t⟩ := mem_coeffs_iff.1 t; let ⟨y, _, z⟩ := hWeightEstimate Q p e; ⟨y, z.trans t.symm⟩
    have d : W.totalDegree ≤ R := ((Finset.sup_mono ((support_map_of_injective W ψ.injective).ge.trans_eq (congrArg _ v))).trans
      (total_degree_linear_substitution_le2 _ _ Q)).trans (sh.sz.2.2.2.2 Q p).1
    have t : map L.subtype (τ Q) = hbStep (.id _) Z W := map_injective ψ ψ.injective (by
      rw [MvPolynomial.map_map, map_substPoly, RingHom.comp_id, ← substPoly_map_id ψ, v, ← substPoly_mul, Matrix.mul_assoc (E₀.map _), Matrix.mul_assoc (E₀.map _), substPoly_mul,
        ← hTauSpec Q p, ← substPoly_mul, dvd_of_hat_eq_zero, substPoly_one])
    refine ⟨((Finset.sup_mono ((support_map_of_injective _ L.subtype_injective).ge.trans_eq (congrArg _ t))).trans (total_degree_linear_substitution_le2 _ _ W)).trans d,
      fun e => (congrArg (polyQbar b _ υ _) ((coeff_map L.subtype _ e).symm.trans (congrArg (·.coeff e) t))).mpr (linear_substitution_coeff_bound hBConditions.1.1 (by simp; omega)
        (d.trans (by omega)) (fun e => ?_) sZ e)⟩
    obtain ⟨y, hYCondition, y2⟩ := hWeightEstimate Q p e
    rw [ψ.injective ((coeff_map ψ W e).symm.trans ((congrArg (·.coeff e) v).trans y2.symm))]
    exact S.le (hPairingBound _ (corresponds_mono hYCondition l1))
  have st : ∀ i, polyQbar b (algebraicToField T) υ 30 (P₀.t i) := fun i => (hs i).1.symm ▸ S.le (e2 i).1
  have hHPoly : ∀ i, polyQbar b (algebraicToField T) υ 30 (P₀.h i) := fun i => (S.comap2 L.subtype).mem_of_eq_zero_or_one_or_neg_one ((hw i).2.2.imp_right .inr)
  obtain ⟨pointData, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x hPointCondition).choose_spec.2 ⟨f, p⟩⟩
  have mem : ∀ {y : L}, polyQbar b (algebraicToField T) υ 30 y → y ∈ (Subring.inclusion le).range := fun p => ⟨⟨_, (e1 _ p).1⟩, rfl⟩
  obtain ⟨P, ok, up⟩ := exists_descended_chart (P := { P₀ with τ := τ }) ⟨hAuxSystem.1, hAuxSystem.2, hAuxSystem.3, hAuxSystem.4, hAuxSystem.5, hAuxSystem.6, hAuxSystem.7⟩ 𝒬 (Subring.inclusion_injective le)
    (fun i => ⟨mem (st i), fun j => ⟨mem (S.le (hShortCoeffPoly [] i (by simp) j)), fun k => mem (S.le (hSystemConclusion i j k))⟩⟩)
    (fun i => ⟨mem (hHPoly i), fun j k => mem (S.le (sc i j k))⟩) (fun Q p e => mem (S.le ((sτ Q p).2 e)))
    (fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩) fun i => ⟨_, _, (hw i).2.1⟩
  have dt : GaussianFiltrationData o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, hCSpec,
    (realLift_comp (φ := ψ.comp L.subtype) up ⟨hSmallNorm.1, hSmallNorm.2⟩ :)⟩
  have hTauCondition : EquationsCompatible P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← hTauSpec Q q, show τ Q = _ from up.2.2.2.1 Q q, ← substPoly_map_id (ψ.comp L.subtype), MvPolynomial.map_map, substPoly_map_id]; rfl
  have hPolyImpliesBound : ∀ {y : a.A} {y' : T.F}, polyQbar b (algebraicToField T) υ 30 y' → y' = y → SubmoduleReindexing (hxPolar F R') ρ y := fun p t =>
    (e1 _ (t ▸ p)).2.imp fun _ v => ⟨⟨v.1.1.trans hAFourLeIterNinetyNine, fun e => (v.1.2 e).trans (Nat.cast_le.2 hAFourLeIterNinetyNine)⟩, v.2⟩
  obtain ⟨p1, p2, hPairingCondition, hProjectionCondition, hFinalCondition2⟩ := up
  exact ⟨c, 𝓔, exists_frame_reduction el unipotentCriterion_holds fs va pt fr hk hPsi sh.toTaggedSlotIndex hPairing dt hTauCondition hPointCondition (fun a P => T.ev x a.u ≠ 0 ∧ SubFamily m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧
    ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, boundedChartPresentation (hxPolar F R') ρ P 𝒬 ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgNumbers T.R (q i))) ∧
      ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ⟨hPointCondition, unitaryLieAlgebra, cs, ρ, ⟨⟨hRingHomBound.1.trans hAFourLeIterNinetyNine, hRingHomBound.2.1, fun w y w' y' t =>
      hRingHomBound.2.2 w y w' y' fun P Q p r => t P Q (permutation_expansion_mono p hAFourLeIterNinetyNine) (permutation_expansion_mono r hAFourLeIterNinetyNine)⟩, fun i => ⟨hPolyImpliesBound (st i) (congrArg Subtype.val (hFinalCondition2 i).1),
      fun t => hPolyImpliesBound (S.le ((e2 i).2.1 t)) ((dt.isUnit_of_commutesWithCalc i).2 _).symm, fun j => ⟨hPolyImpliesBound (S.le (hShortCoeffPoly [] i (by simp) j)) (congrArg (fun M => (M i j).1) p2),
      fun k => hPolyImpliesBound (S.le (hSystemConclusion i j k)) (congrArg (fun M => (M j k).1) (hFinalCondition2 i).2.1)⟩⟩, fun i => ⟨hPolyImpliesBound (hHPoly i) (congrArg (fun M => (M i).1) p1),
      fun j k => hPolyImpliesBound (S.le (sc i j k)) (congrArg (fun M => (M j k).1) (hPairingCondition i))⟩, fun Q p => ⟨((Finset.sup_mono ((support_map_of_injective _
        (Subring.inclusion_injective le)).ge.trans_eq (congrArg _ (hProjectionCondition Q p).symm))).trans (sτ Q p).1).trans ((Setup6.standardProductBasis (by omega)).trans hAFourLeIterNinetyNine),
      fun e => hPolyImpliesBound (S.le ((sτ Q p).2 e)) (congrArg Subtype.val ((congrArg (·.coeff e) (hProjectionCondition Q p)).trans (coeff_map _ _ e)))⟩⟩, r1, r2⟩⟩

end PureShimuraBounds2.C.LocalCoordinateBounds
