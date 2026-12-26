/- Reading edition
Builds coordinate representations of modular data from a level three base, combines them
across product data, and combines several inputs to prove a denominator bound for rational
lattice transports.
-/

import P.PureShimura.P.PadicLevelBoundsAndTaggedLimits
import P.PureShimura.B.BoundedDuplicationPartnerBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace PureShimura2.FiniteCoords
open Siegel2 (NonzeroScalarProportional)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)

variable {D D' : Datum2} {ι ι' : Type} {Γ : Subgroup (IntGL D.n)} {Γ' : Subgroup (IntGL D'.n)} {u : Vec2 D.n ℝ → ι → ℂ} {u' : Vec2 D'.n ℝ → ι' → ℂ} {k : ℕ}
theorem representsEmbeddingCoordinates_mul_pow (c : SeparatingFamily D Γ k u) (r : ℕ) : SeparatingFamily D Γ (k + r * k) fun y (p : ι × ι) => u y p.1 * u y p.2 ^ r := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ hFinMod D from (c.hFinMod p.1).1) (pow_mem (c.hFinMod p.2).1 r), automorphy_mul (c.hFinMod p.1).2 (pow_automorphy (c.hFinMod p.2).2 r)⟩,
    fun y m z => (Function.ne_iff.1 (c.ne y m)).elim fun i a => mul_ne_zero a (pow_ne_zero r a) (congrFun z (i, i)),
    fun x m y m' ⟨s, _, e⟩ => c.sep x m y m' (proportional_of_cross_products_eq (c.ne x m) (c.ne y m') fun i j => ?_)⟩
  obtain ⟨l, a⟩ := Function.ne_iff.1 (c.ne y m')
  have o : ∀ i, u y i * u y l ^ r = s * (u x i * u x l ^ r) := fun i => congrFun e (i, l)
  exact mul_right_cancel₀ (pow_ne_zero r a) (by linear_combination u x i * o j - u x j * o i)
theorem exists_coordinate_rep_of_base {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : ∃ k, SeparatingFamily D (D.level2 3) (k + 1) θ := by
  obtain ⟨k, hKPos, f⟩ := B.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hKPos
  exact ⟨k, fun i => ⟨B.holomorphic i, mul_one (k + 1) ▸ ((f 1 fun y => θ y i).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, by simp⟩).2⟩, B.model.ne,
    fun x m y m' p => ((B.sep x m y m').1 p).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩
variable (v : Environment)
include v
theorem coordinateRep_product {E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : IsProductDatum e) {Δ} (g : IsProductSubgroup e Γ Γ' Δ) (c : SeparatingFamily D Γ k u) (c' : SeparatingFamily D' Γ' k u') :
    SeparatingFamily E Δ k (stateAt e u u') := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ hFinMod E from growth_pullback_left h v.ch (c.hFinMod p.1).1) (growth_pullback_right h v.ch (c'.hFinMod p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := exists_concat_eq e z <;>
    obtain ⟨a, b⟩ := (concat_mem_domain_iff h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [action_pair_concat, product_theta_concat_apply, domainActionMatrix, pair_map_intCast, point_map_block_diag_concat h v.ch a b]
    exact (congrArg₂ _ ((c.hFinMod p.1).2 α i x a) ((c'.hFinMod p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c'.ne y b)
    exact mul_ne_zero p q ((product_theta_concat_apply u u' (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := exists_concat_eq e z'
    obtain ⟨a', b'⟩ := (concat_mem_domain_iff h x' y').1 a'
    have o : ∀ i j, u x' i * u' y' j = s * (u x i * u' y j) := fun i j => by
      simpa only [product_theta_concat_apply, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c'.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (proportional_of_cross_products_eq (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c'.sep y b y' b' (proportional_of_cross_products_eq (c'.ne y b) (c'.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u' y i * o i₀ j - u' y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (action_pair_concat _ _ _ _).symm⟩
theorem den (hDenom7 : BoundedDenominatorProperty) {E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : IsProductDatum e) (Y : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ φ, D.Hom D' φ →
    ∀ γ ∈ E.level2 3, SpannedByBounded (E.partner (act2 γ (hJT e x (realMatrix φ *ᵥ x)))) Y → ∀ a, matrixCentralizer a ∈ D.partner x → ∃ b, (N : ℚ) • φ *ᵥ matrixCentralizer a = matrixCentralizer b := by
  obtain ⟨l, hDenom7⟩ := hDenom7 D D' E e h
  refine ⟨((Y + 2) ^ l).factorial, Nat.factorial_pos _, fun x i φ p γ o t a w => ?_⟩
  have z := (concat_mem_domain_iff h _ _).2 ⟨i, p.2 x i⟩
  rw [partner_arithmeticAction v (mem_level_one_of_isAut v.lv (isAut_unipotent_real v.lv o)) (y := hJT e x (realMatrix φ *ᵥ x)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (level_three_isProduct h v γ).1 o
  have hPartnerLeRange : E.partner (hJT e x (realMatrix φ *ᵥ x)) ≤ LinearMap.range ((concatLinear ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := partner_le_of_admissible ⟨z, by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact ⟨_, (congrArg (hJT e _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (p.1 a)).trans (mulVec_mulVec _ _ _).symm))).trans
      (ad_concat_mulVec h _ _ _ _).symm⟩, L.mem_real_span_iff_rho_add_central.2 fun ψ => ⟨_, (congrArg (hJT e _) (L.functional_comp_realMatrix_mulVec ψ φ x).symm).trans (linearMap_comp_append ψ).symm⟩⟩
  have hPairMulVec : ∀ a b, castMap2 (pair2 e α β) *ᵥ hJT e a b = hJT e (castMap2 α *ᵥ a) (castMap2 β *ᵥ b) := fun a b => by rw [castMap2, pair_map_intCast, block_diag_mulVec_concat]; rfl
  have hInvMulVecCancel : ∀ {n} (γ : IntGL n) a, castMap2 γ⁻¹ *ᵥ castMap2 γ *ᵥ a = a := fun γ a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (L.cast_integral_matrix_inv_products γ).2).trans (one_mulVec a))
  have hVerticalMemImpZero : ∀ b, prob e 0 b ∈ (E.partner (hJT e x (realMatrix φ *ᵥ x))).map (castMap2 (pair2 e α β)).mulVecLin → b = 0 := fun b ⟨w, hWidthBound, periodVector3⟩ => by
    obtain ⟨a, rfl⟩ := hPartnerLeRange hWidthBound
    obtain ⟨hSdLe, y2⟩ := (concat_inj_iff _ _ _ _).1 ((hPairMulVec a (φ *ᵥ a)).symm.trans periodVector3)
    rw [← y2, ← hInvMulVecCancel α a, hSdLe, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, hNProperty⟩ := hDenom7 _ _ t fun b w _ => hVerticalMemImpZero b w
  obtain ⟨y, hSdLe⟩ := mem_firstProjection_iff.1 (partner_le_of_admissible (admissible_firstProj h (L.admissible_minimal_subspace z)) w)
  obtain ⟨a', y2⟩ := hPartnerLeRange hSdLe
  obtain ⟨rfl, rfl⟩ : a' = matrixCentralizer a ∧ φ *ᵥ a' = y := (concat_inj_iff _ _ _ _).1 y2
  obtain ⟨f, hSpec41⟩ := hNProperty (α.1 *ᵥ a) (castMap2 β *ᵥ φ *ᵥ matrixCentralizer a) ⟨_, hSdLe, (hPairMulVec _ _).trans (congrArg (hJT e · _) (PrimeFiltrationFamily.int_cast_mulVec_rat _ a).symm)⟩
    fun b w => by simp [hVerticalMemImpZero b w, bounded_generated_field_properties]
  obtain ⟨c, r⟩ := Nat.dvd_factorial n0 n1
  refine ⟨(c : ℤ) • β⁻¹.1 *ᵥ f, ?_⟩
  rw [r, Nat.cast_mul, mul_comm, mul_smul, ← hInvMulVecCancel β (φ *ᵥ _), ← mulVec_smul, hSpec41]
  exact (congrArg _ (PrimeFiltrationFamily.int_cast_mulVec_rat _ f).symm).trans (funext fun _ => by simp [matrixCentralizer])
theorem localShiftPoint (hk : ProjectiveHeightLaws) (pc : hasSizeBound) (hProd5 : GaloisEquivThetaRatios) (ms : PartnerRowSpanBound) (hDenom7 : BoundedDenominatorProperty) {S : Scheme2} (hcLe2 : torsionLevelFromThreeBounds S) : DenominatorBoundStatement S := fun D y m s L' J j => by
  classical
  obtain ⟨E, e, h⟩ := posDef_succ_smul_sub_of_form_le D ⟨_, L', J, j⟩
  have B' := ((S.C ⟨_, L', J, j⟩).base 3 three_pos dvd_rfl).1
  obtain ⟨k, c⟩ := exists_coordinate_rep_of_base ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨k', c'⟩ := exists_coordinate_rep_of_base B'
  obtain ⟨T, t1, t2⟩ := exists_finite_coset_representatives2 ((v.finiteIndex ⟨_, L', J, j⟩).1 3 three_pos).2
  obtain ⟨r, ga⟩ := is_galois_of_algebraic_alg_closed v hProd5 (isArithmeticSubgroup_of_bounds v.lv ((v.finiteIndex E).1 3 three_pos)) (coordinateRep_product v h (level_three_isProduct h v) (representsEmbeddingCoordinates_mul_pow c k')
    ((show k' + 1 + k * (k' + 1) = k + 1 + k' * (k + 1) by ring) ▸ representsEmbeddingCoordinates_mul_pow c' k)) ms hcLe2
      (insert ((S.C D).ζ 3) (insert ((S.C ⟨_, L', J, j⟩).ζ 3) s))
  refine (den v hDenom7 h ((T.card + 2) ^ r)).imp fun N o => ⟨o.1, fun d A A' α d0 i a a' f => ?_⟩
  have z : realMatrix α *ᵥ y ∈ Datum2.X ⟨_, L', J, j⟩ := i.2.2.2 y m
  obtain ⟨γ, g, t⟩ := ga _ _ ((concat_mem_domain_iff h _ _).2 ⟨m, z⟩) ⟨T.image fun t p => (S.C D).θ 3 y p.1.1 * (S.C D).θ 3 y p.1.2 ^ k' *
    ((S.C ⟨_, L', J, j⟩).θ 3 (act2 t (realMatrix α *ᵥ y)) p.2.1 * (S.C ⟨_, L', J, j⟩).θ 3 (act2 t (realMatrix α *ᵥ y)) p.2.2 ^ k), Finset.card_image_le,
    fun σ fx => by
    obtain ⟨u, u1, hUProperty⟩ := f σ fun z w => fx z (by simp [w])
    obtain ⟨x1, hXSpec⟩ := (S.C ⟨_, L', J, j⟩).ex 3 σ three_pos dvd_rfl (fx _ (by simp))
    obtain ⟨_, w, hWidthBound, periodVector3⟩ := x1 _ z
    obtain ⟨β, hBetaCondition, hBetaBound, rfl, -⟩ := hk D ⟨_, L', J, j⟩ (correspondenceOfDatum (S.C D)) (correspondenceOfDatum (S.C ⟨_, L', J, j⟩)) σ α y y _ u w (pc _ _ _ _) i u1 hWidthBound
    obtain ⟨w', hInvWitness, hInvRelation⟩ := (S.C ⟨_, L', J, j⟩).inv _ _ _ _ hWidthBound
    obtain ⟨-, -, hUWellFormed, hUWeight, -⟩ := (S.C D).wf _ _ _ _ u1
    have hWWeight : IsCoherentSeq w := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ hWidthBound).2.2.2.1
    have hInvWWeight : IsCoherentSeq w' := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ hInvWitness).2.2.2.1
    have hDetUnit : ∀ {α : SquareMatrix D.n ℚ}, D.EquivariantBasisChanges ⟨_, L', J, j⟩ α → IsUnit α.det := fun i => isUnit_det_of_rank_eq i.1
    rw [ratCongr_iff_limMatrix_intertwines hUWeight hWWeight] at hBetaBound
    have cc := (((IsCoherentSeq.const A).mul hUWeight).mul (.const A')).mul hInvWWeight
    have q : smooth_hypersurfaces_result (fun N => A * u N * A' * w' N) = ratMatrixToAlgebra (((d ^ 2 : ℕ) : ℚ) • (α * β⁻¹)) := by
      have : smooth_hypersurfaces_result u = ratMatrixToAlgebra β⁻¹ * (smooth_hypersurfaces_result w * ratMatrixToAlgebra α) := by rw [hBetaBound, ← mul_assoc, ← ratEmbed_mul, nonsing_inv_mul _ (hDetUnit hBetaCondition), ratEmbed_one, one_mul]
      rw [limMatrix_mul, limMatrix_mul, limMatrix_mul, preservesLie_complexify, preservesLie_complexify, queryKey, queryKey, a, a', this]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [← mul_assoc (ratMatrixToAlgebra α) (ratMatrixToAlgebra α⁻¹), ← ratEmbed_mul, mul_nonsing_inv _ (hDetUnit i), ratEmbed_one, one_mul, ← limMatrix_mul,
        limMatrix_eq_of_congr fun N p => congr_one_mul_comm (hInvRelation N p), limMatrix_const_one, mul_one, ratEmbed_mul, Nat.cast_pow, sq]
    obtain ⟨Z, hZEq⟩ := exists_int_of_limMatrix_eq_rat cc q
    choose G dvd_of_hat_eq_zero using sameValueAt_trans (sameValueAt_symm ((congr_iff_limMatrix_eq cc (.const Z)).2 (q.trans (hZEq ▸ (preservesLie_complexify Z).symm)) _ (pow_pos d0 2))) (sameValueAt_mul2 hUProperty congr_refl2)
    have hGEqAlphaMulInvBeta : queryKey (of G) = α * β⁻¹ := (evaluation_eq_and_mem_of_height_bounds (pow_pos d0 2)).1 (hZEq ▸ Matrix.ext fun i l => by
      simpa using congrArg (Int.cast : ℤ → ℚ) (dvd_of_hat_eq_zero i l).symm)
    have hGMulBetaVec : realMatrix (queryKey (of G)) *ᵥ realMatrix β *ᵥ y = realMatrix α *ᵥ y := by
      rw [mulVec_mulVec, ← ratMatrixToReal_mul, hGEqAlphaMulInvBeta, nonsing_inv_mul_cancel_right _ _ (hDetUnit hBetaCondition)]
    obtain ⟨γ, g1, g2⟩ := (neat_level_three_action v.lv ⟨_, L', J, j⟩).1 (of G) (show IsLieAutomorphism L' (queryKey (of G)) from hGEqAlphaMulInvBeta ▸ ⟨((isUnit_iff_isUnit_det _).2 (hDetUnit i)).mul
      (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 (hDetUnit hBetaCondition))), fun x => by
        have := hBetaCondition.2.2.1 (β⁻¹ *ᵥ x)
        rw [mulVec_mulVec, mul_nonsing_inv _ (hDetUnit hBetaCondition), one_mulVec] at this
        rw [← mulVec_mulVec, ← mul_assoc, ← i.2.2.1, mul_assoc, mul_assoc, ← mul_nonsing_inv_cancel_right β (ad L' ℚ x) (hDetUnit hBetaCondition), ← this,
          mul_assoc β, nonsing_inv_mul_cancel_left _ _ (hDetUnit hBetaCondition)]⟩) _ (hBetaCondition.2.2.2 y m) (hGMulBetaVec.symm ▸ z)
    obtain ⟨t, hSdLe, δ, y2, hSpec41⟩ := t2 _ (inv_mem g1)
    obtain ⟨s, s0, s1⟩ := ((((S.C D).ex 3 σ three_pos dvd_rfl (fx _ (by simp))).2 _ _ _ u1 hUWellFormed)).2.2
    obtain ⟨s', s2, hThetaTransform⟩ := orthogonal_trans (hXSpec _ _ _ hWidthBound periodVector3).2.2 (orthogonal_symm ((B'.sep _ (arithmeticAction_mem_of_terms v.lv (t1 t hSdLe) z) _ (hBetaCondition.2.2.2 y m)).2 ⟨δ, y2, by
      rw [← arithmeticAction_mul_apply, ← hSpec41]
      exact (HasLocalProductExpansion.arithmetic_action_inv_apply2 γ _).symm.trans (congrArg _ ((congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) _).symm.trans (by rw [castMap2, g2]; exact hGMulBetaVec)))⟩))
    refine ⟨_, Finset.mem_image_of_mem _ hSdLe, s * s ^ k' * (s' * s' ^ k), by simp [s0, s2], funext fun p => ?_⟩
    have hThetaCoordFixed : ∀ i, (S.C D).θ 3 y i = s * σ ((S.C D).θ 3 y i) := congrFun s1
    have hThetaCoordTransform : ∀ i, (S.C ⟨_, L', J, j⟩).θ 3 (act2 t (realMatrix α *ᵥ y)) i = s' * σ ((S.C ⟨_, L', J, j⟩).θ 3 (realMatrix α *ᵥ y) i) := congrFun hThetaTransform
    simp only [product_theta_concat_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, hThetaCoordTransform]
    conv_lhs => rw [hThetaCoordFixed p.1.1, hThetaCoordFixed p.1.2]
    ring⟩
  exact o.2 y m α i.2.2 γ g t

end PureShimura2.baseMultiplicity
