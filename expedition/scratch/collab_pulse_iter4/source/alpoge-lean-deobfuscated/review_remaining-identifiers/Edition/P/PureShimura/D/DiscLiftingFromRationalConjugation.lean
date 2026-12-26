/- Reading edition
Shows that matrices conjugating congruence elements compatibly agree with a rational
automorphism on the projection image, then combines this with local constancy to prove the
disc lifting criterion.
-/

import P.PureShimura.G.GaloisCorrespondenceOperations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.DominatesLogIterates
open Matrix Complex Filter Topology PureShimura2.scaleFactor5.Ab
open EntrywiseAnalyticAt (domainActionMatrix)
open EntrywiseAnalyticAt.P (arithmeticAction_mem_of_terms)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
variable {D : Datum2} (K : LocalAlgebraicChart D) (H : PointCountHypotheses) {k w r : ℕ} {x y : Vec2 D.n ℝ} {T : HasBoundedDuplicationModel D} {β : IntGL D.n} {e : SquareMatrix D.n ℝ}
  {θ η : Vec2 D.n ℝ → Fin r → ℂ} {h h' : SquareMatrix D.n ℂ}

def Q (k : ℕ) (e : SquareMatrix D.n ℝ) (η θ : Vec2 D.n ℝ → Fin r → ℂ) (h : SquareMatrix D.n ℂ) (x : Vec2 D.n ℝ) : Prop :=
  ∃ T : HasBoundedDuplicationModel D, T.σ = .refl ℂ ∧ T.y = x ∧ K.IsComponentwiseRelated T k η θ ∧ T.h * e.map ofReal = h * e.map ofReal

include H K in
theorem exists_rational_auto_of_conj (cm : IsogenyImageLevelCompatibility) (hEmbedding6 : IsCompactFactorProjection D e) (s : T.σ = .refl ℂ) {Γ : Subgroup (IntGL D.n)} (i : Γ.relIndex (D.level2 3) ≠ 0)
    (p : ∀ γ ∈ Γ, γ ∈ D.level2 3 → ∃ β ∈ D.level2 3, T.h * domainActionMatrix D γ * e.map ofReal = domainActionMatrix D β * T.h * e.map ofReal) :
    ∃ a, padicGL D a ∧ ratMatrixToComplex D a * e.map ofReal = T.h * e.map ofReal ∧ realMatrix a *ᵥ T.y = T.y' := by
  obtain ⟨c, a1, a2, a3, hCSpec, -⟩ := (H.hBlockEnd D K T).2.2.2.2.2.2.1
  rw [s] at a1 hCSpec
  replace hCSpec : c.h = T.h⁻¹ := hCSpec
  have u := T.ok.2.2.1.1
  have z : ∀ γ ∈ D.level2 3, domainActionMatrix D γ * e.map ofReal = e.map ofReal * domainActionMatrix D γ := fun γ m => complexMatrix_intMatrix_eq γ ▸ expMap K H T hEmbedding6 (congruence_mem_admissible H m)
  obtain ⟨a, q, p1, p2⟩ := cm D e c Γ hEmbedding6 a1 (commute_ofReal_of_refl H hEmbedding6 a1) i fun γ m => (p γ m.1 m.2).imp fun β b => ⟨b.1, calc
    _ = T.h⁻¹ * (T.h * domainActionMatrix D γ * e.map ofReal) * T.h⁻¹ := by rw [hCSpec, mul_assoc T.h, nonsing_inv_mul_cancel_left _ _ u, z γ m.2]
    _ = _ := by rw [b.2, mul_assoc (domainActionMatrix D β), commute_ofReal_of_refl H hEmbedding6 s, ← mul_assoc (domainActionMatrix D β), mul_assoc T.h⁻¹,
      mul_nonsing_inv_cancel_right _ _ u, z β b.1, ← mul_assoc, ← hCSpec, commute_ofReal_of_refl H hEmbedding6 a1]⟩
  have q' := ((H.el D).2.1 a q).1
  have hKSpec := scaleFactor5.K.realMatrix_mul_realMatrix_inv q.1
  replace p1 : e.map ofReal * ratMatrixToComplex D a = _ := (Matrix.map_mul (f := ofRealHom)).symm.trans p1
  refine ⟨_, q', ?_, by rw [← a3, ← p2, mulVec_mulVec, mul_eq_one_comm.1 hKSpec, one_mulVec, a2]⟩
  have hMulInv : ratMatrixToComplex D a * ratMatrixToComplex D a⁻¹ = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans
    ((congrArg (·.map ofReal) hKSpec).trans (Matrix.map_one _ ofReal_zero ofReal_one))
  rw [← mul_one (T.h * _), ← hMulInv, ← mul_assoc, mul_assoc T.h, p1, hCSpec, ← mul_assoc, commute_ofReal_of_refl H hEmbedding6 s, mul_nonsing_inv_cancel_right _ _ u,
    expMap K H T hEmbedding6 q']

variable {K} (B : ExpansionTermIndex 3 k θ)
include H B
theorem patchState (s : T.σ = .refl ℂ) (j : K.IsComponentwiseRelated T k η θ) : ∀ᶠ x in 𝓝[D.X] T.y, Q K k e η θ T.h x := by
  obtain ⟨t, p⟩ := (H.hBlockEnd D K T).2.2.2.2.2.2.2.2.1 s
  filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((H.hcLe2 D K _ T.ok.2.2.1 _ T.ok.1 _ t).2.1 _
    self_mem_nhdsWithin), eventually_all.2 fun i => eventually_eventually_nhdsWithin.2 ((p _ _ _).1 (j i)).2,
    self_mem_nhdsWithin] with x a b hx
  obtain ⟨d, d1, d2, -, hDegree17, -, hDSpec⟩ := mk K H T T.ok.2.2.1 hx (a T.ok.2.2.1).1 (H.hBlockEnd D K T).1
  exact ⟨d, d1, d2, fun i => hDSpec _ _ _ (holomorphic H (B.2.2.1 i).1 (a T.ok.2.2.1).2) (b i), by rw [hDegree17]⟩
theorem shift (hEmbedding6 : IsCompactFactorProjection D e) (a : Q K k e η θ h x) (b : Q K k e η θ h' x) (p : Q K k e η θ h y) : Q K k e η θ h' y := by
  obtain ⟨c, c1, c2, hCSpec2, slotLabels⟩ := a
  obtain ⟨d, d1, d2, d3, hDegree17⟩ := b
  obtain ⟨T, t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := p
  obtain ⟨β, m, -, q, -⟩ := exists_congruence_relating_pairs H B hEmbedding6 hCSpec2 (d1.trans c1.symm) (d2.trans c2.symm) d3
  obtain ⟨u, u1, hLeMul3, -, u4, hUSpec2⟩ := post K H T (congruence_mem_admissible H m)
  exact ⟨u, u1.trans t1, hLeMul3.trans t2, fun i => (hUSpec2 _ _ _ (B.2.2.1 i).1).2 (congr_eqOn2 H (hEstimate13 i) (fun _ _ => rfl) fun x hx => by
    rw [action_realMatrix_cast, slash_eq_of_invariant H.cn (B.2.2.1 i) m hx]), by rw [u4, complexMatrix_intMatrix_eq, mul_assoc, zilber_pink_of_orthogonal_to_both, ← hDegree17, q c1, mul_assoc, slotLabels]⟩
theorem const (hEmbedding6 : IsCompactFactorProjection D e) (a : ∀ x ∈ D.X, ∃ T : HasBoundedDuplicationModel D, T.σ = .refl ℂ ∧ T.y = x ∧ K.IsComponentwiseRelated T k η θ) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    Q K k e η θ h x → Q K k e η θ h y :=
  isPreconnected_connectedComponentIn.induction₂' (fun x y => Q K k e η θ h x → Q K k e η θ h y) (fun x hx => by
    obtain ⟨T, t1, rfl, hEstimate13⟩ := a x hx
    exact (patchState H B t1 hEstimate13).mono fun y p => ⟨fun q => shift H B hEmbedding6 ⟨T, t1, rfl, hEstimate13, rfl⟩ q p,
      fun q => shift H B hEmbedding6 p q ⟨T, t1, rfl, hEstimate13, rfl⟩⟩) (fun _ _ _ _ _ _ p q => q ∘ p) hx hy

omit B in
theorem disc_lifting_criterion_holds (la : existsGoodWronskianScalar) (cm : IsogenyImageLevelCompatibility) : discLiftingCriterion := by
  intro D K k r θ B e c hEmbedding6 he hCond t
  refine ⟨fun j f m => ⟨?_, ?_⟩, fun g d q s p hGSpec => ?_⟩
  · exact (up H B hCond (fun x hx => (t x hx).2) (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  · exact (exists_conjugate_family_matching H B hCond t (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  obtain ⟨η, e1, e2⟩ := up H B hCond (fun x hx => (t x hx).2) (fun _ => dvd_rfl) fun i => taggedRank_action (K := K) H B dvd_rfl (theta_coord_isModular H B i) q
  obtain ⟨T, t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, hTSpec, both_finiteness_of_orthogonality⟩ := exists_transition_between_pairs K H q s p
  have hKTheta : K.IsComponentwiseRelated T k (fun y i => η i y) θ := fun i => (both_finiteness_of_orthogonality _ _ _ _ (hGSpec i)).2 (e1 i).2
  obtain ⟨Γ, i, hΓ⟩ := diagonal_equalizer_stable H fun i => (e1 i).1
  obtain ⟨a, hAMem, a1, a2⟩ := exists_rational_auto_of_conj K H cm hEmbedding6 t1 i fun γ m hMem => by
    obtain ⟨v, v1, v2, v3, hVSpec⟩ := const H B hEmbedding6 (fun x hx => by
      obtain ⟨c', ⟨c1, c2, -⟩, slotLabels⟩ := e2 x hx
      obtain ⟨d', d1, d2, d3⟩ := (t _ ((hZero5 H q).2 _ c'.ok.1)).1
      obtain ⟨T, t1, t2, -, -, -, both_finiteness_of_orthogonality⟩ := exists_transition_between_pairs K H q (d1.trans c1.symm) d2
      exact ⟨T, t1, t2.trans c2, fun i => (both_finiteness_of_orthogonality _ _ _ _ (d3 i)).2 (slotLabels i)⟩) T.ok.1 ((hZero5 H (congruence_mem_admissible H hMem)).2 _ T.ok.1) ⟨T, t1, rfl, hKTheta, rfl⟩
    obtain ⟨u, u1, hLeMul3, -, u4, -, hUSpec⟩ := pre K H (congruence_mem_admissible H hMem) T.ok.1 v2
    obtain ⟨β, hScaledNLeK, -, hTagCapacity, -⟩ := exists_congruence_relating_pairs H B hEmbedding6 hKTheta (u1.trans (v1.trans t1.symm)) hLeMul3 fun i =>
      congr_eqOn2 H (hUSpec _ _ _ (v3 i)) (fun x hx => by rw [action_realMatrix_cast]; exact hΓ γ m i x hx) fun _ _ => rfl
    exact ⟨β, hScaledNLeK, by rw [← hTagCapacity t1, u4, ← complexMatrix_intMatrix_eq, mul_assoc, mul_assoc, expMap K H T hEmbedding6 (congruence_mem_admissible H hMem), ← mul_assoc, ← mul_assoc, hVSpec]⟩
  have ch := (H.compact_projection_laws D e hEmbedding6).2.2.1 c he
  have l1 : K.lam T ^ k = 1 := mul_right_cancel₀ (pow_ne_zero k (H.hBlockEnd D K c).1) (by
    rw [← mul_pow, hTSpec, one_mul]
    exact la D K k r θ B _ θ (fun x hx => (t x hx).2) _ d _ c ⟨s, rfl, hGSpec⟩ ⟨rfl, rfl, hCond⟩)
  refine ⟨a, hAMem, by rw [← t2, a2, hEstimate13], by rw [← zilber_pink_of_orthogonal_to_both, mul_assoc, mul_assoc, ch, ← mul_assoc, ← mul_assoc, a1], fun j f f' J =>
    (both_finiteness_of_orthogonality _ _ _ _ J).1 ((((H.hBlockEnd D K T).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨hEstimate13 ▸ (properties_and_iff H J).2.1,
      eventually_mem_nhdsWithin.mono fun x hx => ?_⟩)⟩
  obtain ⟨hTraceBounds, hTopGram⟩ := ((H.compact_projection_laws D e hEmbedding6).2.2.2 x hx).1 _ _ a1
  rw [pow_mul, l1, one_pow, one_smul, ← slash_eq_of_admissible K H hAMem hx, weightedPullback, weightedPullback, hTraceBounds, hTopGram]

omit H B in
theorem hGlb (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hcLe2 : torsionLevelFromThreeBounds) (hBlockEnd : ConjugationDataLaws) (hCompactProjection : CompactProjectionLaws) (it : ChartAnalyticityLaws) (rk : ModularAlgebraicityLaws) (un : PolyGrowthCongruentIsUnipotent) (ignoreExtra : ContinuationAlongContractible) (shiftedVertexProduct : TraceBallsContractibleAndCovering) (el : SpecialPointStructure2)
    (la : existsGoodWronskianScalar) (cm : IsogenyImageLevelCompatibility) : discLiftingCriterion := disc_lifting_criterion_holds ⟨cn, hcLe2, hBlockEnd, hCompactProjection, it, rk, un, ignoreExtra, shiftedVertexProduct, el⟩ la cm

end PureShimura2.scaleFactor5.DominatesLogIterates
