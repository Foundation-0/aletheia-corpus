/- Reading edition
Develops Frobenius twists of matrices, their behavior under ring maps, and lifts through
Laurent series reductions. Packages these into the lifting-step property, derived from
many auxiliary hypotheses.
-/

import P.PureShimura.P.PowerSeriesCongruenceLiftAssembly
import P.PureShimura.E.EtaleLiftingAcrossAdicQuotients

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits
open Lie (isAutomorphismMatrix)
open Transfer4 (WeightedLieData)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
open PowerSeries (C X constantCoeff)
variable {p n l N : ℕ} {R S A B O T k : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing O] [CommRing T] [Field k]
  {H : WeightedLieData n l} {μ : Fin l → ℤ} {φ : A →+* A} {G G' Γ g : SquareMatrix n A}

theorem exists_factor_through_injective {i : A →+* B} (h : Function.Injective i) (x : R →+* B) (u : ∀ r, x r ∈ i.range) : ∃ x' : R →+* A, i.comp x' = x :=
  let ε := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ q => h (congrArg Subtype.val q), i.rangeRestrict_surjective⟩
  ⟨ε.symm.toRingHom.comp (x.codRestrict _ u), RingHom.ext fun r => congrArg Subtype.val (ε.apply_symm_apply ⟨x r, u r⟩)⟩
theorem comp_pow_semiconj {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) (N : ℕ) : z.comp (φ ^ N) = (ψ ^ N : B →+* B).comp z := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, ← RingHom.comp_assoc, ih, RingHom.comp_assoc, e]; rfl
theorem frobTwist_map {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) : (frobTwist φ G Γ N).map z = frobTwist ψ (G.map z) (Γ.map z) N := by
  rw [frobTwist, Matrix.map_mul]
  refine congrArg₂ _ (congrArg (fun f : A →+* B => Γ.map f) (comp_pow_semiconj e N)) (N.rec (Matrix.map_one _ (map_zero z) (map_one z)) fun N ih => ?_)
  rw [iterate_shifted_ack_le, iterate_shifted_ack_le, Matrix.map_mul, ← ih]
  exact congrArg (fun f : A →+* B => (iterate_shifted_ack_le φ G N).map f * G.map z) e
theorem frobTwist_mul_commuting (h : Intertwining2 φ G G' g) : frobTwist φ G (Γ * g) N = frobTwist φ G' Γ N * g := by
  rw [frobTwist, frobTwist, Matrix.map_mul, mul_assoc, mul_assoc]
  refine congrArg _ (N.rec ((mul_one _).trans (one_mul g).symm) fun N ih => ?_)
  rw [iterate_shifted_ack_le, iterate_shifted_ack_le, mul_assoc, h, ← mul_assoc _ (g.map φ), ← Matrix.map_mul, ← ih, Matrix.map_mul, mul_assoc,
    show φ ^ N.succ = φ.comp (φ ^ N) from pow_succ' φ N]
  rfl
theorem mem_upper_of_map_eq (d : TriBits.TaggedIndex H μ A) {f : A →+* B} (i : Function.Injective f) {g : SquareMatrix n B} (a : isAutomorphismMatrix H.L g) (e : Γ.map f = (p : B) ^ N • g) :
    Upper p H ⊤ N Γ := by
  refine ⟨fun x => Matrix.map_injective i ?_, ⟨(killingMatrix2 H.L A)⁻¹ * (Γᵀ * killingMatrix2 H.L A), Matrix.map_injective i ?_⟩, fun _ _ _ => trivial⟩
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, ← ad_map_ringHom, ← map_mulVec_comp3, e, smul_mulVec, L.ad_smul, smul_mul_assoc,
      mul_smul_comm, a.2, map_pow, map_natCast]
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, inv_map d.k, transpose_map, e, killingMatrix_map2, transpose_smul, smul_mul_assoc,
      mul_smul_comm, transpose_killing_eq_killing_inv (diagEntryForm a), nonsing_inv_mul_cancel_left _ _ (d.map f).k, mul_nonsing_inv _ (isUnit_det2 a.1), smul_smul,
      Matrix.map_one _ (map_zero f) (map_one f), map_pow, map_natCast, two_mul, pow_add, map_mul f]
theorem gateInput_map (h : HasIndexFactorization p H μ ⊤ G) (f : A →+* B) : HasIndexFactorization p H μ ⊤ (G.map f) :=
  let ⟨g, a, e⟩ := h
  ⟨g.map f, map_ringHom2 a f, by rw [e, Matrix.map_mul, pScaling_map]⟩
theorem powerSeries_to_laurent_injective : Function.Injective (hOrderAux k) := IsFractionRing.injective _ _
theorem integral_mem_powerSeries_range {f : R →+* LaurentSeries k} (h : ∀ r, f r ∈ (hOrderAux k).range) {v} (u : f.IsIntegralElem v) : v ∈ (hOrderAux k).range := by
  obtain ⟨g, rfl⟩ := exists_factor_through_injective powerSeries_to_laurent_injective f h
  exact IsIntegrallyClosed.isIntegral_iff.1 u.of_comp
theorem lieCenter {f : PowerSeries k →+* PowerSeries k} (h : ∀ c, f (C c) = C c) (s) : constantCoeff (f s) = constantCoeff s := by
  have : constantCoeff (f X) = 0 := by_contra fun u => ((PowerSeries.isUnit_iff_constantCoeff.2
    (show IsUnit (constantCoeff (X - C (constantCoeff (f X)))) by simpa using u)).map (constantCoeff.comp f)).ne_zero (by simp [h])
  rw [s.eq_X_mul_shift_add_const]
  simp [h, this]
theorem exists_laurent_lift (la : LaurentSeriesExtensionTrivial) [IsAlgClosed k] {φ ψ} {i : O →+* S} (u : IsFrobeniusLiftExtension p φ ψ i) {ρ : O →+* LaurentSeries k} (s : Function.Surjective ρ)
    (z : RingHom.ker ρ = pIdeal p O) : ∃ (ρ' : S →+* LaurentSeries k) (f : LaurentSeries k →+* LaurentSeries k), Function.Surjective ρ' ∧
      RingHom.ker ρ' = pIdeal p S ∧ ρ'.comp i = f.comp ρ ∧ (∀ c, f (hOrderAux k (C c)) = hOrderAux k (C c)) ∧
        ∀ v, v ∈ (hOrderAux k).range ↔ (f.comp (hOrderAux k)).IsIntegralElem v := by
  obtain ⟨-, m, -, -, f, f1, f2⟩ := u
  let ε := (Ideal.quotEquivOfEq z.symm).trans (ρ.quotientKerEquivOfSurjective s)
  let := Ideal.Quotient.field (pIdeal p S)
  let := (f.comp ε.symm.toRingHom).toAlgebra
  have : Algebra.Etale (LaurentSeries k) (S ⧸ pIdeal p S) := RingHom.Etale.stableUnderComposition _ f (.of_bijective ε.symm.bijective) f1
  have := Algebra.FormallyUnramified.finite_of_free (LaurentSeries k) (S ⧸ pIdeal p S)
  have := Algebra.FormallyUnramified.isSeparable (LaurentSeries k) (S ⧸ pIdeal p S)
  obtain ⟨r, r1, r2⟩ := la k (S ⧸ pIdeal p S)
  refine ⟨r.toRingHom.comp (mk _), r.toRingHom.comp (algebraMap _ _), r.surjective.comp mk_surjective,
    (RingHom.ker_comp_of_injective _ r.injective).trans Ideal.mk_ker, RingHom.ext fun a => congrArg r
      ((DFunLike.congr_fun f2 a).symm.trans (congrArg f (ε.symm_apply_apply (mk _ a)).symm)), r1, fun v => ?_⟩
  obtain ⟨v, rfl⟩ := r.surjective v
  exact (r2 v).trans (RingHom.IsIntegralElem.map_iff (g := r.toRingHom) r.injective).symm
theorem center2 (la : LaurentSeriesExtensionTrivial) [IsAlgClosed k] {ψ χ} {i : O →+* S} {γ γ' : S →+* T} (u : IsFrobeniusLiftExtension p ψ χ γ) (e : γ.comp i = γ'.comp i)
    {ρ : O →+* LaurentSeries k} {ρ' : S →+* LaurentSeries k} {f : LaurentSeries k →+* LaurentSeries k} (s : Function.Surjective ρ)
    (s' : Function.Surjective ρ') (z : RingHom.ker ρ' = pIdeal p S) (c : ρ'.comp i = f.comp ρ) (c1 : ∀ c, f (hOrderAux k (C c)) = hOrderAux k (C c))
    (c2 : ∀ v, v ∈ (hOrderAux k).range ↔ (f.comp (hOrderAux k)).IsIntegralElem v) {x : R →+* S} (h : FixesLowVectors ρ' x) {a b : Fin n → R}
    (q : (p : R) ∣ ∑ l, a l * b l - 1) : IsUnit (∑ l, γ (x (a l)) * γ' (x (b l))) := by
  obtain ⟨τ, g, -, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both⟩ := exists_laurent_lift la u s' z
  obtain ⟨g', hG⟩ := PureShimura2.LatticeModel.EtaleLifting.branchSelector ρ' s' (τ.comp γ') fun r v => t2.ge (PureShimura2.IsPrimrecBoundedIndex.span_le_comap γ' (z.le v))
  have hComp : g'.comp f = g.comp f := (RingHom.cancel_right s).1 (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← c, ← RingHom.comp_assoc _ _ g, ← hEstimate13, RingHom.comp_assoc, e]
    exact RingHom.ext fun r => hG _)
  obtain ⟨y, hy⟩ := exists_factor_through_injective powerSeries_to_laurent_injective (ρ'.comp x) h
  obtain ⟨m, hm⟩ := exists_factor_through_injective powerSeries_to_laurent_injective (g.comp (hOrderAux k)) fun r => (all_statements_of_orthogonal_to_both _).2 (RingHom.isIntegralElem_map _)
  obtain ⟨m', hm'⟩ := exists_factor_through_injective powerSeries_to_laurent_injective (g'.comp (hOrderAux k)) fun r => integral_mem_powerSeries_range (f := g'.comp (f.comp (hOrderAux k))) (fun r => by
    obtain ⟨v, w⟩ := (c2 _).2 (RingHom.isIntegralElem_map (x := r) _)
    exact ⟨m v, (DFunLike.congr_fun hm v).trans ((congrArg g w).trans (DFunLike.congr_fun hComp _).symm)⟩) (((c2 _).1 ⟨r, rfl⟩).map g')
  have a1 := lieCenter fun c => powerSeries_to_laurent_injective ((DFunLike.congr_fun hm (C c)).trans (zilber_pink_of_orthogonal_to_both c))
  have a2 := lieCenter fun c => powerSeries_to_laurent_injective ((DFunLike.congr_fun hm' (C c)).trans ((congrArg g' (c1 c).symm).trans
    ((DFunLike.congr_fun hComp _).trans ((congrArg g (c1 c)).trans (zilber_pink_of_orthogonal_to_both c)))))
  have hTauGamma : ∀ r, τ (γ (x r)) = hOrderAux k (m (y r)) := fun r => (DFunLike.congr_fun hEstimate13 _).trans
    ((congrArg g (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm _).symm)
  have hTauGammaPrime : ∀ r, τ (γ' (x r)) = hOrderAux k (m' (y r)) := fun r => (hG _).symm.trans
    ((congrArg g' (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm' _).symm)
  have hConst := congrArg constantCoeff (powerSeries_to_laurent_injective ((DFunLike.congr_fun hy _).trans ((z.ge (mem_span_singleton.2 (p_dvd_map_of_p_dvd x q))).trans (map_zero _).symm)))
  refine isUnit_of_not_p_dvd u.1 u.2.1 fun d => ?_
  have := RingHom.mem_ker.1 (t2.ge (mem_span_singleton.2 d))
  simp only [map_sum τ, map_mul τ, hTauGamma, hTauGammaPrime, ← map_mul, ← map_sum, map_eq_zero_iff _ powerSeries_to_laurent_injective] at this
  replace this := congrArg constantCoeff this
  simp only [map_sum, map_mul, map_sub, map_one, map_zero, a1, a2] at this hConst
  rw [this, zero_sub, neg_eq_zero] at hConst
  exact one_ne_zero hConst

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p}
theorem charZero_fractionRing (w : boundedFiberWitnesses) (h : TorsionApproximation p O) (m : (pIdeal p O).IsMaximal) (j : e.W →+* O) [IsDomain O] : CharZero (FractionRing O) :=
  charZero_of_injective_ringHom (f := (algebraMap O _).comp j) ((IsFractionRing.injective O _).comp
    (injective_of_saturated_of_regular (saturated_of_maximal_pIdeal (exists_rat_point_near w e.toLoc).2.2.1 m.ne_top j) (exists_rat_point_near w e.toLoc).2.1 h.1))
def LiftStepProperty : Prop := forAllLargePrimeData fun {D _ p _} e _ => ForAllLevels e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k)
  N x G G' Γ₀, Function.Surjective ρ → ρ p = 0 → pairConsistencyIndicator e a j x → FixesLowVectors ρ x → IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) →
    HasIndexFactorization p e.H e.μ ⊤ G' → IsUnit (weightOneMinor e.H e.μ G') → neatCompatibleMonoid e N Γ₀ → Intertwining2 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ levelCongruenceSet D p 3, ∃ x' g G₂, FixesLowVectors ρ x' ∧
      isAutomorphismMatrix e.H.L g ∧ exponentialTransportMatrix e N a a' κ j x x' (g * frobTwist φ G Γ₀ N) ∧ IsLiftedFrobeniusMatrix e a' φ x' G₂ ∧ Intertwining2 φ (G'.map (φ ^ N : O →+* O)) G₂ g
theorem exists_lift9 (w : boundedFiberWitnesses) (auxInput5 : ChartDerivationBasis) (un : FrobeniusLiftStatement2) (la : LaurentSeriesExtensionTrivial) (fb : factorization3) (cm : GaugeTransportCompatibility) (lw : FrobeniusNormalFormBounds) (lt : FrobHodgeFrameDivisibility) (selectByKeyOrder : PairIterationProperties) (complexMatrixEmbedding : frobeniusLiftsExist) (hLt2 : GroupElementsPreserveBracket) (hOrderAux : congruenceBaseChangeInvariance)
    (hRegularity6 : FrobeniusLiftChartExists) (hFlatRep : GramDeterminantAndGenerationBounds) (ch : ChartExtensionStatement) (coordForm : QuasiperiodicLiftProperties) (mul_inv_and_inv_mul_of_isUnit : HyperbolicityFromHeightBounds) (sp : TorsionReductionRigidity) : LiftStepProperty :=
  forAllLargePrime_bind (toE (toP fb)) <| forAllLargePrime_bind (toE (toP cm)) <| forAllLargePrime_bind (toE (toP lw)) <| forAllLargePrime_bind (toE lt) <| forAllLargePrime_bind (toE (toP selectByKeyOrder)) <| forAllLargePrime_bind gauge_relation_of_padic_complete <| forAllLargePrime_bind complexMatrixEmbedding <| forAllLargePrime_bind hLt2 <|
    forAllLargePrime_bind hOrderAux <| forAllLargePrime_bind hRegularity6 <| forAllLargePrime_bind hFlatRep <| forAllLargePrime_bind ch <| forAllLargePrime_bind coordForm <| forAllLargePrime_bind mul_inv_and_inv_mul_of_isUnit <| forAllLargePrime_bind sp <| of_forall_large_prime fun D 𝒞 p _ e _ h3 _ sp _ mul_inv_and_inv_mul_of_isUnit _ coordForm _ ch _ hFlatRep _ hRegularity6 _ hOrderAux _ hLt2 _ complexMatrixEmbedding
      _ hRelation3 _ selectByKeyOrder _ lt _ lw _ cm _ fb M hMPos11 a m O _ j φ o k _ _ ρ N x G G' Γ s z P pairing2 ⟨aLift, la', F⟩ h wn h' inner_frame_apply_eq_matrix_sum c => by
  have o' := liftData_id_of_local o
  have up : ∀ (T : Type) [CommRing T] ψ (i : O →+* T) (g : SquareMatrix _ T), IsFrobeniusLiftExtension p φ ψ i → isAutomorphismMatrix e.H.L g → Upper p e.H ⊤ N (Γ.map i * g) := fun T _ ψ i g u q => by
    have := hermitianDomain2 u.1 u.2.1
    have := charZero_fractionRing w u.1 u.2.1 (i.comp j)
    obtain ⟨r, r1, r2⟩ := inner_frame_apply_eq_matrix_sum (FractionRing T) ((algebraMap T _).comp i)
    exact mem_upper_of_map_eq (hRelation3 T u.1) (IsFractionRing.injective T _) (bounded_mul4 (diagEntryForm (hLt2 _ (fun n c => map_natCast (algebraMap T (FractionRing T)) n ▸
      (isUnit_natCast_of_coprime2 u.1.2 c).map _) _ r r1)) (map_ringHom2 (diagEntryForm q) _)).1 (by rw [Matrix.map_mul, ← smul_mul_assoc, ← r2]; rfl)
  obtain ⟨J, φ₀, I, T₀, _, hT0Prop, i₀, z₀, l₀, nb, u₀, e1, e2⟩ := hRegularity6 M hMPos11 a m O j φ x G (4 * N + 1) o' P ⟨aLift, la', F⟩ h
  replace F := ((complexMatrixEmbedding _ a m).2 _ la').2 _ l₀ O φ x G o.1 o.2.1 F
  have ok := ((complexMatrixEmbedding _ a m).2 _ l₀).1
  obtain ⟨⟨hFrBase, -⟩, -, hFrMid, G₀, g1, g2⟩ := I.fr
  obtain ⟨⟨G₁, hComp2, -⟩, hG1Rest⟩ := fb _ _ _ I.ok.1 T₀ hT0Prop z₀ u₀.1 u₀.2.2.1
  have c1 := cm _ _ _ I.ok.1 T₀ _ _ _ _ _ _ _ ok (fun i => gaugeRelation_symm_of_isUnit hFrBase.1 (hFrMid _)) g1 (symm13 hFrBase.1 g2) hT0Prop z₀ _ _ u₀.1 u₀.2.2.1 hComp2
    (e1 ▸ uniformization_map F u₀.2.2.2.1.symm)
  obtain ⟨⟨Z, u, hBoundedPredsDef, hExistsScalars, hEvalAdEqNeg, rfl⟩, -⟩ := lw _ _ _ ok e.W rfl e.frobeniusOnValuationRing J (exists_rat_point_near w _) (w.2 p e.toLoc).2.2.2.1 _ I T₀ hT0Prop z₀ G₁ u₀.1 u₀.2.2.1 hComp2
  obtain ⟨n, ln, g₀, a₀, q⟩ := lt T₀ (z₀.comp J.j) hT0Prop N Z u _ _ u₀.self hBoundedPredsDef hExistsScalars hEvalAdEqNeg ((weightMinor_map i₀).symm ▸ h'.map i₀)
    ⟨⟨(hG1Rest _ hComp2).1, gateInput_map wn i₀⟩, up T₀ hT0Prop i₀ _ u₀ (map_ringHom2 (nonsing_inv (diagEntryForm hFrBase)) z₀).1, trans9 c1 (commutesWithCalc_map2 c u₀.2.2.2.1.symm)⟩
  rw [frobTwist_mul_commuting c1, ← frobTwist_map u₀.2.2.2.1.symm, inv_map (isUnit_det2 hFrBase.1)] at q
  have := u₀.2.1.isPrime
  obtain ⟨a₁, κ, V₁, π₁, y₁, g₁, S₁, Q, r1, r2⟩ := hFlatRep N M hMPos11 a m J φ₀ I l₀ nb n ln ((pIdeal p T₀).comap z₀) inferInstance
    (PureShimura2.IsPrimrecBoundedIndex.span_le_comap z₀ (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, z₁, u₁, hu1Spec, -⟩ := un.1 p _ _ T₀ π₁ fact_prime V₁.pad ((auxInput5 p _ _ J (exists_rat_point_near w _)).1 _ _ S₁.2.2.1) hT0Prop z₀ Q u₀.self r1 r2
  have u' := u₀.comp u₁
  obtain ⟨ρ', f, t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both⟩ := exists_laurent_lift la u' s (o.2.2.2.eq_of_le (RingHom.ker_ne_top ρ) ((Ideal.span_singleton_le_iff_mem _).2 z)).symm
  have hCompEq : z₁.comp (π₁.comp I.x) = (i.comp i₀).comp x := by rw [← RingHom.comp_assoc, hu1Spec, RingHom.comp_assoc, ← e1]; rfl
  obtain ⟨V, v, b, π, y, g, -, ⟨minActivityWeight, hmAux, hm, hAlgebraicCoord, S⟩, rfl, hYAux⟩ := ch N _ M hMPos11 a m J φ₀ I l₀ nb n a₁ κ V₁ π₁ y₁ g₁ S₁ T k ρ' z₁ u₁.1 t1 t2 fun r => by
    obtain ⟨d, hd⟩ := pairing2 r
    rw [hCompEq, show ρ' ((i.comp i₀).comp x r) = f _ from (DFunLike.congr_fun hEstimate13 (x r)).trans (congrArg f hd.symm)]
    exact (all_statements_of_orthogonal_to_both _).2 (RingHom.isIntegralElem_map (f.comp (FrobeniusChartsAndTransfer.hOrderAux k)))
  obtain ⟨f1, -, hFSpec, -⟩ := coordForm M hMPos11 a m b minActivityWeight N κ V _ _ _ S
  have hCompJEq : v.comp V.j = (i.comp i₀).comp j := by rw [← hm.comp_j_eq, ← RingHom.comp_assoc π₁, hu1Spec, RingHom.comp_assoc, ← e2]; rfl
  have a2 := bounded_mul4 (map_ringHom2 (diagEntryForm hAlgebraicCoord) v) (nonsing_inv (map_ringHom2 (diagEntryForm a₀) i))
  have hMapEq : (g * n.map V.j * I.e.map (π.comp π₁)).map v = g.map v * (g₀.map i)⁻¹ * (frobTwist φ G Γ N).map (i.comp i₀) := by
    rw [map_gauge_product_comp, ← hm.comp_j_eq, ← RingHom.comp_assoc π₁, hu1Spec, show Matrix.map _ (i.comp i₀) = ((frobTwist φ G Γ N).map i₀).map i from rfl,
      ← nonsing_inv_mul_cancel_right _ (Matrix.map _ i₀) (bounded_det2 (map_ringHom2 (diagEntryForm hFrBase) z₀)), q, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (bounded_det2 (map_ringHom2 (diagEntryForm a₀) i))]
    rfl
  have P₁ := ((hOrderAux _ N a m b minActivityWeight κ _ _ _ _ _).2 f1).1 T v
  replace hFSpec := hFSpec T ψ v
  rw [hMapEq, show v.comp ((π.comp π₁).comp I.x) = _ from hCompEq] at P₁ hFSpec
  rw [hCompJEq] at P₁
  generalize g.map v * (g₀.map i)⁻¹ = g' at a2 P₁ hFSpec
  generalize v.comp y = y' at P₁ hFSpec hYAux
  generalize i.comp i₀ = ι at u' hEstimate13 P₁ hFSpec
  have hBaseFact := injective_of_saturated_of_regular (o'.hom_isSaturated u') o.1 u'.1.1
  have key : ∀ (T' : Type) [CommRing T'] χ (γ γ' : T →+* T'), IsFrobeniusLiftExtension p ψ χ γ → γ.comp ι = γ'.comp ι →
      γ.comp y' = γ'.comp y' ∧ g'.map γ = g'.map γ' := fun T' _ χ γ γ' d d' => by
    have d₁ := u'.comp d
    have A := ((hOrderAux _ N a m b minActivityWeight κ _ _ _ _ _).2 P₁).1 T' γ'
    have A₀ := ((hOrderAux _ N a m b minActivityWeight κ _ _ _ _ _).2 P₁).1 T' γ
    rw [Matrix.map_mul] at A₀
    have hMapAux := bounded_det2 (map_ringHom2 a2 γ)
    rw [← RingHom.comp_assoc j, ← RingHom.comp_assoc x, Matrix.map_mul, show (Matrix.map _ ι).map γ' = (frobTwist φ G Γ N).map (γ'.comp ι) from rfl,
      ← d', ← nonsing_inv_mul_cancel_right _ (g'.map γ') hMapAux, mul_assoc] at A
    obtain ⟨_, r, r', d2, d3⟩ := (sp M hMPos11 b minActivityWeight T' ((γ.comp ι).comp j) d.1 _ (levelSet_mul_mem hmAux (levelSet_inv_mem h3 hmAux))).2
    obtain ⟨hd3Left, hd3Right, -⟩ := d3 _ _ _ (mul_inv_and_inv_mul_of_isUnit M hMPos11 a m T' _ χ ⟨d.1, d.2.2.1, by
      rw [← RingHom.comp_assoc, d₁.2.2.2.1, RingHom.comp_assoc, o.2.2.1]; rfl, d.2.1⟩ N _ _ b minActivityWeight b minActivityWeight κ hmAux κ hmAux _ _ _ _
      ⟨_, l₀, uniformization_map F d₁.2.2.2.1.symm⟩ ((h.map (γ.comp ι)).imp fun _ u => u.trans (weightMinor_map _).symm) (bounded_mul4 (map_ringHom2 a2 γ') (nonsing_inv (map_ringHom2 a2 γ))).1.1
      A₀ A) (center2 la d d' s t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both all_statements_of_orthogonal_to_both hYAux d2) (hermitianDomain2 d.1 d.2.1).toNontrivial
    exact ⟨hd3Left, by rw [← nonsing_inv_mul_cancel_right _ (g'.map γ') hMapAux, hd3Right, one_mul]⟩
  obtain ⟨x', rfl⟩ := exists_factor_through_injective hBaseFact y' fun r => un.2 p O T φ ψ ι _ fact_prime o' u' fun T' _ χ γ γ' d _ d' => DFunLike.congr_fun (key T' χ γ γ' d d').1 r
  choose g₂ hg using fun r t => un.2 p O T φ ψ ι (g' r t) fact_prime o' u' fun T' _ χ γ γ' d _ d' => congrFun₂ (key T' χ γ γ' d d').2 r t
  obtain rfl : (of g₂).map ι = g' := Matrix.ext hg
  rw [← Matrix.map_mul] at P₁ hFSpec
  obtain ⟨⟨hLbAux, lb⟩, hLbApply⟩ := complexMatrixEmbedding _ b minActivityWeight
  obtain ⟨⟨G₂, hCompG, -⟩, -⟩ := fb _ _ _ (hLbApply _ lb).1 O φ x' o.1 o.2.1
  refine ⟨b, minActivityWeight, κ, hmAux, x', of g₂, G₂, fun r => integral_mem_powerSeries_range (fun r => ⟨r, rfl⟩) (RingHom.IsIntegralElem.of_map f.injective
    ((all_statements_of_orthogonal_to_both _).1 ((DFunLike.congr_fun hEstimate13 (x' r)) ▸ hYAux r))), ⟨isUnit_of_map_isUnit_of_maximal o.1 o.2.2.2 u'.2.1.ne_top ι a2.1.1, fun r => Matrix.map_injective hBaseFact (by
      simp only [Matrix.map_mul, ← ad_map_ringHom, ← map_mulVec_comp3, a2.1.2])⟩, ((hOrderAux _ N a m b minActivityWeight κ O j x x' _).1 T ι).2.2 (o'.hom_isSaturated u') u'.1.1 P₁, ⟨_, lb, hCompG⟩, ?_⟩
  obtain ⟨-, ⟨-, ⟨Γ', d1⟩, -⟩, d2⟩ := (selectByKeyOrder O φ N G G' Γ o.1 ⟨⟨((fb _ _ _ ok O φ x o.1 o.2.1).2 G F).1, wn⟩,
    mul_one Γ ▸ up O φ (.id O) 1 o' (isLatticeAutomorphism_one (Λ := ⊤)).1, c⟩).1
  have d3 : Intertwining2 φ G G₂ (of g₂ * frobTwist φ G Γ N) := Matrix.map_injective hBaseFact (Matrix.map_mul.trans ((hFSpec _ _ u'.1 u'.2.2.1
    ⟨_, l₀, uniformization_map F u'.2.2.2.1.symm⟩ ⟨_, lb, uniformization_map hCompG u'.2.2.2.1.symm⟩).trans ((congrArg (fun f : O →+* T => Matrix.map _ f * G.map ι)
      u'.2.2.2.1).trans (Matrix.map_mul (f := ι) (L := (of g₂ * frobTwist φ G Γ N).map φ)).symm)))
  refine smul_left_cancel_of_isRegular (o.1.1.pow (2 * (2 * N))) ?_
  rw [← mul_one (G₂ * _), ← mul_one (Matrix.map _ φ * _), ← mul_smul_comm, ← mul_smul_comm, ← d1, ← mul_assoc, mul_assoc G₂, d3,
    Matrix.map_mul, mul_assoc _ _ G, ← d2]
  simp only [mul_assoc]

theorem boundary_condition_of_approx : BasepointChartCondition := of_forall_large_prime fun _ _ _ _ e _ _ => e.approxData.contraction2
theorem uniformization_holds : UniformizationStatement3 := of_forall_large_prime fun _ _ _ _ e _ _ => e.approxData.compat9
theorem energy (w : boundedFiberWitnesses) (hOrderAux : congruenceBaseChangeInvariance) (hc : CongruencePairAlgebraicity) (ex : LiftStepProperty) (mul_inv_and_inv_mul_of_isUnit : HyperbolicityFromHeightBounds) (hFinal33 : PowerSeriesCongruenceLift) : RetractionForLocalCharts :=
  forAllLargePrime_bind hOrderAux <| forAllLargePrime_bind hc <| forAllLargePrime_bind ex <| forAllLargePrime_bind mul_inv_and_inv_mul_of_isUnit <| forAllLargePrime_bind hFinal33 <| of_forall_large_prime fun D 𝒞 p _ e _ _ _ hFinal33 _ mul_inv_and_inv_mul_of_isUnit _ ex _ hc _ hOrderAux => ⟨ex, mul_inv_and_inv_mul_of_isUnit, hFinal33,
    fun M hMPos11 a m O _ j φ o N a' m' κ x x' Γ h => by
      have := hermitianDomain2 o.1 o.2.2.2
      have := charZero_fractionRing w o.1 o.2.2.2 j
      obtain ⟨h1, h2, -⟩ := (hc M hMPos11 a m a' m' N κ).2 (FractionRing O) _ _ _ _ (((hOrderAux _ N a m a' m' κ O j x x' Γ).1 _ (algebraMap O _)).1 h)
      have k : ∀ u, IsAlgebraic ((algebraMap O (FractionRing O)).comp x).range (algebraMap O (FractionRing O) u) →
          IsAlgebraic ↥(x.range ⊔ j.range) u := fun u q =>
        (q.of_ringHom_of_comp_eq ((algebraMap O _).restrict x.range _ (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)) (algebraMap O _)
          (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, r, rfl⟩, rfl⟩) (IsFractionRing.injective O _) rfl).ringHom_of_comp_eq
          (Subring.inclusion le_sup_left) (RingHom.id O) (Subring.inclusion_injective _) rfl
      exact ⟨fun i => k _ (h1 i), fun i i' => k _ (h2 i i')⟩,
    fun M hMPos11 a m a' m' N κ ξ hXi Γ => ((hc M hMPos11 a m a' m' N κ).1 ξ hXi Γ).1⟩

end PureShimura2.FrobeniusChartsAndTransfer
