/- Reading edition
Proves size bounds on data and contexts are monotone in the bound, that roots of unity are
bounded, that a bounded span can be strictly enlarged, and packages refinement witnesses
used for descent trees.
-/

import P.SpecialSubvarieties.R.RefinementAssemblyTheorem
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.M.MixedLocusSubvarietiesAndDimensions
import P.SpecialSubvarieties.I.InductiveHeightBoundStep
import P.MixedShimura.B.BoundedLieExtensionsAlongSymmetricOrbits

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open MixedShimura3 PureShimura2 PureShimura2.L MixedShimura3.MixedDatum Siegel2.F MixedShimura3.SpecialPointSystem MvPolynomial Module Matrix
open Siegel2 (NonzeroScalarProportional)
open PureShimuraBounds2 (ScaleAtLeast65536 flagWeightsSatisfy isBoundedDatum hxPolar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_larger_bounded_span (x : LieAndAnalyticInputs) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) {D : Datum2} {c N' : ℕ} (hN : ∀ (U V : RationalSubspace D.n) y, D.TorsionMatrixCompatibility U y → D.TorsionMatrixCompatibility V y → D.TorsionMatrixCompatibility (U ⊔ V) y →
    (∃ n ≤ c, D.PrimePowerOrbitLocalSpec U n) → (∃ n ≤ c, D.PrimePowerOrbitLocalSpec V n) → ∃ n ≤ N', D.PrimePowerOrbitLocalSpec (U ⊔ V) n) {U : RationalSubspace D.n} {y y' t} (h : D.TorsionMatrixCompatibility U y)
    (s : D.subspaceSlice U y ⊆ D.subspaceSlice (D.partner y) y) (w : y' ∈ D.subspaceSlice U y) (p : LinearGroup.RationalSlTwoFrame D U t y') (down2 : ∃ n ≤ c, D.PrimePowerOrbitLocalSpec U n) (scaleChain : H.Small2 D y' c) :
    ∃ V, D.TorsionMatrixCompatibility V y ∧ D.subspaceSlice V y ⊆ D.subspaceSlice (D.partner y) y ∧ D.hFinMod U y < D.hFinMod V y ∧ ∃ n ≤ N', D.PrimePowerOrbitLocalSpec V n := by
  obtain ⟨V, m, v0, v1, v2, v3, hVAux⟩ := scaleChain
  have h' := compatible_of_mem_slice h w
  have nm := compatible_of_admissible (admissible_minimal_subspace h.1)
  have am := ((x.hBlock5 D _ y).1 (admissible_minimal_subspace h.1)).1 y' (s w)
  have hVLeInf : V ≤ D.partner y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.TorsionMatrixCompatibility (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, b1, b', b2, rfl⟩ := Submodule.mem_sup.1 hb
      rw [ad_add, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_antisymm a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b b1) (neg_mem (partner_preserves_subspace h' b' (v2 b2) a a1))))
        (add_mem (Submodule.mem_sup_left (partner_preserves_subspace h' a' (v2 a2) b b1)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' b2)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [ratCast_add, mulVec_add, realSpan_sup]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.TorsionMatrixCompatibility (U ⊔ V) y := compatible_of_mem_slice k ⟨h.1, realSpan_le_realSpan_iff.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', slice_subset_of_le x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k down2 ⟨m, by exact_mod_cast hVAux, v3⟩⟩
  · obtain ⟨a, a1, b, b1, rfl⟩ := Submodule.mem_sup.1 (realSpan_sup.le hz.1)
    rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (real_inf_pp_le_of_dim_le_inf_dim h nm (dim_le_inf_dim_of_locus_subset x h nm s) ⟨ad_mulVec_mem_of_generators h.2.2 _ (ad_mulVec_mem_of_generators h.2.2 a a1), _, rfl⟩)
      (ad_mulVec_mem_of_generators nm.2.2 _ (ad_mulVec_mem_of_generators nm.2.2 b (realSpan_le_realSpan_iff.2 hVLeInf b1)))
  · have e := ((x.energyBounds D U y' h').2.1 _ k (locus_mono2 le_sup_left)).2 (((periodCoordinate_le_of_compatible k' w.1).trans le).trans (periodCoordinate_le_of_compatible h' h.1))
    have hSubspaceSpec := ((x.minLie D V y').2 v1).2.2 U y' h' ((locus_mono2 le_sup_right).trans e.ge)
    have hPointProp := mem_centralizer_iff2.1 ((((exists_iterated_contraction D).2 y' w.1).1 _).2 (p.2 _ p.1 (ad_mulVec_self _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := ad_mulVec_mem_of_generators (W := ⊥) (fun a ha => p.2 a (hSubspaceSpec ha) (hPointProp a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg w.1 hz.2, this, mulVec_zero]; exact zero_mem _
theorem isBoundedDatum_mono5 {D : Datum2} {R R' : ℕ} (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem bounded_mono239 {g : ℕ} {B : MixedDatum g} {R R' : ℕ} (h : IsBoundedContext B R) (l : R ≤ R') : IsBoundedContext B R' :=
  ⟨isBoundedDatum_mono5 h.1 l, isBoundedDatum_mono5 h.2.1 l, isBoundedDatum_mono5 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem level_bound_mono {g M : ℕ} {a : LayeredIndex g M} {R R' : ℕ} (h : layeredSizeAtMost a R) (l : R ≤ R') : layeredSizeAtMost a R' := ⟨ZilberPink3.P.size_params_mono h.1 l, bounded_mono239 h.2 l⟩
theorem root_of_unity_bounded {n : ℕ} (h : 0 < n) : flagWeightsSatisfy n (Siegel2.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, Siegel2.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem source_bounds_mono (h0 : MixedShimura2.Special2.GlobalSections2) {S : SpecialPointSystem} {R c c' : ℕ} (h : sourceThreeBounds S R c) (l : c ≤ c') (m : ∀ p, S.Id c p → S.Id c' p) : sourceThreeBounds S R c' :=
  fun μ hμ 𝒢 g a d H t p hp a1 a2 hInput => (h μ hμ 𝒢 g a d H t p hp a1 a2 hInput).imp (fun ⟨k, n, y, theta_mem_projective_cone, y2, hDimSplit⟩ => ⟨k, n, y, theta_mem_projective_cone, y2,
    hDimSplit.trans (pow_le_pow_right₀ (by linarith [(ZilberPink3.P.degree_height_of_input h0 a1).2.2, Nat.cast_nonneg (α := ℝ) d]) l)⟩)
      fun ⟨σ, q, b1, b2, first_index_card_le_two_pow_T⟩ => ⟨σ, q, b1, b2, m q first_index_card_le_two_pow_T⟩

structure RefinementWitness {g M : ℕ} (b : LayeredIndex g M) {E' E₂ : Datum2} {e' : Fin b.B.IsDirectSumDecomposition.n ⊕ Fin b.B.E.n ≃ Fin E'.n} (h : LinearGroup.IsProductDatum e')
    (e₂ : Fin b.B.E.n ⊕ Fin E'.n ≃ Fin E₂.n) (R : ℕ) where
  l : b.B.L b.r
  (n c : ℕ)
  (𝔮 ambientLie : Siegel2.Lie (g + b.r))
  uPrime2 : MixedShimura2.Sub b.r
  hAsymp : MixedShimura2.AsympMonotone g b.r M uPrime2
  t : Vec2 b.B.E.n ℤ
  x : b.B.P b.r
  le : R ≤ c
  class_mem : ZilberPink3.HasBoundedPresentation hAsymp c
  sc : Sc h e₂ l 𝔮 ambientLie uPrime2 t c
  hRelation3 : TaggedIndex b.𝔲 n l x
  q : MixedShimura2.IsAdmissibleExtension 𝔮 x.1
abbrev RefinementWitness.finiteIndex {g M : ℕ} {b : LayeredIndex g M} {E' E₂ : Datum2} {e'} (h : LinearGroup.IsProductDatum (E := E') e') {e₂ : _ ≃ Fin E₂.n} {R : ℕ} (j : RefinementWitness b h e₂ R) : LayeredIndex g M :=
  ⟨b.r, j.uPrime2, j.hAsymp, b.B.up h⟩

set_option maxHeartbeats 800000 in
theorem descent_tree_of_inputs (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (y₀ : AuxiliaryConstructionInputs) (consequence_of_common_and_shared : FinitenessEstimates.BoundedInvariantProjector) (heights_statement_holds : FormCharacterization) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (minorDet3 : LiftDimensionFormula) (sg : ProductModelCriterion) (isAlgebraic_of_galois_equivariant : SpecialThetaRatiosAlgebraic)
    (normExponent : MixedCoordinateModels.ProductModelAndOrbitCriterion 9) (rel : MixedCoordinateModels.ProductCorrespondenceClosedOverField 9) (w0 : MixedCoordinateModels.FamilyCriterionAndCountableCover 9) (al : MixedCoordinateModels.SliceSubvarietyAndDimension 9) (am : MixedShimura2.dimensionFormula 9) (three_dvd_admissible_level : ∀ g M, ZilberPink3.logT 9 g M → 3 ∣ M) : DescentTreeAssembly := by
  rintro intLift Φ S projectiveNumerator ⟨pd, mk, growth_statement_of_inputs, coefficient_reduction_iter, iterated_bound_holds2, assemble_theta_field_bounds, fac, hAdmissibleOfIndex⟩ g M lv b fb R₀ hFamily10
  have inducedMap := projectiveNumerator.inducedMap.toMonotoneWithAckermannLowerBound
  have hConj := y₀.conj
  have h3 := three_dvd_admissible_level g M lv
  have M0 := lv.1
  have lF := fun x => (lt_growth_self inducedMap x).le
  obtain ⟨E', e', h, hPeriodData⟩ := pd _ _ R₀ hFamily10.2.2.1 hFamily10.2.2.2.1
  obtain ⟨E₂, e₂, h₂, heTwo⟩ := pd _ _ _ (isBoundedDatum_mono5 hFamily10.2.2.2.1 (lF _)) hPeriodData
  obtain ⟨R, hR⟩ : ∃ R, R = Φ (Φ R₀) := ⟨_, rfl⟩
  rw [← hR] at heTwo
  replace hPeriodData := isBoundedDatum_mono5 hPeriodData ((lF _).trans hR.ge)
  have hLevelBound := level_bound_mono hFamily10 (((lF _).trans (lF _)).trans hR.ge)
  obtain ⟨hLevelLe, hConjugateAtLevel⟩ := ZilberPink3.P.level_bound_large lv hLevelBound.1.1
  replace mk := mk g M (lv.mono (by norm_num) le_rfl) b fb R hLevelBound
  replace am := am g M lv
  choose f hf using fac g M lv
  have fj : ∀ j : RefinementWitness b h e₂ R, layeredSizeAtMost (j.finiteIndex h) j.c := fun j => ⟨j.class_mem, bounded_mono239 (B := b.B.up h) ⟨hLevelBound.2.2.2.1, hLevelBound.2.2.1, hPeriodData, hLevelBound.2.2.2.2⟩ j.le⟩
  choose s2 UniformPowerComparison mulVec_eq_zero_of_det_ne_zero hIterAux5 using fun j : RefinementWitness b h e₂ R =>
    refinement_of_inputs a x₀ heights_statement_holds trace_mul_neg l1 minorDet3 sg isAlgebraic_of_galois_equivariant normExponent rel w0 al lv h3 h₂ fb (f (j.finiteIndex h)) j.hRelation3.1 j.q j.hRelation3.2.1 j.sc
  replace normExponent := normExponent g M lv
  replace al := al g M lv
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : LayeredIndex g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hSdAddFinrank : ∀ (b : LayeredIndex g M) (φ : QuasiperiodicLift S b), ∀ x ∈ b.B.X b.r, φ.toFamily2.sd x + finrank ℚ b.𝔲 = hFinMod (specialHull b.𝔲 x) x := fun b _ x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : LayeredIndex g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ levelOrbit M {p}, x ∈ b.B.X b.r ∧ hFinMod (specialHull b.𝔲 x) x = hFinMod (specialHull b.𝔲 p) p ∧
      MixedShimura2.hFinMod (MixedShimura2.specialHull b.𝔲 x.1) x.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.flipFirstBlock x) = b.B.E.sd (b.B.flipFirstBlock p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.IsSpecial c p → b.IsSpecial c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := MixedShimura2.fixes_low_of_mem_level_group a.l u
    have d := roundedWeight_le_scaled x₀.lv _ h3 v
    have t := (action_preserves (𝔲 := b.𝔲) a x₀ trace_mul_neg i d).1 p hp
    exact ⟨t.1, (modular_action_preserves_canonical trace_mul_neg l1 b.𝒟.symm i d hp).2.2, ((MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l i (MixedShimura2.conj_transport_special_hull a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      sd_arithmetic_action x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (bounded_witness_arithmetic_action a b.𝒟.symm i) (small_preserved_level_three x₀ consequence_of_common_and_shared d)⟩
  have hSigmaTransport : ∀ (b : LayeredIndex g M) (σ : ℂ ≃+* ℂ) p p₁, σ (Siegel2.ex (1 / (2 * M ^ 2))) = Siegel2.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      GaloisRelated (b.B.X b.r) (b.θ S) σ p p₁ → MixedShimura2.hFinMod (MixedShimura2.specialHull b.𝔲 p₁.1) p₁.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ hSigmaFixesExp hSigmaFixesZeta ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := orthogonal_of_tensor (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [stateAt, map_mul] at h; exact h) (b.𝒟.discriminant_ne_zero_of_adjoint h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.hDyadicTheta _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ hSigmaFixesExp).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := MixedShimura2.AsympMonotone.fiber_dim_add_finrank_eq a.l (D := b.𝒟) (am _ _ _) h1.1
    have e3 := MixedShimura2.AsympMonotone.fiber_dim_add_finrank_eq a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, hZetaAux⟩ := (S.C b.B.D).ex M σ M0 h3 hSigmaFixesZeta
    obtain ⟨y, w, m1, rho_inv_mul_rho⟩ := x1 _ h1.2
    obtain ⟨-, theta_mem_projective_cone, s, s0, y2⟩ := hZetaAux _ _ _ m1 rho_inv_mul_rho
    obtain ⟨s', hsNeZero2, hDimSplit⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y theta_mem_projective_cone _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero hsNeZero2 (inv_ne_zero s0), by
      rw [y2, hDimSplit, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨e3.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, sd_arithmetic_action x₀ (((x₀.lv _ M).1 δ).1 d).1 theta_mem_projective_cone, (hConj S _ σ _ _ _ m1).1]⟩
  let G := fun (j : RefinementWitness b h e₂ R) (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ levelOrbit M {p}, ∃ x' ∈ levelOrbit (B := b.B.up h) M {p'}, MixedShimura2.IsAdmissibleExtension j.𝔮 x.1 ∧ BoxRow j.l j.ambientLie j.t x x' ∧ TaggedIndex b.𝔲 j.n j.l x
  have lift_rel_of_analytic_coordinate_fn : ∀ c n l, R ≤ c → SizeAtMost2 l c → ∀ p ∈ b.B.X b.r, ∀ x ∈ levelOrbit M {p}, TaggedIndex b.𝔲 n l x → ∃ j p', j.n = n ∧ j.c = Φ c ∧ G j p p' := by
    rintro c n l lc sz p hp x u ⟨g1, g2, hComp10, hComp11, hDecomp25⟩
    obtain ⟨𝔟, 𝔮, ambientLie, uPrime2, hAsymp, t, hBoundedPreds, hScalars, hDeltaLe, fourCoordinateTensor, hJacobianCertificate⟩ := iterated_bound_holds2 g M (lv.mono (by norm_num) le_rfl) b fb c (level_bound_mono hLevelBound lc) E' E₂ e' h e₂ h₂
      (isBoundedDatum_mono5 hPeriodData lc) (isBoundedDatum_mono5 heTwo lc) l x g1 g2 sz
    have nb : MixedShimura2.TorsionMatrixCompatibility 𝔟 x.1 := (((a.l.hMatrixInput g b.r).2.2 _ hBoundedPreds.1).2.2.2.1 𝔟 fun A h => hBoundedPreds.2.1 A (hJacobianCertificate.sl.le.1 h)).2 ((hBoundedPreds.partner_le a.l).trans hJacobianCertificate.sl.le.2.1)
    have hRelation3 : TaggedIndex b.𝔲 n (𝔟, l.2) x := ⟨⟨nb, g1.2⟩, hScalars, hDeltaLe.le.trans hComp10, hComp11, by
      rw [← hDecomp25, le_antisymm ((MixedShimura2.dim_le_inf_of_subset a.l g1.1 nb hDeltaLe.ge).trans (MixedShimura2.locus_dim_mono inf_le_right _))
        ((MixedShimura2.dim_le_inf_of_subset a.l nb g1.1 hDeltaLe.le).trans (MixedShimura2.locus_dim_mono inf_le_right _))]⟩
    let j : RefinementWitness b h e₂ R := ⟨_, n, _, 𝔮, ambientLie, uPrime2, hAsymp, t, x, lc.trans (lF c), fourCoordinateTensor, hJacobianCertificate, hRelation3, hBoundedPreds⟩
    obtain ⟨x', w⟩ := (s2 j x hRelation3.1 hBoundedPreds).2
    exact ⟨j, x', rfl, rfl, hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', mem_orbit_hull rfl, hBoundedPreds, w, hRelation3⟩
  have hTaggedIndex2 : ∀ p ∈ b.B.X b.r, TaggedIndex b.𝔲 (finrank ℚ b.𝔲) (MixedShimura2.modular_uniform_below_budget g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_inf_pp_eq_two_mul n.2
    have z : finrank ℝ ↥(project2 (⊥ : RationalSubspace b.B.E.n) ⊓ b.B.E.pp (b.B.flipFirstBlock p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrank_realSpan.trans (finrank_bot _ _)).le
    have m := (((a.l.hMatrixInput g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, MixedShimura2.locus_mono le_sup_right _, locus_mono2 bot_le, by dsimp only at e ⊢; omega⟩
  have cl : ∀ j p p' q q', (UniformPowerComparison j).R p p' → q ∈ b.B.X b.r → q' ∈ (b.B.up h).X b.r → NonzeroScalarProportional (b.θ S p) (b.θ S q) →
      NonzeroScalarProportional ((j.finiteIndex h).θ S p') ((j.finiteIndex h).θ S q') → (UniformPowerComparison j).R q q' := by
    rintro j p p' q q' r m m' ⟨s, s0, e⟩ ⟨s', hsNeZero2, e'⟩
    obtain ⟨𝓡, -, r2⟩ := (UniformPowerComparison j).cl
    refine (r2 q m q' m' 1 1 one_ne_zero one_ne_zero).1 fun P u => ?_
    rw [one_smul, one_smul]
    exact (congrArg₂ (fun v v' => eval (Sum.elim v v') P) e e').trans
      ((r2 p ((UniformPowerComparison j).mem _ _ r).1 p' ((UniformPowerComparison j).mem _ _ r).2.1 s s' s0 hsNeZero2).2 r P u)
  have hThetaProportional : ∀ (b : LayeredIndex g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ levelOrbit M {p}, NonzeroScalarProportional (b.θ S p) (b.θ S x) := fun b p hp x u =>
    ((normExponent b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1).2 p hp x (inv b p hp x u).1).2 (orbit_hull_mono (Set.singleton_subset_iff.2
      (((l1 g b.r b.B).2 _ p).2 ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1).1) u)
  have ptr : ∀ {κ : Type} {x y z : κ → ℂ}, NonzeroScalarProportional x y → NonzeroScalarProportional x z → NonzeroScalarProportional y z := by
    rintro κ x _ _ ⟨s, s0, rfl⟩ ⟨s', hsNeZero2, rfl⟩
    exact ⟨s' * s⁻¹, mul_ne_zero hsNeZero2 (inv_ne_zero s0), by rw [mul_smul, inv_smul_smul₀ s0]⟩
  have hComparison : ∀ j, polyMap (UniformPowerComparison j) (Φ j.c) := fun j => by
    obtain ⟨𝔥, G₂, t1, t2, hLieAux, hGroupAux⟩ := j.sc.two
    have := assemble_theta_field_bounds g M lv b fb j.c (level_bound_mono hLevelBound j.le) _ j.hAsymp (b.B.up h) E₂ e₂ 𝔥 G₂ (fj j) h₂ (isBoundedDatum_mono5 heTwo j.le) t1 t2
      fun Y u => let ⟨T, T', e, _⟩ := (hLieAux Y).1 u; ⟨T, T', e⟩
    refine fun w v w' v' e ⟨p, p', r, c1, c2⟩ => ?_
    obtain ⟨hp, hp', x, u, x', u', q⟩ := (hIterAux5 j p p').1 r
    obtain ⟨z, z', k, d⟩ := this w v w' v' e ⟨x, x', (hGroupAux x x').2 q, ptr (hThetaProportional b p hp x u) c1, ptr (hThetaProportional (j.finiteIndex h) p' hp' x' u') c2⟩
    have k' := (hGroupAux z z').1 k
    exact ⟨z, z', (hIterAux5 j z z').2 ⟨((L _ z).2 k'.2.1).2.1 ((L _ z).2 k'.2.1).1, ⟨k'.2.2.1.1, k'.2.2.2.2.1.1⟩, z, mem_orbit_hull rfl, z', mem_orbit_hull rfl, k'⟩, d⟩
  have it : ∀ {x y}, x ≤ Φ (Φ (Φ (Φ (Φ y)))) → x ≤ hxPolar Φ y := fun u => u.trans (iterate_mono_count (m := 5) (n := 99) inducedMap (by norm_num) _)
  refine ⟨RefinementWitness b h e₂ R, fun j => (f (j.finiteIndex h)).toFamily2, UniformPowerComparison, G, RefinementWitness.n, fun j => Φ j.c, fun p hp => ?_, fun j => ⟨?_, hf _ _ (fj j), hComparison j,
    fun R' l => source_bounds_mono a.h0 (hAdmissibleOfIndex g M (lv.mono (by norm_num) le_rfl) _ _ R' (level_bound_mono (fj j) ((lF _).trans l)))
      (it ((((lF _).trans (lF _)).trans (lF _)).trans (lF _))) fun p => ?_, ?_, ?_, fun c zc => ?_⟩⟩
  · obtain ⟨j, p', -, e, k⟩ := lift_rel_of_analytic_coordinate_fn R _ (MixedShimura2.modular_uniform_below_budget g b.𝔲, ⊥) le_rfl ⟨MixedShimura2.SymmetricOrbitExtensions.translation_lie_size_le a.l g hLevelBound.1.2.2.2, 1, le_trans (by norm_num) hLevelLe, one_pos,
      fun _ => ⟨0, funext fun _ => Int.cast_zero, fun x u => by rw [show x = 0 from u, mulVec_zero, dotProduct_zero]⟩⟩ p hp p (mem_orbit_hull rfl) (hTaggedIndex2 p hp)
    exact ⟨j, p', it ((congrArg Φ (e.trans (congrArg Φ hR))).le.trans (lF _)), k⟩
  · refine j.hRelation3.2.2.2.2.ge.trans ((add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _))).trans
      (it (le_trans (b := GrowthBounds.E 1 R) ?_ ((iterate_bound_step (m := 0) inducedMap hLevelLe le_rfl).trans ((congrArg Φ hR).le.trans ((lF _).trans (lF _)))))))
    rw [finrank_matrix, finrank_self, mul_one, finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    exact GrowthBounds.le_E_one_of_Le hLevelLe (GrowthBounds.Le.mono (j := 2) (GrowthBounds.Le.add (GrowthBounds.Le.mul (GrowthBounds.Le.pairSub hLevelBound.1.1.2) (GrowthBounds.Le.pairSub hLevelBound.1.1.2)) (GrowthBounds.Le.pairSub hLevelBound.2.2.2.1.2.1.1)))
  · have l' := it (y := R') ((((lF (Φ R')).trans (lF _)).trans (lF _)).trans (lF _))
    exact Or.imp (fun ⟨𝔫, a1, a2, a3, hMulLeftLe⟩ => ⟨𝔫, a1, a2, a3, MixedShimura2.budget_mono2 hMulLeftLe l'⟩)
      fun ⟨U, Y, a1, a2, a3, hMulLeftLe, hSizeLe⟩ => ⟨U, Y, a1, a2, a3, hMulLeftLe, hSizeLe.trans (Nat.cast_le.2 l')⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, hComp10, hComp11, -⟩
    refine ⟨(hIterAux5 j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩, ?_⟩
    obtain ⟨hInvEq, theta_mem_projective_cone, -⟩ := inv b p hp x u
    exact (by omega : ∀ s' la s u u₁ m m' m₁ m₁' k o o' : ℕ, m = m' → m₁ = m₁' → s' + u₁ = m₁' → s + u = m' → m₁ + k = m + u₁ → o ≤ k →
      o = o' → la + u = o' → s' + la ≤ s) _ _ _ _ _ _ _ _ _ _ _ _ theta_mem_projective_cone (inv (j.finiteIndex h) p' hp' x' v).2.1 (hSdAddFinrank (j.finiteIndex h) _ p' hp') (hSdAddFinrank b fb p hp)
      (minorDet3 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).1
      ((((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x hInvEq)).1).2.2.2.1 fun z q => ⟨hComp10 q.1, hComp11 q.2⟩) (s2 j x g1 q).1 (mulVec_eq_zero_of_det_ne_zero j)
  · rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, q, w, g1, g2, hComp10, hComp11, hDecomp25⟩ c1 c2
    have hPhiLeSelf := le_refl (Φ j.c)
    have hSigmaFixesExp2 : σ (Siegel2.ex (1 / (2 * M ^ 2))) = Siegel2.ex (1 / (2 * M ^ 2)) := by
      have := hσ _ (flagWeightsSatisfy_mono (root_of_unity_bounded (n := 2 * M ^ 2) (by positivity)) (((GrowthBounds.le_E_one_of_Le hLevelLe (GrowthBounds.Le.mono (j := 3) (GrowthBounds.Le.mul GrowthBounds.Le.discriminant_estimates_le_bound
        (GrowthBounds.Le.pow (GrowthBounds.Le.pairSub hConjugateAtLevel) GrowthBounds.Le.discriminant_estimates_le_bound)))).trans (iterate_bound_step (m := 0) inducedMap hLevelLe le_rfl)).trans (inducedMap.mono j.le)))
      exact_mod_cast this
    have hSigmaFixesFirstZeta := hσ _ (flagWeightsSatisfy_mono (projectiveNumerator.nm.nm _ M R hLevelBound.2.1 ⟨M0, h3, hConjugateAtLevel⟩).ζ (inducedMap.mono j.le))
    have hSigmaFixesSecondZeta := hσ _ (flagWeightsSatisfy_mono (projectiveNumerator.nm.nm _ M R hLevelBound.2.2.2.1 ⟨M0, h3, hConjugateAtLevel⟩).ζ (inducedMap.mono j.le))
    obtain ⟨-, -, y, u', y', v', q', w'⟩ := (hIterAux5 j p₁ p₁').1 (by
      obtain ⟨T, T', r, d1, d2⟩ := hComparison j () (b.θ S p, (j.finiteIndex h).θ S p') () (σ ∘ b.θ S p, σ ∘ (j.finiteIndex h).θ S p') (fun P Q u1 hQ => by
        have ev : ∀ P, PureShimuraBounds2.productCoeff (Φ j.c) P → PureShimuraBounds2.ev (K := ℂ) (σ ∘ b.θ S p, σ ∘ (j.finiteIndex h).θ S p') P = σ (PureShimuraBounds2.ev (b.θ S p, (j.finiteIndex h).θ S p') P) :=
          fun P u => by
            rw [PureShimuraBounds2.ev, PureShimuraBounds2.ev, eval_eq, eval_eq, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_mul, hσ _ (u.2 m), map_prod]
            exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [map_pow]; rcases i with i | i <;> rfl)
        exact σ.apply_eq_iff_eq.symm.trans (Eq.congr (ev P u1) (ev Q hQ)).symm) ⟨p, p', (hIterAux5 j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩,
          ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩
      have hProportionalRefl : ∀ {κ : Type} (x : κ → ℂ), NonzeroScalarProportional x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      exact cl j T T' _ _ r c1.2.1 c2.2.1 (ptr (ptr d1 (hProportionalRefl _)) c1.2.2) (ptr (ptr d2 (hProportionalRefl _)) c2.2.2))
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', q', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨hInvEq2, -, b1, b2, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : MixedShimura2.hFinMod (MixedShimura2.specialHull j.uPrime2 x'.1) x'.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull j.uPrime2 p'.1) p'.1, -, hMulLeftLe : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv (j.finiteIndex h) p' hp' x' v
    obtain ⟨-, -, first_index_card_le_two_pow_T : MixedShimura2.hFinMod (MixedShimura2.specialHull j.uPrime2 y'.1) y'.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull j.uPrime2 p₁'.1) p₁'.1, -, hNormPowBound2 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv (j.finiteIndex h) p₁' c2.2.1 y' v'
    have d1 := (hSigmaTransport b σ _ _ hSigmaFixesExp2 hSigmaFixesFirstZeta c1).1
    obtain ⟨d2 : MixedShimura2.hFinMod (MixedShimura2.specialHull j.uPrime2 p₁'.1) p₁'.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull j.uPrime2 p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      hSigmaTransport (j.finiteIndex h) σ _ _ hSigmaFixesExp2 hSigmaFixesSecondZeta c2
    obtain ⟨m, hm⟩ := mk σ (fun z u => hσ z (flagWeightsSatisfy_mono u ((inducedMap.mono j.le).trans hPhiLeSelf))) _ _ c1
    have hSigmaAux := (hConj S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q w.2.1 w.2.2.1
    obtain ⟨e3, hSecondEq, -⟩ := a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q' w'.2.1 w'.2.2.1
    have hMixedDim := q.mixed_dim_eq_kernel_add_projected a.l q'
    have hMixedDimAux := w.2.2.1.mixed_dim_eq_kernel_add_projected a.l w'.2.2.1
    have hInterDimLower : _ ≤ MixedShimura2.hFinMod (_ ⊓ MixedShimura2.specialHull b.𝔲 x.1) x.1 := MixedShimura2.dim_le_inf_of_subset a.l g1.1 ((ad b x a0).1.left_combined_of_linear_input a.l) hComp10
    have f1 := (minorDet3 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).2.1
    have f2 := (minorDet3 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ y y' j.sc.sl g2 q' w').2.1
    have hBasePointAux := dim_le_inf_dim_of_locus_subset x₀ g1.2 (compatible_of_admissible (admissible_minimal_subspace g1.2.1)) hComp11
    have hForwardComparison := periodCoordinate_le_of_compatible g1.2 w'.1.2.1
    have hReverseComparison := periodCoordinate_le_of_compatible w'.1.2 g1.2.1
    exact ⟨((a.l.hPartitionInput g b.r _ _ w'.1.1).2.2.2.1 (MixedShimura2.specialHull b.𝔲 y.1) ((ad b y hInvEq2).1.left_combined_of_linear_input a.l)).2.2.2.1.2 (by omega),
      locus_subset_of_dim_le_inf_dim x₀ w'.1.2 (compatible_of_admissible (admissible_minimal_subspace w'.1.2.1)) (by omega), by omega⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, hComp10, hComp11, hDecomp25⟩ id
    have hJcLeC : j.c ≤ c := (lF _).trans zc
    have hLevelLeC := j.le.trans hJcLeC
    obtain ⟨n1, hSizeSpec⟩ := j.sc.sz
    obtain ⟨n, l, hJnLtN, hTaggedIndex, hSizeLePhi⟩ : ∃ n l, j.n < n ∧ TaggedIndex b.𝔲 n l x ∧ SizeAtMost2 l (Φ c) := by
      rcases (inv (j.finiteIndex h) p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData, hLieWitness⟩ := growth_statement_of_inputs g b.r c (hLevelLe.trans hLevelLeC) (hLevelBound.1.1.2.trans hLevelLeC) _ _ _ _ _ _ _ b.𝒟.symm j.hAsymp.symm j.sc.sl g2 q g1.1
          w.2.1 w.2.2.1 hComp10 (MixedShimura2.budget_mono2 n1 hJcLeC) i
        exact ⟨_, (𝔪, j.l.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, rho_inv_mul_rho, base_ad_cube_mul_vec, hComp11, rfl⟩, hLieWitness, hSizeSpec.imp fun _ q => ⟨(q.1.trans hJcLeC).trans (lF _), q.2⟩⟩
      · obtain ⟨V, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩ := exists_larger_bounded_span x₀ y₀.exists_iterated_contraction (coefficient_reduction_iter _ c (isBoundedDatum_mono5 hLevelBound.2.2.2.1 hLevelLeC)) g1.2 hComp11 w.2.2.2.1 w.2.2.2.2
          (hSizeSpec.imp fun _ q => ⟨q.1.trans hJcLeC, q.2⟩) i
        exact ⟨_, (j.l.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, hComp10, rho_inv_mul_rho, rfl⟩, MixedShimura2.budget_mono2 n1 (hJcLeC.trans (lF _)), hPullData⟩
    obtain ⟨j', p'', e1, e2, k⟩ := lift_rel_of_analytic_coordinate_fn _ n l (hLevelLeC.trans (lF c)) hSizeLePhi p hp x u hTaggedIndex
    exact ⟨j', p'', hJnLtN.trans_eq e1.symm, it ((congrArg Φ e2).le.trans ((lF _).trans (lF _))), k⟩
end ShimuraComponentBounds
