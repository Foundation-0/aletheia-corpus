/- Reading edition
Transports block coordinates, active supports and compatibility loci along conjugation and
field automorphisms, shows Galois images preserve translate loci, and assembles these
inputs into the main structural statement.
-/

import P.PureShimura.F.FrameImageCharacterization
import P.PureShimura.S.ScalarExtensionOfKillingForm
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.GradientModel
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.L PureShimura2.TangentSymplecticCorrespondence.Q Filter Topology
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Lie (isAutomorphismMatrix)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : TaggedSlotIndex} {E : Frame2 s D} {q c : SquareMatrix s.s.N ℂ} {x y : Vec2 D.n ℝ} {Z a z : Vec2 s.s.N ℂ} {Λ : FiniteGrowthAlgebra.AuxVar2 s.l}
  {U : RationalSubspace D.n} {t : Vec2 D.n ℤ} {N M : ℕ} {θ : SquareMatrix D.n ℚ} {K : IntermediateField ℚ ℂ} {g : normProduct.GlobalChartModel C s.s K N} {ξ : g.R →+* ℂ}
  {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ}

theorem fixes_field_of_fixes_generators (f : FiniteDimensional ℚ K) (on : g.On2 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) : ∀ b ∈ K, σ b = b := fun b m => by
  have : NumberField K := ⟨⟩
  obtain ⟨p, r, -, e⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨b, m⟩ : K)
  have k := (g.all ξ).1 ⟨y, E, on⟩
  rw [show b = ξ (g.o p) / ξ (g.o r) by rw [k, k]; exact congrArg Subtype.val e.symm, map_div₀, h, h]
theorem exists_positivePowerValues (on : g.On2 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) (e : σ (C.ζ 3) = C.ζ 3) : ∃ u, C.GaloisCompatibleData σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, k⟩ := (C.ex 3 σ three_pos dvd_rfl e).imp_left (· y (productCoeff_zero_of_on on).1)
  obtain ⟨localWitness, x1, r, hRSpec, k⟩ := k y x u m c
  have n := (theta_ne_zero_and_coord_ratio on).1
  have n' := mul_ne_zero hRSpec (σ.map_ne_zero_iff.2 n)
  obtain ⟨γ, l, rfl⟩ := ((first_index_card_le_two_pow_T C).sep x x1 y localWitness).1 ⟨_, div_ne_zero n n', funext fun b => by
    rw [k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← (g.fr _ _ _ on).2.2.1 b, map_mul, h, mul_left_comm r,
      mul_left_comm, div_mul_cancel₀ _ n']⟩
  exact ⟨_, ((LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) σ _ x u m).2.2.1 γ l).1⟩
theorem block_coord_of_conjugated {w} (a : isAutomorphismMatrix s.H.L q) (f : isWeightTriangular s.H s.μ q) (h : IsNilpotentFrameCurve s (q * E) (q *ᵥ Z) w) : IsNilpotentFrameCurve s E Z w := by
  refine ⟨a.1.mul_left_cancel (((show SemiconjBy _ _ _ from a.2 Z).pow_right 3).eq.trans (by rw [h.1, zero_mul, mul_zero])),
    h.2.mono fun z p => productCoeff_exp_neg_mul_iff.1 ?_⟩
  have := frame_mul_automorphism (productCoeff_exp_neg_mul_iff.2 p) (nonsing_inv (preserving_top_of_ad a)).1 (inv10 f (bounded_det2 (preserving_top_of_ad a)))
  rwa [← mulVec_smul, ← mulVec_neg, ← Matrix.mul_assoc _ q, show ex s.H _ * q = q * ex s.H (-(z • Z)) by
    rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two, ← mul_assoc, a.2,
      mul_assoc _ q, a.2, mul_assoc], ← Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det2 (preserving_top_of_ad a))] at this
theorem active_keys_comp_ring_equiv (σ : ℂ ≃+* ℂ) (h : ActiveKeysBounded s.H s.μ Λ Z) : ActiveKeysBounded s.H s.μ Λ (σ ∘ Z) := fun i e => h i (σ.map_ne_zero_iff.1 e)
theorem compat_locus_comp_ring_equiv (σ : ℂ ≃+* ℂ) (h : compatLocus s Λ a) : compatLocus s Λ (σ ∘ a) := fun Z l i w e => h _ (active_keys_comp_ring_equiv σ.symm l) i w fun k => e (by
  have := congrFun (map_mulVec_comp3 σ.toRingHom (ex s.H (-(σ.symm ∘ Z))) a) i
  rw [(hRelation3 s).map_ex, show σ.toRingHom ∘ (-(σ.symm ∘ Z)) = -Z from funext fun j => by simp] at this
  exact this.trans ((congrArg σ k).trans (map_zero σ)))
theorem image_subset_invariant {S : Scheme2} (powAct : GaloisTransportOfLieDomains) (hAuxGen3 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (m : (S.C D).GaloisCompatibleData σ y y u) (T : D.IsMinimalLie U y) (M0 : 0 < M) (hCubeMul : 3 ∣ M) :
    Siegel2.F.relImage ((S.C D).IsConjugateAtLevel σ u M) (orbitSet (D.level2 M) (D.subspaceSlice U y)) ⊆ orbitSet (D.level2 M) (D.subspaceSlice U y) := by
  obtain ⟨U', -, hUSpec, rk, -, h⟩ := (powAct S D σ y y u m).2.2 U T
  obtain ⟨⟨u', w, -⟩, -, -, k⟩ := LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum _) σ y y u m
  obtain rfl : U = U' := Submodule.eq_of_le_of_finrank_le (inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left
    (LinearGroup.k D u u' w _ _ (inf_idem U ▸ ((LinearGroup.k D u u' w _ _ (hAuxGen3 D _ σ y u U m T)).2.1 _ _ hUSpec).1 :)).1)) rk.le
  rintro z ⟨_, ⟨β, b, x, n, rfl⟩, r⟩
  obtain ⟨x', n', v, mv, h⟩ := h x n
  obtain ⟨γ, l, e, c⟩ := h M M0
  obtain ⟨x₁, n₁, rfl⟩ := e.ge n'
  have := ((LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum _) σ _ _ v mv).2.2.1 _ (inv_mem l)).1
  rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply] at this
  obtain ⟨δ, d, _, rfl, rfl⟩ := ((k M x x₁ M0 hCubeMul ⟨_, this, by
    simpa only [Units.inv_mul_cancel_left] using sameValueAt_mul γ⁻¹.1 c⟩).2 _ z r).1 ⟨β, b, x, rfl, rfl⟩
  exact ⟨δ, d, _, n₁, rfl⟩
theorem subset_locus_of_congruence_translates (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) (T : D.IsMinimalLie U y) {B : Set (Vec2 D.n ℝ)} (m : y ∈ B)
    (h : ∀ M, 0 < M → ∃ γ ∈ D.level2 M, B ⊆ act2 γ '' D.subspaceSlice U y) : B ⊆ D.subspaceSlice U y := by
  have f := (fieldInput2 D U y T.1).1 {y} (Set.singleton_subset_iff.2 T.1.1) isCompact_singleton
  obtain ⟨Y, r⟩ : ∃ Y, ∀ M, 0 < M → ∃ γ ∈ D.level2 M, B ⊆ Y ∧ act2 γ '' D.subspaceSlice U y = Y := by
    by_contra! c
    choose M p k using c
    obtain ⟨γ, l, b⟩ := h _ (Finset.prod_pos fun a (_ : a ∈ f.toFinset) => p a)
    exact k _ γ (roundedWeight_le_scaled (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 ⟨⟨γ, (mem_principalCongruence_iff.1 l).1, rfl⟩, y, b m, rfl⟩)) l) b rfl
  have k := fun {M γ} (l : γ ∈ D.level2 M) => map_arithmeticAction2 D D _ U y (hom_of_projective_height (height_of_mem_congruence l)) T.1
  simp only [show ∀ γ : IntGL D.n, (realMatrix (castMap2 γ)).mulVec = act2 γ from fun γ => funext (mulVec_castInt_eq γ)] at k
  obtain ⟨δ, d, b, rfl⟩ := r 1 one_pos
  have c : IsModularlyIntertwined (fun _ => 1) U (U.map (castMap2 δ).mulVecLin) := fun M p v n => by
    obtain ⟨γ, l, -, e⟩ := r M p
    exact ⟨γ.1 *ᵥ v, ((minLie D _ _).2 ((k l).2.2.2.2 T)).2.2 _ _ (k d).1 ((k l).2.1.symm.trans (e.trans (k d).2.1)).le
      ⟨_, n, (LinearGroup.int_cast_mulVec_rat _ _).symm⟩, LinearGroup.dvd_mulVec_sub (LinearGroup.sameValueAt_symm (mem_principalCongruence_iff.1 l).2) v⟩
  rw [(k d).2.1, ← Submodule.eq_of_le_of_finrank_le (fun v n => LinearGroup.ratEmbed_mem_baseChange_iff.1 (by
    simpa [LinearGroup.limMatrix_const_one] using (LinearGroup.mapsSubspace_iff_baseChange (.const 1)).1 c _ (LinearGroup.ratEmbed_mem_baseChange_iff.2 n))) (Submodule.finrank_map_le _ U)] at b
  exact fun v n => ⟨(b n).1, sub_sub_sub_cancel_right v y _ ▸ sub_mem (b n).2 (b m).2⟩

theorem galois_orbit_assembly (powAct : GaloisTransportOfLieDomains) (hAuxGen3 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (hStabFixes4 : StabilizerFixesCentralizerModLevel) (hThetaAlg3 : ThetaAlgebraicityFromTorsion) (algRoot : CharacterizationStatement) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) (ta : ThetaWithPolyHeightExists)
    (ln : FrameRigidityStatement) (monoElt : EquivariantFiberLiftExists) (hSplitting : ChartFillsSpecialLocus) (hDefinability : AdaptedChartExistence) (gt : WeightSupportKernelCharacterization) (kt : ZariskiDenseSupportTransfer) (finalCost : GaloisConjugateCurveStability) (S : Scheme2) : GaloisStableSpecialFiber S := by
  intro D G hGSpec g hg ξ y E U t σ on ge hσ z hz
  have hGProps := G.local_spec_transfer.2.2.2
  have p := productCoeff_zero_of_on (s := G.toTaggedSlotIndex) on
  obtain ⟨q, cartanForm_map_one, hQSpec, Λ, A⟩ := hDefinability D _ E y p U t ge
  have cartanForm_map_one := isLatticeAutomorphism_of_mem_group cartanForm_map_one
  refine (mem_span_iff2 gt A cartanForm_map_one.1).2 ⟨?_, ?_⟩
  · obtain ⟨θ, N, -, T⟩ := (ta D).choose_spec y p.1 t (∑ i, (t i).natAbs) (fun i => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (by simp) (Finset.mem_univ i)) (ad_mulVec_centralizer_eq_zero ge)
    obtain ⟨f, c, -, -, e, k⟩ := exceptionRateNNReal T p (ad_mulVec_centralizer_eq_zero ge)
    have hK := fixes_field_of_fixes_generators hGProps.fin.2.1 on hσ
    obtain ⟨u, m⟩ := exists_positivePowerValues on hσ (hK _ hGProps.fin.2.2)
    obtain ⟨u', w, -⟩ := (LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum _) σ y y u m).1
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ (ad D.L ℚ (matrixCentralizer t)) ▸ T.2.1
    have hSigmaFix : σ.toRingHom.comp ξ = ξ := RingHom.ext hσ
    have := evaluation_eq_and_mem_of_height_bounds p (e.symm.trans (hGProps.is_galois_of_algebraic_alg_closed g hg g hg σ N _ _ ξ ξ y y E E E E u u c hK T.1 m (f.symm ▸ m) ((LinearGroup.hIgnore D u u' w).2.2.2 _ _ Q
      ((LinearGroup.hIgnore D u u' w).1 _ _ ⟨1, t, t, one_pos, by simp, by simp, fun N p i => hStabFixes4 D _ σ y u m t (ad_mulVec_centralizer_eq_zero ge) N i p⟩).2.2.2.2.1)
      on (f.symm ▸ on) (hSigmaFix.symm ▸ on) (f.symm ▸ hSigmaFix.symm ▸ on) e))
    have h := (k z).1 ((mem_span_iff2 gt A cartanForm_map_one.1).1 hz).1
    rw [sub_mulVec, sub_eq_zero, one_mulVec] at h
    rw [k, sub_mulVec, sub_eq_zero, one_mulVec, this]
    exact (map_mulVec_comp3 σ.toRingHom c z).trans (congrArg _ h)
  have hτ : ∀ r, σ.symm (ξ r) = ξ r := fun r => σ.symm_apply_eq.2 (hσ r).symm
  have ζ := fixes_field_of_fixes_generators hGProps.fin.2.1 on hτ _ hGProps.fin.2.2
  obtain ⟨u, m⟩ := exists_positivePowerValues on hτ ζ
  obtain ⟨V, -, T, e⟩ := (minLie D U y).1 (compatible_of_admissible ge.1)
  obtain ⟨f1, -, f2⟩ := hSplitting D _ U t y Λ _ A
  have r1 := map_ringHom2 cartanForm_map_one σ.symm.toRingHom
  have r2 := isWeightTriangular_map hQSpec σ.symm.toRingHom
  have hMapSymm := map_mulVec_comp3 σ.symm.toRingHom q
  generalize q.map σ.symm.toRingHom = r at r1 r2 hMapSymm
  have p' := frame_mul_automorphism p r1.1 r2
  have i : ∀ v : Vec2 G.s.N ℂ, σ.symm.toRingHom ∘ σ ∘ v = v := fun v => funext fun j => σ.symm_apply_apply _
  have hSubset : TriBits G.toTaggedSlotIndex Λ (r * E) ⊆ D.subspaceSlice U y := e ▸ subset_locus_of_congruence_translates minLie map_arithmeticAction2 fieldInput2 T ⟨0, fun _ b => (b rfl).elim, p'⟩ fun M M0 => by
    have M0 : 0 < 3 * M := by omega
    have hCubeMul := dvd_mul_right 3 M
    have b := ((S.C D).base _ M0 hCubeMul).1
    refine (monoElt D _ _ y p' Λ (3 * M) V y T.1 fun Z w' l L' => ?_).imp fun γ => .imp_left fun h => roundedWeight_le_scaled (dvd_mul_left M 3) h
    obtain ⟨w, L⟩ := ((ln D _ _ y A.2.1).2.2.2.2 _ (ad_cube_eq_zero_of_activeKeys (active_keys_comp_ring_equiv σ l))).1
    have v : q *ᵥ q⁻¹ *ᵥ (σ ∘ Z) = σ ∘ Z := by rw [mulVec_mulVec, mul_nonsing_inv _ (bounded_det2 cartanForm_map_one), one_mulVec]
    exact (finalCost D _ _ _ _ g ξ y E _ u _ _ _ w w' hGSpec M0 hCubeMul on hτ ζ m ((algRoot D _ _ _ _ M0 hCubeMul b _).1 (hThetaAlg3 D _ _ _ _ M0 hCubeMul b V y T.1).1.1)
      (block_coord_of_conjugated cartanForm_map_one.1 hQSpec (v.symm ▸ L)) (block_coord_of_conjugated r1.1 r2 (((hMapSymm _).trans ((congrArg _ v).trans (i Z))).symm ▸ L')) (L.2.mono fun z h =>
        ⟨1, one_mem _, _, e.ge (f1 ⟨_, activeKeys_smul (active_keys_comp_ring_equiv σ l) z, h⟩), (EntrywiseAnalyticAt.P.arithmeticAction_one_apply _).symm⟩)).mono fun z h => image_subset_invariant powAct hAuxGen3 m T M0 hCubeMul h
  have := compat_locus_comp_ring_equiv σ (kt G.toTaggedSlotIndex Λ (q * r⁻¹) {Z | ActiveKeysBounded G.H G.μ Λ Z ∧ ∃ Z', ActiveKeysBounded G.H G.μ Λ Z' ∧ isWeightTriangular G.H G.μ (ex G.H (-Z') * (q * r⁻¹) * ex G.H Z)}
    (bounded_mul4 cartanForm_map_one (nonsing_inv r1)).1 (fun _ h => h) (fun P h Z l => ?_) (r *ᵥ z) (by
      rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (bounded_det2 r1)]; exact (mem_image_iff_mulVec_mem_perm A cartanForm_map_one.1).1 hz))
  · rw [← i z, hMapSymm] at this
    exact (funext fun j => σ.apply_symm_apply _ : σ ∘ σ.symm.toRingHom ∘ (q *ᵥ σ ∘ z) = _) ▸ this
  obtain ⟨⟨w, L⟩, o⟩ := (ln D _ _ y p').2.2.2.2 _ (ad_cube_eq_zero_of_activeKeys l)
  have := congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z) P).eq_of_eventuallyEq analyticOnNhd_const
    ((L.2.and ((tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((o w L).2.trans_tendsto tendsto_id), L.2.mono fun z h =>
      hSubset ⟨_, activeKeys_smul l z, h⟩⟩).eventually f2)).mono fun z ⟨b, Z', l', b'⟩ => h (z • Z) ⟨activeKeys_smul l z, Z', l', ?_⟩)) 1
  · simpa using this
  obtain ⟨f, -, k, v⟩ := exists_automorphism_of_frames (productCoeff_exp_neg_mul_iff.2 b) (productCoeff_exp_neg_mul_iff.2 b')
  rwa [← mul_assoc, evaluation_eq_and_mem_of_height_bounds p (q := ex G.H (-Z') * q) (c := f * ex G.H (-(z • Z)) * r) (by simp only [Matrix.mul_assoc]; exact v),
    mul_nonsing_inv_cancel_right _ _ (bounded_det2 r1), mul_assoc, (hRelation3 _).ex_neg_mul_ex (activeKeys_smul l z), mul_one]

end PureShimura2.TangentSymplecticCorrespondence.GradientModel
