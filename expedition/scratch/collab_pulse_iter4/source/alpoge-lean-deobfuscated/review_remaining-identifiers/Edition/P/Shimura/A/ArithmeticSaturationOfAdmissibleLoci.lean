/- Reading edition
Proves invariance of arithmetic saturation under subgroup translations and constructs
admissible loci through points of a saturated locus while preserving specified Lie
subspaces.
-/

import P.Shimura.P.ProjectiveThetaProductConjugacy
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.ThetaConjugacy
open PureShimura2 MixedDatum Matrix
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {V W : Set (B.P r)} {l l' : B.L r} {p q : B.P r}

theorem modular_action_comp (a : OptimalSubvarietyInputs) {γ γ' : Siegel2.SubFamily (g + r)} (h : MixedShimura2.FixesLowVectors γ) (h' : MixedShimura2.FixesLowVectors γ') (δ δ' : IntGL B.D.n) (hp : p ∈ B.X r) :
    modularAction γ' δ' (modularAction γ δ p) = modularAction (γ' * γ) (δ' * δ) p := Prod.ext (MixedShimura2.arithmeticAction_mul_apply a.G a.l h h' hp.1).symm (PrimeFiltrationFamily.arithmeticAction_mul_apply _ _ _).symm
theorem mem_orbit_hull (h : p ∈ W) : p ∈ MixedDatum.levelOrbit M W :=
  ⟨1, one_mem _, 1, one_mem _, p, h, Prod.ext (MixedShimura2.arithmeticAction_one_apply _).symm (PrimeFiltrationFamily.arithmeticAction_one_apply _).symm⟩
theorem orbit_is_invariant_family (a : OptimalSubvarietyInputs) (h : W ⊆ B.X r) (s : V ⊆ MixedDatum.levelOrbit M W) : MixedDatum.levelOrbit M V ⊆ MixedDatum.levelOrbit M W := by
  rintro _ ⟨γ, u, δ, v, z, c, rfl⟩
  obtain ⟨γ', u', δ', v', z, d, rfl⟩ := s c
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', z, d, modular_action_comp a (MixedShimura2.fixes_low_of_mem_level_group a.l u') (MixedShimura2.fixes_low_of_mem_level_group a.l u) _ _ (h d)⟩
theorem orbit_image_eq (a : OptimalSubvarietyInputs) (h : W ⊆ B.X r) {γ δ} (u : γ ∈ MixedShimura2.degree_closure_realization g r M) (v : δ ∈ B.D.level2 M) :
    MixedDatum.levelOrbit M (modularAction γ δ '' W) = MixedDatum.levelOrbit M W := by
  refine (orbit_is_invariant_family a h ?_).antisymm ?_
  · rintro _ ⟨z, c, rfl⟩
    exact ⟨γ, u, δ, v, z, c, rfl⟩
  · rintro _ ⟨γ', u', δ', v', z, c, rfl⟩
    have w := mul_mem u' (inv_mem u)
    refine ⟨_, w, _, mul_mem v' (inv_mem v), _, ⟨z, c, rfl⟩,
      .symm ((modular_action_comp a (MixedShimura2.fixes_low_of_mem_level_group a.l u) (MixedShimura2.fixes_low_of_mem_level_group a.l w) _ _ (h c)).trans ?_)⟩
    rw [inv_mul_cancel_right, inv_mul_cancel_right]; rfl
theorem locus_mono (h : l ≤ l') (p : B.P r) : pairedLocus l p ⊆ pairedLocus l' p := fun _ u => ⟨MixedShimura2.locus_mono h.1 _ u.1, u.2.1, PrimeFiltrationFamily.lie_image_span_mono h.2 u.2.2⟩
theorem exists_admissible_locus_in_saturation (a : OptimalSubvarietyInputs) (t : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (base_ad_cube_mul_vec : 3 ∣ M) (h : IsAdmissibleExtension l q) (u : p ∈ MixedDatum.levelOrbit M (pairedLocus l q)) :
    ∃ l', (IsAdmissibleExtension l' p ∧ pairedLocus l' p ⊆ MixedDatum.levelOrbit M (pairedLocus l q)) ∧ ∀ 𝔲, MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 → MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l'.1 := by
  obtain ⟨γ, g1, δ, g2, z, hz, rfl⟩ := u
  obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ (MixedShimura2.fixes_low_of_mem_level_group a.l g1) δ (LinearGroup.roundedWeight_le_scaled base_ad_cube_mul_vec g2)
  obtain ⟨l', powAct, -, -, hEstimate13⟩ := t2 l
  obtain ⟨n, k⟩ := ((l1 g r B).2 l q).1 h
  obtain ⟨n', e, -⟩ := (((l1 g r B).2 l q).2 n).2.2.1 z hz
  obtain ⟨-, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both, -⟩ := hEstimate13 z n'
  refine ⟨l', ⟨zilber_pink_of_orthogonal_to_both ((k z).1 hz), all_statements_of_orthogonal_to_both.ge.trans ?_⟩, (MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l (MixedShimura2.fixes_low_of_mem_level_group a.l g1) powAct).2.1⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨γ, g1, δ, g2, w, e.le hw, rfl⟩

theorem transcendence_assembly (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) : SchemeSpecializationReduction := by
  intro powAct t gatherAt l1 _ _ fx _ _ al hAlg cm S mk g
  refine MixedShimura2.EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (al g) (mk g))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, al, mk⟩ r 𝔲 𝒟 base_ad_cube_mul_vec B
  obtain ⟨hBase, az⟩ := (S.C B.D).base M M0 base_ad_cube_mul_vec
  replace al := al r 𝔲 𝒟 base_ad_cube_mul_vec B _ _ _ hBase
  obtain ⟨ζ₁, hZetaSpec, mk⟩ := mk r 𝔲 𝒟 base_ad_cube_mul_vec B
  obtain ⟨scalar, z0, hScalarIntegral⟩ := exists_algebraic_fixing_pair (MixedShimura2.mem_algebraic_numbers_iff.1 (MixedShimura2.exp_inv_two_sq_mem_algebraic_numbers M0)) az
  obtain ⟨ζ, z, f⟩ := exists_algebraic_fixing_pair z0 hZetaSpec
  have b := a.b.hMLeB2 g r M c 𝒯 hg
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, IsAdmissibleExtension l p → TorsionMatrixCompatibility l p := fun h => ((L2 _ _).1 h).1
  have hSubsetX2 : ∀ {l : B.L r} {p}, IsAdmissibleExtension l p → pairedLocus l p ⊆ B.X r := fun h => ((L2 _ _).2 (no h)).2.1
  have hLevelSubsetX : ∀ {l : B.L r} {p}, IsAdmissibleExtension l p → MixedDatum.levelOrbit M (pairedLocus l p) ⊆ B.X r := fun h _ u =>
    let ⟨_, k, _⟩ := exists_admissible_locus_in_saturation a t l1 base_ad_cube_mul_vec h u
    hSubsetX2 k.1 ((L2 _ _).2 (no k.1)).1
  refine ⟨ζ, z, ?_, ?_, fun p hp => ⟨⟨⟨_, p, (L1 p hp).1, le_sup_right, rfl⟩, mem_orbit_hull ((L2 _ _).2 (no (L1 p hp).1)).1⟩, ?_⟩,
    fun σ s p hp => ?_, fun N => ?_⟩
  · obtain ⟨𝔭, hp, h⟩ := (a.l.hMatrixInput g r).2.1
    obtain ⟨τ, hτ⟩ := (a.G.f.hCoefficientNorm g).2.2.2
    have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.hSymmetricInput g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
    have A : ∀ p ∈ B.X r, IsAdmissibleExtension (𝔭, ⊤) p := fun p u => ⟨(h p.1 u.1).1, paired_point_mem_domain u, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩
    exact ⟨_, _, A _ m, fun Y u => (hp Y).2 ((L1 _ m).2.1.1.2.1 Y u),
      Set.Subset.antisymm (fun p u => mem_orbit_hull ((((L2 _ _).1 (A _ m)).2 p).2 (A p u))) (hLevelSubsetX (A _ m))⟩
  · rintro _ ⟨l, q, h, u, rfl⟩
    obtain ⟨N, hN⟩ := exists_common_monomial_degree 𝒟
    have cc : ∀ k, ContinuousOn (fun T => MixedShimura2.co M T k) (MixedShimura2.siegelBlockMatrices g r) := fun k T v =>
      (((a.b.hB1 g r).1 T v).2.2.1 _).continuousAt.continuousWithinAt
    refine ⟨(al l q (no h) u).1, algebraic_theta_of_dense_ratios a.G.f.hBinaryInput (fun i => ContinuousOn.mul (continuousOn_finset_prod _ fun k _ =>
      ((cc k).comp continuousOn_fst fun p v => (hLevelSubsetX h v).1).pow _)
      (((x.holomorphic_axioms_of_frame B.D).2.1 _ (hBase.holomorphic i.2).1).1.comp continuousOn_snd fun p v => (hLevelSubsetX h v).2))
      (fun p v => tensor_product_ne_zero (𝒟.discriminant_ne_zero_of_adjoint (hLevelSubsetX h v).1) (hBase.model.ne _ (hLevelSubsetX h v).2)) fun p v => ?_⟩
    obtain ⟨l', k, -⟩ := exists_admissible_locus_in_saturation a t l1 base_ad_cube_mul_vec h v
    refine closure_mono (fun w m => ?_) (hAlg g r B M c 𝒯 hg l' p k.1)
    refine ⟨k.2 m.1, fun i j => ?_⟩
    obtain ⟨o, ho⟩ := (b.off w.1 m.1.1.1).2 none
    exact (product_coordinate_ratio (x := 𝒟.θ w.1) (x' := (S.C B.D).θ M w.2) j i).symm ▸
      mul_mem (homogeneous_monomial_ratio_mem hN (Function.ne_iff.2 ⟨_, ho⟩) m.2.1 _ _) (cm _ _ M _ M0 base_ad_cube_mul_vec m.2.2 _ _)
  · rintro _ ⟨⟨l, q, h, u, rfl⟩, m⟩
    obtain ⟨l', k, k'⟩ := exists_admissible_locus_in_saturation a t l1 base_ad_cube_mul_vec h m
    exact orbit_is_invariant_family a (hSubsetX2 h) ((locus_mono (l := specialHull 𝔲 p) ⟨sup_le (k.1.1.partner_le a.l) (k' 𝔲 u), sInf_le k.1.2.2⟩ p).trans k.2)
  · obtain ⟨s1, s2⟩ := hScalarIntegral σ (f σ s).1
    obtain ⟨T, u, m, c1⟩ := a.b.hThetaSum g r M M0 hg.is_galois_of_algebraic_alg_closed σ s1 p.1 hp.1
    obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 base_ad_cube_mul_vec s2
    obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
    have c0 := product_theta_conjugacy 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
    obtain ⟨w, n⟩ := (mk σ (f σ s).2 p hp).2 _ c0
    have k1_2 := (L1 p hp).2.2.2
    have k2 := (L1 _ c0.2.1).2.2.2
    rw [(a.b.reductionBound g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (powAct S B.E σ _ _ w n).1, ← k1_2] at k2
    exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel k2).trans
      (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
  · obtain ⟨c', F, c0, hFSpec, gatherAt⟩ := gatherAt g r B
    choose 𝒩 localSets hNeighborhood using fun p : IntGL B.E.n × B.D.NilpotentConeData => (fx g r B).2 p.1 p.2 c' N c0
    obtain ⟨s, hs⟩ := b.fin
    have hIndexFinite := ((x.idx B.D).1 M M0).2
    refine ((s.finite_toSet.prod ((Set.finite_range fun k : _ ⧸ (B.D.level2 M).subgroupOf (B.D.level2 1) => k.out.1).prod
      (hFSpec.biUnion fun p _ => localSets p))).image fun k => MixedDatum.levelOrbit M (modularAction k.1⁻¹ k.2.1⁻¹ '' {z | IsAdmissibleExtension k.2.2 z})).subset ?_
    rintro _ ⟨-, l, q, h, sz, rfl⟩
    obtain ⟨γ, g1, δ, g2, k, k1_2, k2⟩ := gatherAt q (hSubsetX2 h ((L2 _ _).2 (no h)).1)
    obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ g1 δ g2
    obtain ⟨l', -, -, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := t2 l
    obtain ⟨-, all_statements_of_orthogonal_to_both, hRightCondition, -⟩ := zilber_pink_of_orthogonal_to_both q (no h)
    obtain ⟨γ', hGammaComp, hGammaPrimeComp, hGammaSizeBound⟩ := (hs γ g1).2
    have hQuotientRel := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := (B.D.level2 M).subgroupOf (B.D.level2 1))
      (QuotientGroup.mk ⟨δ, LinearGroup.roundedWeight_le_scaled (one_dvd 3) g2⟩))
    refine ⟨(γ', _, l'), ⟨hGammaComp, ⟨QuotientGroup.mk ⟨δ, LinearGroup.roundedWeight_le_scaled (one_dvd 3) g2⟩, rfl⟩, Set.mem_biUnion k1_2 ((hNeighborhood k l' _ k2 (hEstimate13 N sz)).1 (all_statements_of_orthogonal_to_both h))⟩,
      .trans (congrArg _ ?_) (orbit_image_eq a (hSubsetX2 h) hGammaSizeBound hQuotientRel)⟩
    rw [show {z | IsAdmissibleExtension l' z} = modularAction γ δ '' pairedLocus l q from hRightCondition ▸ Set.ext fun z => (((L2 _ _).1 (all_statements_of_orthogonal_to_both h)).2 z).symm, Set.image_image]
    exact Set.image_congr fun z u => modular_action_comp a g1 (MixedShimura2.fixes_low_inv a.l hGammaPrimeComp) _ _ (hSubsetX2 h u)
end MixedShimura3.ThetaConjugacy
