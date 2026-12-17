/- Reading edition
Relates closed sets and weight conditions for a subgroup and its principal congruence
intersection, then combines equation height and coordinate estimates.
-/

import P.SpecialPoints.O.OptimalSubsetFinitenessBounds
import P.SpecialPoints.H.HomogeneousFiberModelStatements
import P.SpecialPoints.H.HomogeneousFormsAndCoordinateEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Q.H
open PureShimura2 MvPolynomial PureShimuraBounds2.K PureShimuraBounds2.termModel PureShimuraBounds2.B.LayeredIndex PureShimuraBounds2.B.FormAlgebra Set Setup6
variable {D : Datum2} {r N k j : ℕ} {θ : Fin r → Frame2 D.L D.y₀ → ℂ} {Γ : Subgroup (IntGL D.n)} {η : ℂ}

attribute [local irreducible] A ackermannBound2
variable (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion) (n1 : Siegel2.F.hNPos4)
include lv fr coordForm exists_bezout_on_zero_locus
attribute [local instance] arithmeticMulAction in
theorem exists_congruence_level_comparison {M s : ℕ} (M0 : 0 < M) (h' : Index2 D.L D.y₀ Γ s) : ∃ T : Finset (IntGL D.n) × ℕ, DescentData Γ T.1 T.2 (Closed2 D.L D.y₀ (Γ ⊓ D.level2 M))
    (Closed2 D.L D.y₀ Γ) (IsSpecialSet D.L D.y₀ (Γ ⊓ D.level2 M)) (IsSpecialSet D.L D.y₀ Γ) (CutOutInWeight2 D.L D.y₀ (Γ ⊓ D.level2 M)) (CutOutInWeight2 D.L D.y₀ Γ) := by
  classical
  have n : ∀ γ ∈ Γ, ∀ β ∈ Γ ⊓ D.level2 M, γ * β * γ⁻¹ ∈ Γ ⊓ D.level2 M := fun γ g β u => Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem g (Subgroup.mem_inf.1 u).1) (inv_mem g), PureShimuraBounds2.F.norm2 lv γ (HasLocalProductExpansion.mem_level_one_of_isAut lv (h'.1 γ g)) β u.2⟩
  obtain ⟨i, h⟩ : ∃ i, Index2 D.L D.y₀ (Γ ⊓ D.level2 M) i := by
    obtain ⟨T, -, t⟩ := h'.2
    obtain ⟨-, T', -, t'⟩ := PureShimuraBounds2.F.index (D := D) lv M0
    obtain ⟨_, U, n1, hUCondition, -, -, hUConclusion⟩ := exists_subgroup_normalized_le_inf_coset_reps (H := D.level2 1) (fun γ g => t γ (HasLocalProductExpansion.isAut_unipotent_real lv g)) fun γ g => t' γ (HasLocalProductExpansion.isAut_unipotent_real lv g)
    exact ⟨_, fun γ g => h'.1 γ g.1, U, le_rfl, fun γ g => (hUConclusion γ (HasLocalProductExpansion.mem_level_one_of_isAut lv g)).imp fun _ a => ⟨a.1, n1 a.2, hUCondition a.2⟩⟩
  have l : Γ ⊓ D.level2 M ≤ Γ := inf_le_left
  generalize Γ ⊓ D.level2 M = N at *
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.level2 1 := fun γ g => HasLocalProductExpansion.mem_level_one_of_isAut lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := exists_bezout_on_zero_locus D N (B.LayeredIndex.admissible_of_index h)
  rw [← B.LayeredIndex.valClosure lv coordForm h] at a b c
  refine ⟨(T.filter (· ∈ Γ), i ^ 2), height_bound_of_offdiag lv coordForm exists_bezout_on_zero_locus h, height_bound_of_offdiag lv coordForm exists_bezout_on_zero_locus h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => cut_out_orbit_transfer lv fr D N Γ i _ _ h l le n k, B.LayeredIndex.inv2 lv coordForm h', HasLocalProductExpansion.special_iff_saturation_of_subgroup l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => smul_eq_of_inv_mul_mem (B.LayeredIndex.inv2 lv coordForm h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, hUProperty, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := HasLocalProductExpansion.exists_sub_image_domain lv (le g) u1
    exact ⟨U', v1, v2 ▸ hUProperty.image _, Eq.trans (Subset.antisymm (by
      rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
      exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [HasLocalProductExpansion.arithmeticAction_mul_apply, HasLocalProductExpansion.arithmeticAction_mul_apply, HasLocalProductExpansion.arithmetic_action_inv_apply2]; rfl⟩) (by
      rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [HasLocalProductExpansion.arithmeticAction_mul_apply, HasLocalProductExpansion.arithmeticAction_mul_apply, inv_inv]; exact HasLocalProductExpansion.arithmetic_action_inv_apply2 γ⁻¹ _⟩))
      (congrArg (orbitSet N) v2)⟩
include ho n1
theorem subgroup_bounds_of_equation_height (hRefine3 : ThetaEval.EquationHeightBound) {M s : ℕ} {ζ : ℂ} (scaleChain : D.n ≤ s) (M0 : 0 < M) (finiteIndex : Index2 D.L D.y₀ Γ s)
    (normExponent : ProjectiveModel2 D.L D.y₀ θ (Γ ⊓ D.level2 M) (ackermannBound2 s) ζ) (rowSchedule : ModelBound2 D.L D.y₀ θ Γ ζ (SampleDomain D.n (ackermannBound2 (ackermannBound2 s))) (ackermannBound2 (ackermannBound2 s)))
    (eq : orbitClosureBounds D.L D.y₀ θ M fun ω => ackermannBound2 (ω + ackermannBound2 s)) : optimalSubsetBounds D.L D.y₀ θ Γ fun b => ackermannBound2^[12] (b + s) := fun V c b z => by
  have v : Γ ≤ D.level2 1 := fun γ g => HasLocalProductExpansion.mem_level_one_of_isAut lv (finiteIndex.1 γ g)
  have ar := B.LayeredIndex.admissible_of_index finiteIndex
  obtain ⟨T, q⟩ := exists_congruence_level_comparison lv fr coordForm exists_bezout_on_zero_locus M0 finiteIndex
  obtain ⟨d, d0, hFrameRelation, up', -⟩ := HasLocalProductExpansion.termModel.hAuxHeight lv fr ho (Γ := Γ ⊓ D.level2 M) (inf_le_left.trans v)
  obtain ⟨k, -, -, f1, -⟩ := normExponent.form
  choose φ p1 p2 using fun i => up' _ _ (f1 i)
  obtain ⟨φ, rfl⟩ : ∃ Θ : Vec2 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have hDPowNeZero := fun y F h => pow_ne_zero k (d0 y F h)
  have hPhiFrameEq : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → φ y = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have cn : ∀ W ⊆ D.X, cone2 D.L D.y₀ θ W = natSmulCancels φ W := fun W w => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (hDPowNeZero y F h), by rw [hPhiFrameEq y F h, smul_smul, div_mul_cancel₀ _ (hDPowNeZero y F h)]; exact e⟩,
      fun ⟨y, a, s, s0, e⟩ => (hFrameRelation y (w a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero s0 (hDPowNeZero y F h), by rw [e, hPhiFrameEq y F h, smul_smul]; rfl⟩⟩
  have c0 : ∀ y ∈ D.X, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ cone2 D.L D.y₀ θ {y}, p x) ↔ ∀ s : ℂ, s ≠ 0 → p (s • φ y) := fun y a p => by
    rw [cn _ (singleton_subset_iff.2 a)]
    exact ⟨fun h s s0 => h _ ⟨y, rfl, s, s0, rfl⟩, by rintro h _ ⟨_, rfl, s, s0, rfl⟩; exact h s s0⟩
  have c1 : ∀ 𝒢, {y ∈ hermitianDomain2 D.L D.y₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone2 D.L D.y₀ θ {y}, eval x P = 0} = scaledOrbitSet D.X φ 𝒢 := fun 𝒢 =>
    Set.ext fun y => and_congr_right fun a => forall₂_congr fun P _ => c0 y a _
  have cl : ∀ 𝒢, Closed2 D.L D.y₀ (Γ ⊓ D.level2 M) (scaledOrbitSet D.X φ 𝒢) := fun 𝒢 => by
    refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (θ · B) (homogeneousComponent n P)}, ?_, Set.ext fun y =>
      and_congr_right fun a => ⟨fun h => ?_, fun h P p => (joinedRays P _).2 fun n l => (hFrameRelation y a).elim fun F w => ?_⟩⟩
    · rintro _ ⟨P, -, n, -, rfl⟩
      exact ⟨_, is_form_homogeneous_eval f1 (homogeneousComponent_isHomogeneous n P)⟩
    · rintro _ ⟨P, p, n, l, rfl⟩ F w
      have := (joinedRays P _).1 (h P p) n l
      rw [hPhiFrameEq y F w, MixedShimura2.toFiltration_smul2 (homogeneousComponent_isHomogeneous n P)] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (hDPowNeZero y F w))
    · rw [hPhiFrameEq y F w, MixedShimura2.toFiltration_smul2 (homogeneousComponent_isHomogeneous n P)]
      exact mul_eq_zero_of_right _ (h _ ⟨P, p, n, l, rfl⟩ F w)
  have hWRepresentation : ∀ W, Closed2 D.L D.y₀ (Γ ⊓ D.level2 M) W → ∃ 𝒢, W = scaledOrbitSet D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := hRefine3 _ _ _ _ _ _ _ _ _ W normExponent le_rfl w; ⟨𝒢, e.trans (c1 𝒢)⟩
  have zc : ∀ N a W, ScaleAtLeast65536 N → r ≤ N → a ≤ N → CutOutOverIntegers2 D.L D.y₀ θ a W → ∃ 𝒢, (∀ P ∈ 𝒢, productCoeff (A 3 N) P) ∧ W = scaledOrbitSet D.X φ 𝒢 := by
    rintro N a _ B c l ⟨η, ⟨P, p⟩, 𝓔, x, rfl⟩
    choose Q cartanForm_map_one complement_mul_add using fun G : 𝓔 => exists_bounded_polynomial_specialization B c (Closure3.Coordinates3.bounded_root_of_integer_equation B p.1 (polynomial_size_mono3 p.2.1 l) p.2.2) (polynomial_size_mono3 (x _ G.2) l)
    exact ⟨range Q, forall_mem_range.2 cartanForm_map_one, Eq.trans (by simp only [forall_mem_range, complement_mul_add, Subtype.forall]) (c1 _)⟩
  have le := le_ackermann_bound
  have hAckSLeAckSum : ackermannBound2 s ≤ ackermannBound2 (b + s) := hDegLe4.mono le_add_self
  have hAckMonoBound := hDegLe4.mono hAckSLeAckSum
  have B : ScaleAtLeast65536 (ackermannBound2 (ackermannBound2 (b + s))) := scaledBoxBudget
  have hSumLeDoubleAck : b + s ≤ ackermannBound2 (ackermannBound2 (b + s)) := (le _).trans (le _)
  have hIterateLower := (le _).trans hAckMonoBound
  have hAIterateBound : ∀ j, j ≤ 63 → A j (ackermannBound2^[3] (ackermannBound2 (ackermannBound2 (b + s)))) ≤ ackermannBound2^[12] (b + s) := fun j l =>
    (aLeM hDegLe4 (n := 7) l _).trans (Function.iterate_add_apply ackermannBound2 7 5 (b + s)).ge
  beta_reduce
  generalize ackermannBound2^[12] (b + s) = E, ackermannBound2 (ackermannBound2 (b + s)) = R at hAckMonoBound B hSumLeDoubleAck hIterateLower hAIterateBound ⊢
  have hAckALeTripleIterate : ∀ j, j ≤ 18 → ackermannBound2 (A j R) ≤ ackermannBound2^[3] R := fun j l => (hDegLe4.mono (aLeM hDegLe4 (n := 2) l R)).trans (Function.iterate_succ_apply' ackermannBound2 2 R).ge
  have hRLeTripleIterate : R ≤ ackermannBound2^[3] R := (standardProductBasis le_rfl).trans ((le _).trans (hAckALeTripleIterate 0 (by decide)))
  generalize ackermannBound2^[3] R = N at hAIterateBound hAckALeTripleIterate hRLeTripleIterate
  have BN : ScaleAtLeast65536 N := B.trans hRLeTripleIterate
  have rR := normExponent.card.trans hIterateLower
  obtain ⟨P₀, z0, hPolynomialBound, hPolynomialRelation⟩ := normExponent.alg
  obtain ⟨𝒱, v1, rfl⟩ := zc R b V B rR (by omega) z
  obtain ⟨K, g1, -, g2⟩ := U.isDefinedAtLevel.exists_countable_field_bounded everyAtom.kerFixedField (hundred_le_lam (j := 3) B)
  rw [A_comp_eq_add] at g1
  have az := Closure3.Coordinates3.bounded_root_of_integer_equation B z0 (polynomial_size_mono3 hPolynomialBound hIterateLower) hPolynomialRelation
  obtain ⟨a1, a2, a3⟩ := (rowSchedule _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (weight_mono3 az (ack_iterate_mono_index (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := logDeriv2 B (scaleChain.trans (by omega)) hAckMonoBound
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((hAckALeTripleIterate 9 (by decide)).trans ((standardProductBasis le_rfl).trans (hAIterateBound 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, hFamilyBound, eZ⟩ := zc N _ (orbitSet (D.level2 M) S) BN (rR.trans hRLeTripleIterate) ((hDegLe4.mono (Setup6.ad B (Setup6.scale2 B o (standardProductBasis hAckMonoBound)) (standardProductBasis hIterateLower))).trans (hAckALeTripleIterate 11 (by decide)))
    ((eq Γ ar S).1 _ s2)
  let := arithmeticMulAction D.n
  have i : scaledOrbitSet D.X φ 𝒱 ∩ scaledOrbitSet D.X φ 𝒮 = scaledOrbitSet D.X φ (𝒱 ∪ 𝒮) := Set.ext fun y =>
    ⟨fun h => ⟨h.1.1, fun P p => p.elim (h.1.2 P) (h.2.2 P)⟩, fun h => ⟨zeroLocus_antitone subset_union_left h, zeroLocus_antitone subset_union_right h⟩⟩
  have hAThreeMono : A 3 R ≤ A 3 N := A_mono_right2 hRLeTripleIterate
  have dX : coeffBound2 (A 3 N) (· ∈ natSmulCancels φ D.X) := by
    obtain ⟨𝓔, 𝓧, hEquationBounds, hEquationDescription⟩ := normExponent.eqn
    have : ∀ {x x' : Fin r → ℂ}, Eqv complexEquality (A 3 N) () x () x' → ∀ P ∈ 𝓔 ∪ 𝓧,
        aeval (fun o => o.elim ζ x) P = 0 ↔ aeval (fun o => o.elim ζ x') P = 0 := fun e P p =>
      let ⟨_, a, b⟩ := exists_bounded_polynomial_specialization B rR az (polynomial_size_mono3 (hEquationBounds P p) hIterateLower); b _ ▸ b _ ▸ eval_eq_zero_iff_of_equiv (constantLift BN (by decide)) e (polynomial_bound_mono2 a hAThreeMono)
    rw [← cn _ le_rfl, show cone2 D.L D.y₀ θ D.X = _ from hEquationDescription]
    exact fun _ _ _ _ e h => ⟨fun P p => (this e P (.inl p)).1 (h.1 P p), h.2.imp fun P a => ⟨a.1, mt (this e P (.inr a.1)).2 a.2⟩⟩
  have hIntersectionCondition : Comp2 D.L D.y₀ Γ W (_ ∩ orbitSet (D.level2 M) S) := (eq Γ ar S).2 _ W w s1
  have hSubsetInter := subset_inter ((gammaOrbit_mono inter_subset_left).trans (q.inv c)) ((gammaOrbit_mono inter_subset_right).trans (show hbMem Γ (orbitSet (D.level2 M) S) ⊆ orbitSet (D.level2 M) S by
    rintro _ ⟨γ, g, x, h, rfl⟩
    exact gammaOrbit_mono (W := act2 γ '' S) (fun _ ⟨y, a, e⟩ => q.inv ((exists_bezout_on_zero_locus D Γ ar).2.2.1 _ s1.1.1).1 ⟨γ, g, y, a, e.symm⟩)
      ((HasLocalProductExpansion.action_image_saturation_of_normal (PureShimuraBounds2.F.norm2 lv) (v g) S).le ⟨x, h, rfl⟩)))
  rw [eZ, i] at hIntersectionCondition hSubsetInter
  have hIntersectionEstimate := definable_maximal_component cl hWRepresentation q (hundred_le_lam BN) (standardProductBasis (rR.trans hRLeTripleIterate)) dX (fun P p => p.elim (fun p => polynomial_bound_mono2 (v1 P p) hAThreeMono) (hFamilyBound P)) hSubsetInter hIntersectionCondition
  rw [A_comp_eq_add] at hIntersectionEstimate
  obtain ⟨𝒲, hWSetEq⟩ := hWRepresentation W (q.permutationTags w.1.1)
  have hWSubsetX : W ⊆ D.X := hWSetEq.le.trans (sep_subset _ _)
  refine ⟨?_, fun d x hx i j => ?_⟩
  · have g := exists_finite_homogeneous_generators (hundred_le_lam BN) (standardProductBasis (rR.trans hRLeTripleIterate)) hIntersectionEstimate (mem_insert _ _)
    rw [A_comp_eq_add] at g
    have B' := hundred_le_lam (j := 25) BN
    obtain ⟨-, -, η, a1, -, -, a3, -⟩ := everyAtom.kerFixedField _ {z | flagWeightsSatisfy (A 25 N) z} B' fun _ h => h
    have e : A 1 (A 25 N) ≤ A 1 (A 25 N) := le_rfl
    have e' : A 9 (A 25 N) ≤ E := A_comp_eq_add.le.trans (hAIterateBound 34 (by decide))
    choose H h1 h2 using fun q : {f ∈ imageVanishingIdeal φ W | productCoeff (A 25 N) f} => exists_int_polynomial_same_zeros everyAtom.algebraic_height_properties a3 (R := E) ((Setup6.up (Setup6.ad B' e (standardProductBasis le_rfl))).trans e')
      ((Setup6.up (segmentProfile B' (toPoint2 B' e) (Setup6.up e))).trans e') q.2.2
    refine ⟨η, hSizeBound10 (weight_mono3 a1 ((Setup6.up e).trans e')), range H, forall_mem_range.2 h1, Eq.trans (Eq.trans ?_ (c1 {f ∈ imageVanishingIdeal φ W | productCoeff (A 25 N) f}).symm)
      (by simp only [forall_mem_range, h2, Subtype.forall])⟩
    exact ((subset_zeroLocus_of_le hWSubsetX le_rfl).trans (zeroLocus_antitone fun _ => And.left)).antisymm ((zeroLocus_subset_of_span g).trans ((zero_locus_subset_of_vanishing_ideal_le (coneIdeal_antitone hWSetEq.le)).trans hWSetEq.ge))
  · refine hSizeBound10 ?_
    rcases eq_or_ne (x j) 0 with o | o
    · rw [o, div_zero]; exact AlgebraicHeight.bounded_zero3 ((constantLift BN (by decide)).trans (hAIterateBound 0 (by decide)))
    obtain ⟨y, hYMemW, t, t0, rfl⟩ := (cn W hWSubsetX).le hx
    have height_bound_of_offdiag : W.Countable := by
      obtain ⟨n, hNWitness⟩ := exists_bezout_on_zero_locus D Γ ar
      have e : Subvariety2 D.L D.y₀ Γ = Siegel2.F.Subvariety2 D.X (HasLocalProductExpansion.adjugateTracePairing D Γ) := by
        unfold Subvariety2; rw [show Closed2 D.L D.y₀ Γ = _ from funext fun W => propext (coordForm D Γ v W)]; rfl
      have e' : dim D.L D.y₀ Γ = Siegel2.F.dim D.X (HasLocalProductExpansion.adjugateTracePairing D Γ) := by unfold dim chains2; rw [e]; rfl
      have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
      have : Countable (IntGL D.n) := Units.val_injective.countable
      have hYCondition := hNWitness.1 y (hWSubsetX hYMemW)
      have hOrbitSubsetW : {J' | ∃ γ ∈ Γ, J' = act2 γ y} ⊆ W := fun _ ⟨γ, g, e⟩ => q.inv w.1.1 ⟨γ, g, y, hYMemW, e⟩
      have hWCondition := w.1
      rw [e] at hYCondition hWCondition
      have hOrbitSubsetRange : {J' | ∃ γ ∈ Γ, J' = act2 γ y} ⊆ range fun γ => act2 γ y := fun _ ⟨γ, _, e⟩ => ⟨γ, e.symm⟩
      refine (countable_range _).mono (Subset.trans (by_contra fun k => ?_) hOrbitSubsetRange)
      have := ((n1 _ _ _ n).2.2.2.2 _ hYCondition).2 W hWCondition ⟨hOrbitSubsetW, k⟩
      rw [← e', d] at this
      exact Nat.not_lt_zero _ this
    have := ((ValuationMatrixBounds.complex_bounded_witness (hundred_le_lam (j := 14) BN) (S := fun x => x ∈ natSmulCancels φ W ∧ x j = 1) (((complex_dimension_pi_eq_card _).trans (Fintype.card_fin r)).trans_le
      (standardProductBasis (rR.trans hRLeTripleIterate))) (fun _ x _ x' e h => ⟨hIntersectionEstimate _ _ _ _ e h.1, coordinate_eq_one_of_equiv (hundred_le_lam BN) e h.2⟩) (x := ((t • φ y) j)⁻¹ • t • φ y)
      ⟨⟨y, hYMemW, _, mul_ne_zero (inv_ne_zero o) t0, smul_smul _ _ _⟩, inv_mul_cancel₀ o⟩).2 ((height_bound_of_offdiag.image fun y => (φ y j)⁻¹ • φ y).mono (by
        rintro _ ⟨⟨y, a, s, -, rfl⟩, e⟩
        exact ⟨y, a, congrArg (· • φ y) (eq_inv_of_mul_eq_one_left e).symm⟩))).1 (i, ())
    rw [div_eq_inv_mul]
    exact weight_mono3 this (A_comp_eq_add.le.trans (hAIterateBound 19 (by decide)))
theorem importedPureModelHeightsProof (hRefine3 : ThetaEval.EquationHeightBound) (h : existsModelWithBounds) : existsModelWithFullBounds := fun n L J M s m scaleChain M0 hMCondition l Γ finiteIndex =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m scaleChain M0 hMCondition l Γ finiteIndex
  ⟨r, θ, ζ, a, b, c, subgroup_bounds_of_equation_height (D := ⟨n, L, J, m⟩) lv fr ho coordForm exists_bezout_on_zero_locus n1 hRefine3 scaleChain.1 M0 finiteIndex a b c⟩

end PureShimuraBounds2.Q.H
