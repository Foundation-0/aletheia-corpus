/- Reading edition
Shows that homogeneous substitution multiplies form weights and combines bounded
polynomial specialization with model and coordinate hypotheses to obtain iterated
Ackermann estimates.
-/

import P.SpecialPoints.O.OptimalSetHeightBoundStatements
import P.SpecialPoints.P.ProjectiveConeZeroLoci
import P.SpecialPoints.L.LieFrameReductionArguments
import P.SpecialPoints.F.FormsClosureAndOrbitTransfer
import P.SpecialPoints.D.DefinabilityOverCountableFields
import P.SpecialPoints.I.ImportedThetaModelComparison
import P.SpecialPoints.A.AckermannIterationScaleCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Q.H
open PureShimura2 MvPolynomial PureShimuraBounds2.K PureShimuraBounds2.termModel PureShimuraBounds2.B.LayeredIndex PureShimuraBounds2.B.FormAlgebra Set Setup6
variable {D : Datum2} {r N k j : ℕ} {θ : Fin r → Frame2 D.L D.y₀ → ℂ} {Γ : Subgroup (IntGL D.n)} {η : ℂ}

theorem is_form_homogeneous_eval (h : ∀ i, IsForm2 D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    IsForm2 D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, θ i ^ m i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => isForm_add) isForm_zero fun m a => ?_
  have := isForm_mul (k := 0) (f := fun _ => P.coeff m) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff m‖ ^ 2,
    fun _ _ _ => by simp⟩ (isForm_prod Finset.univ fun i => isForm_pow (h i) (m i))
  rwa [zero_add, ← Finset.mul_sum, ← Finsupp.degree_eq_sum, show m.degree = j from
    by_contra fun n => mem_support_iff.1 a (p.coeff_eq_zero n)] at this
theorem polynomial_size_mono3 {σ : Type} {P : MvPolynomial σ ℤ} (h : SizeAtMost2 k P) (l : k ≤ N) : SizeAtMost2 N P := ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
theorem hDegLe4 : MonotoneWithAckermannLowerBound ackermannBound2 := ⟨fun _ _ h => J.ack_monotone_arg 20 (Nat.add_le_add_right h 9), fun R => (J.ack_iterate_le_next_level 6 9 R).trans (ack_mono_left _ (by decide))⟩
theorem scaledBoxBudget : ScaleAtLeast65536 (ackermannBound2 k) := le_trans (by decide) (J.iteration_count_le_ack (m := 19) (i := 3) (by decide) (by decide) _)
theorem A_mono_right2 (h : k ≤ N) : A j k ≤ A j N := (J.ack_monotone_arg 6).iterate j h
attribute [local irreducible] A ackermannBound2
theorem coordinate_eq_one_of_equiv (b : ScaleAtLeast65536 N) {x x' : Fin r → ℂ} (e : Eqv complexEquality N () x () x') {i : Fin r} (h : x i = 1) : x' i = 1 := by
  have := e (X (i, ())) (C 1) (poly_bound_X (le_trans (by decide) b) _) (AlgebraicHeight.boundedPoly_C (LatticeExpressionJoinBound.height_bound_one b))
  rw [ev, ev, ev, ev, eval_X, eval_X, eval_C, eval_C] at this
  exact this.1 h
theorem bounded_specialization_none (b : ScaleAtLeast65536 N) (c : r + 1 ≤ N) (a : flagWeightsSatisfy N η) {P : MvPolynomial (Option (Fin r)) ℂ} (h : productCoeff N P) :
    ∃ Q, productCoeff (A 1 N) Q ∧ ∀ x, eval x Q = eval (fun o => o.elim η x) P := by
  have l : 1 ≤ N := le_trans (by decide) b
  have p1 : ArithmeticCompatibleForms ℂ N fun (x : Fin r → ℂ) (o : Option (Fin r)) => o.elim η x := by
    rintro ⟨_ | i, _⟩
    · refine ⟨C η, AlgebraicHeight.boundedPoly_C a, fun _ => ?_⟩
      rw [ev, eval_C]; rfl
    · refine ⟨X (i, ()), poly_bound_X l _, fun _ => ?_⟩
      rw [ev, eval_X]; rfl
  have p2 : ArithmeticCompatibleForms ℂ N fun v : Option (Fin r) → ℂ => eval v P := fun _ => by
    refine ⟨rename (fun i => (i, ())) P, productCoeff_rename2 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h, fun v => ?_⟩
    exact (eval_rename (fun i => (i, ())) (fun p : Option (Fin r) × Unit => v p.1) P).symm
  obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := (everyAtom.right_base_of_compatible_forms ℂ _ _ N b (((complex_dimension_pi_eq_card _).trans (Fintype.card_fin r)).trans_le (le_self_add.trans c))
    (((complex_dimension_pi_eq_card _).trans (by simp)).trans_le c)).2.2.2.2.1 ℂ _ _ p1 p2 ()
  exact ⟨rename (Prod.fst : Fin r × Unit → Fin r) Q, productCoeff_rename2 (standardProductBasis l) (fun _ _ e => Prod.ext e rfl) cartanForm_map_one, fun x =>
    (eval_rename (Prod.fst : Fin r × Unit → Fin r) x Q).trans (complement_mul_add x).symm⟩
theorem exists_bounded_polynomial_specialization (b : ScaleAtLeast65536 N) (c : r ≤ N) (a : flagWeightsSatisfy (A 2 N) η) {P : MvPolynomial (Option (Fin r)) ℤ} (h : SizeAtMost2 N P) :
    ∃ Q, productCoeff (A 3 N) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P :=
  (bounded_specialization_none (hundred_le_lam b) (Setup6.ad (j := 1) b (standardProductBasis c) (constantLift b (by decide))) a (polynomial_bound_mono2 (Closure3.Coordinates3.complex_coeff_bound_of_integer_size b h) (standardProductBasis le_rfl))).imp fun _ q =>
    ⟨polynomial_bound_mono2 q.1 A_comp_eq_add.le, fun x => (q.2 x).trans (eval_map _ _ _)⟩
theorem logDeriv2 {n κ R : ℕ} (b : ScaleAtLeast65536 R) (c : n ≤ R) (l : κ ≤ R) : SampleDomain n κ (A 3 R) 1 * A 4 R ≤ A 9 R :=
  segmentProfile b ((U.isDefinedAtLevel.slot_degree_mono _ _).trans ((ack_le_ack (by decide) (Setup6.ad (j := 6) b (Setup6.ad b (Setup6.ad b (ack_iterate_mono_index (by decide)) (constantLift b (by decide))) (standardProductBasis l))
    (Setup6.ad b (Setup6.scale2 b (standardProductBasis c) (constantLift b (by decide))) (constantLift b (by decide))))).trans_eq A_succ_eq.symm)) (ack_iterate_mono_index (by decide))
variable (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion) (n1 : Siegel2.F.hNPos4)
include lv fr ho coordForm exists_bezout_on_zero_locus n1
theorem htSpec {M s : ℕ} {ζ : ℂ} (scaleChain : D.n ≤ s) (M0 : 0 < M) (normExponent : ImportedModel D.L D.y₀ θ M (ackermannBound2 s) ζ)
    (rowSchedule : UniformCoordinateBounds D.L D.y₀ θ M ζ (SampleDomain D.n (ackermannBound2 (ackermannBound2 s))) (ackermannBound2 (ackermannBound2 s))) (eq : Eqns2 D.L D.y₀ θ M fun ω => ackermannBound2 (ω + s)) :
    EffectiveOptimalSubvarietyBounds D.L D.y₀ θ M fun b => ackermannBound2^[12] (b + s) := fun Γ u v V c b z => by
  obtain ⟨d, d0, hDCondition, up', -⟩ := HasLocalProductExpansion.termModel.hAuxHeight lv fr ho (Γ := D.level2 M) (u.trans v)
  obtain ⟨k, -, -, f1, -⟩ := normExponent.form
  choose φ p1 p2 using fun i => up' _ _ (f1 i)
  obtain ⟨φ, rfl⟩ : ∃ Θ : Vec2 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have hDPowNeZero := fun y F h => pow_ne_zero k (d0 y F h)
  have hPhiFrameEq : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → φ y = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have cn : ∀ W ⊆ D.X, cone2 D.L D.y₀ θ W = natSmulCancels φ W := fun W w => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (hDPowNeZero y F h), by rw [hPhiFrameEq y F h, smul_smul, div_mul_cancel₀ _ (hDPowNeZero y F h)]; exact e⟩,
      fun ⟨y, a, s, s0, e⟩ => (hDCondition y (w a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero s0 (hDPowNeZero y F h), by rw [e, hPhiFrameEq y F h, smul_smul]; rfl⟩⟩
  have c0 : ∀ y ∈ D.X, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ cone2 D.L D.y₀ θ {y}, p x) ↔ ∀ s : ℂ, s ≠ 0 → p (s • φ y) := fun y a p => by
    rw [cn _ (singleton_subset_iff.2 a)]
    exact ⟨fun h s s0 => h _ ⟨y, rfl, s, s0, rfl⟩, by rintro h _ ⟨_, rfl, s, s0, rfl⟩; exact h s s0⟩
  have c1 : ∀ 𝒢, {y ∈ hermitianDomain2 D.L D.y₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone2 D.L D.y₀ θ {y}, eval x P = 0} = scaledOrbitSet D.X φ 𝒢 := fun 𝒢 =>
    Set.ext fun y => and_congr_right fun a => forall₂_congr fun P _ => c0 y a _
  have cl : ∀ 𝒢, Closed2 D.L D.y₀ (D.level2 M) (scaledOrbitSet D.X φ 𝒢) := fun 𝒢 => by
    refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (θ · B) (homogeneousComponent n P)}, ?_, Set.ext fun y =>
      and_congr_right fun a => ⟨fun h => ?_, fun h P p => (joinedRays P _).2 fun n l => (hDCondition y a).elim fun F w => ?_⟩⟩
    · rintro _ ⟨P, -, n, -, rfl⟩
      exact ⟨_, is_form_homogeneous_eval f1 (homogeneousComponent_isHomogeneous n P)⟩
    · rintro _ ⟨P, p, n, l, rfl⟩ F w
      have := (joinedRays P _).1 (h P p) n l
      rw [hPhiFrameEq y F w, MixedShimura2.toFiltration_smul2 (homogeneousComponent_isHomogeneous n P)] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (hDPowNeZero y F w))
    · rw [hPhiFrameEq y F w, MixedShimura2.toFiltration_smul2 (homogeneousComponent_isHomogeneous n P)]
      exact mul_eq_zero_of_right _ (h _ ⟨P, p, n, l, rfl⟩ F w)
  have hExistsRepresentation : ∀ W, Closed2 D.L D.y₀ (D.level2 M) W → ∃ 𝒢, W = scaledOrbitSet D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := (rowSchedule _ le_rfl (u.trans v) W w).1; ⟨𝒢, e.trans (c1 𝒢)⟩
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
  obtain ⟨a1, a2, a3⟩ := (rowSchedule Γ u v _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (weight_mono3 az (ack_iterate_mono_index (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := logDeriv2 B (scaleChain.trans (by omega)) hAckMonoBound
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((hAckALeTripleIterate 9 (by decide)).trans ((standardProductBasis le_rfl).trans (hAIterateBound 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, hFamilyCondition, rfl⟩ := zc N _ S BN (rR.trans hRLeTripleIterate) ((hDegLe4.mono (Setup6.ad B (Setup6.scale2 B o (standardProductBasis hAckMonoBound)) (standardProductBasis (by omega)))).trans (hAckALeTripleIterate 11 (by decide)))
    ((eq Γ u v S).1 _ s2)
  have ar := admissible_of_index lv M0 u v
  obtain ⟨T, -, q⟩ := exists_descent_data_of_normal_subgroup lv coordForm exists_bezout_on_zero_locus (cut_out_orbit_transfer lv fr) (PureShimuraBounds2.F.index lv M0) (Γ := Γ) (let ⟨_, T, t, h⟩ := PureShimuraBounds2.F.index (D := D) lv M0
    ⟨ar.1, T, t, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩) u (PureShimuraBounds2.F.norm2 lv)
  let := arithmeticMulAction D.n
  have i : scaledOrbitSet D.X φ 𝒱 ∩ scaledOrbitSet D.X φ 𝒮 = scaledOrbitSet D.X φ (𝒱 ∪ 𝒮) := Set.ext fun y =>
    ⟨fun h => ⟨h.1.1, fun P p => p.elim (h.1.2 P) (h.2.2 P)⟩, fun h => ⟨zeroLocus_antitone subset_union_left h, zeroLocus_antitone subset_union_right h⟩⟩
  have A_mono_right2 : A 3 R ≤ A 3 N := A_mono_right2 hRLeTripleIterate
  have dX : coeffBound2 (A 3 N) (· ∈ natSmulCancels φ D.X) := by
    obtain ⟨𝓔, 𝓧, hEquationBounds, hEquationDescription⟩ := normExponent.eqn
    have : ∀ {x x' : Fin r → ℂ}, Eqv complexEquality (A 3 N) () x () x' → ∀ P ∈ 𝓔 ∪ 𝓧,
        aeval (fun o => o.elim ζ x) P = 0 ↔ aeval (fun o => o.elim ζ x') P = 0 := fun e P p =>
      let ⟨_, a, b⟩ := exists_bounded_polynomial_specialization B rR az (polynomial_size_mono3 (hEquationBounds P p) hIterateLower); b _ ▸ b _ ▸ eval_eq_zero_iff_of_equiv (constantLift BN (by decide)) e (polynomial_bound_mono2 a A_mono_right2)
    rw [← cn _ le_rfl, show cone2 D.L D.y₀ θ D.X = _ from hEquationDescription]
    exact fun _ _ _ _ e h => ⟨fun P p => (this e P (.inl p)).1 (h.1 P p), h.2.imp fun P a => ⟨a.1, mt (this e P (.inr a.1)).2 a.2⟩⟩
  have hWConsequence := (eq Γ u v _).2 _ W w s1
  have hOrbitSubsetInter := subset_inter ((gammaOrbit_mono inter_subset_left).trans (q.inv c)) ((gammaOrbit_mono inter_subset_right).trans (q.inv ((exists_bezout_on_zero_locus D Γ ar).2.2.1 _ s1.1.1).1))
  rw [i] at hWConsequence hOrbitSubsetInter
  have hIntersectionEstimate := definable_maximal_component cl hExistsRepresentation q (hundred_le_lam BN) (standardProductBasis (rR.trans hRLeTripleIterate)) dX (fun P p => p.elim (fun p => polynomial_bound_mono2 (v1 P p) A_mono_right2) (hFamilyCondition P)) hOrbitSubsetInter hWConsequence
  rw [A_comp_eq_add] at hIntersectionEstimate
  obtain ⟨𝒲, hWSetEq⟩ := hExistsRepresentation W (q.permutationTags w.1.1)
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
    have hWCountable : W.Countable := by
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
      ⟨⟨y, hYMemW, _, mul_ne_zero (inv_ne_zero o) t0, smul_smul _ _ _⟩, inv_mul_cancel₀ o⟩).2 ((hWCountable.image fun y => (φ y j)⁻¹ • φ y).mono (by
        rintro _ ⟨⟨y, a, s, -, rfl⟩, e⟩
        exact ⟨y, a, congrArg (· • φ y) (eq_inv_of_mul_eq_one_left e).symm⟩))).1 (i, ())
    rw [div_eq_inv_mul]
    exact weight_mono3 this (A_comp_eq_add.le.trans (hAIterateBound 19 (by decide)))
theorem importedMixedShimuraHeightsProof (h : EffectiveImportedModelExistence) : EffectiveMixedShimuraModelForm := fun n L J M s m scaleChain M0 hMCondition l =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m scaleChain M0 hMCondition l; ⟨r, θ, ζ, a, b, c, htSpec (D := ⟨n, L, J, m⟩) lv fr ho coordForm exists_bezout_on_zero_locus n1 scaleChain.1 M0 a b c⟩

end PureShimuraBounds2.Q.H
