/- Reading edition
Combines equation bounds, principal model reduction, and ordered levels using polynomial
substitution estimates and growth inequalities for the Ackermann bound.
-/

import P.SpecialPoints.B.BoundedProjectiveInverseConstruction
import P.SpecialPoints.M.ModelPairAutomorphismTransfer
import P.SpecialPoints.C.CoordinateBoundsAcrossCongruenceLevels
import P.SpecialPoints.C.CountingBoundsAndCongruenceOrbits

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ProjectiveModelReduction.satisfiesChartEquations
open PureShimura2 MvPolynomial Closure3 PureShimuraBounds2.termModel PureShimuraBounds2.K Setup6 Q.H
open ThetaEval.CongruenceCountingBounds (aut_image_singleton_cone_eq aeval_option_comp_of_fix)

theorem total_degree_bind_le_mul {σ τ : Type} {R : ℕ} {P : σ → MvPolynomial τ ℂ} (h : ∀ i, (P i).totalDegree ≤ R) (H : MvPolynomial σ ℂ) :
    (bind₁ P H).totalDegree ≤ R * H.totalDegree := by
  conv_lhs => rw [H.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d m => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))) ?_)
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (le_totalDegree m)
theorem hCeilLe (x : ℕ) : A 9 (ackermannBound2 x) ≤ ackermannBound2 (x + 1) := by
  have : ∀ j m y, ack m (y + j) ≤ ack (m + j) y := fun j => j.rec (fun _ _ => le_rfl) fun j i m y =>
    (ack_succ_right_le_ack_succ_left m (y + j)).trans ((i _ y).trans_eq (by rw [Nat.add_right_comm, Nat.add_assoc m j]))
  exact (J.ack_iterate_le_next_level 6 9 _).trans ((this 9 7 _).trans ((ack_mono_left _ (by decide)).trans_eq (ack_succ_succ 19 (x + 9)).symm))
theorem ackermann_bound_add_one_le_of_lt {x y : ℕ} (h : x < y) : ackermannBound2 x + 1 ≤ ackermannBound2 y := ack_strictMono_right 20 (Nat.add_lt_add_right h 9)
attribute [local irreducible] A ackermannBound2
variable (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion) (n1 : Siegel2.F.hNPos4)
include lv fr ho
theorem exists_coordinates_eq_singleton_cone {D : Datum2} {r k : ℕ} {θ : Fin r → Frame2 D.L D.y₀ → ℂ} {Γ} (le : Γ ≤ D.level2 1) (h : ∀ i, IsForm2 D.L D.y₀ Γ k (θ i)) :
    ∃ φ, ∀ y ∈ D.X, cone2 D.L D.y₀ θ {y} = Closure3.natSmulCancels {y} φ := by
  obtain ⟨d, d0, hDenominatorSpec, up', -⟩ := HasLocalProductExpansion.termModel.hAuxHeight lv fr ho le
  choose φ _ p2 using fun i => up' _ _ (h i)
  have hDenominatorPowNeZero := fun y F h => pow_ne_zero k (d0 y F h)
  have hPhiEqSmulTheta : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → (φ · y) = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  refine ⟨fun y i => φ i y, fun y u => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, rfl, F, h, s, s0, e⟩
    exact ⟨_, rfl, _, div_ne_zero s0 (hDenominatorPowNeZero _ F h), by beta_reduce; rw [hPhiEqSmulTheta _ F h, smul_smul, div_mul_cancel₀ _ (hDenominatorPowNeZero _ F h)]; exact e⟩
  · rintro ⟨_, rfl, s, s0, e⟩
    exact (hDenominatorSpec _ u).elim fun F h => ⟨_, rfl, F, h, _, mul_ne_zero s0 (hDenominatorPowNeZero _ F h), by beta_reduce at e; rw [e, hPhiEqSmulTheta _ F h, smul_smul]; rfl⟩
include coordForm exists_bezout_on_zero_locus n1
theorem fin : ThetaTorsionAndClosedSubgroupBounds := fun hSubgroupInput hThetaConstruction hAuxiliaryBounds n L J M s m sl M0 hLevelCondition l Γ hFiniteIndex r' Θ hThetaSpec m₀ => by
  obtain ⟨R, hRBound, k, B, r, θ, ζ, 𝒬, hZetaSpec, hThetaAux, hPolynomialCoeffs, hPolynomialSpec⟩ := hThetaConstruction n L J M s m sl M0 hLevelCondition l Γ hFiniteIndex r' Θ hThetaSpec m₀
  obtain ⟨hAuxBound, el⟩ := hAuxiliaryBounds n L J M R m ⟨sl.1.trans k, fun a b c => (sl.2 a b c).trans (Int.ofNat_le.2 k)⟩ M0 hLevelCondition (l.trans k) r θ ζ hThetaAux
  have m1 : level2 L J M ≤ level2 L J 1 := fun _ u => HasLocalProductExpansion.mem_level_one_of_isAut (D := ⟨n, L, J, m⟩) lv (HasLocalProductExpansion.isAut_unipotent_real (M := M) lv u)
  obtain ⟨φ, c1⟩ := hThetaAux.form.elim fun _ u => exists_coordinates_eq_singleton_cone (D := ⟨n, L, J, m⟩) lv fr ho m1 u.2.2.1
  obtain ⟨Z, c2⟩ := hZetaSpec.form.elim fun _ u => exists_coordinates_eq_singleton_cone (D := ⟨n, L, J, m⟩) lv fr ho (inf_le_right.trans m1) u.2.2.1
  have hZMemFiber : ∀ y ∈ hermitianDomain2 L J, Z y ∈ cone2 L J Θ {y} := fun y u => (c2 y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
  have hEvalSmulPhi : ∀ y ∈ hermitianDomain2 L J, ∀ x ∈ cone2 L J Θ {y}, ∀ P ∈ 𝒬, ∃ t : ℂ, evalFamily4 P x = t • φ y := fun y u x w P p =>
    ((hPolynomialSpec y u x w).1 P p).elim (fun e => ⟨0, e.trans (zero_smul _ _).symm⟩) fun e => by
      obtain ⟨_, rfl, t, -, e⟩ := (c1 y u).le e
      exact ⟨t, e⟩
  have hc : ∀ j (G : MvPolynomial (Fin r) ℂ), (homogeneousComponent j G).IsHomogeneous j := homogeneousComponent_isHomogeneous
  have im : ∀ y ∈ hermitianDomain2 L J, ∀ G, (∀ x ∈ cone2 L J θ {y}, eval x G = 0) ↔
      ∀ P ∈ 𝒬, ∀ j ≤ G.totalDegree, ∀ x ∈ cone2 L J Θ {y}, eval (evalFamily4 P x) (homogeneousComponent j G) = 0 := fun y u G => by
    refine ⟨fun h P p j o x w => (hEvalSmulPhi y u x w P p).elim fun t e => ?_, fun h x w => ?_⟩
    · rw [e, MixedShimura2.toFiltration_smul2 (hc j G), (joinedRays G _).1 (fun s z => h _ ((c1 y u).ge ⟨y, rfl, s, z, rfl⟩)) j o, mul_zero]
    obtain ⟨P, p, a⟩ := (hPolynomialSpec y u _ (hZMemFiber y u)).2
    obtain ⟨t, e⟩ := hEvalSmulPhi y u _ (hZMemFiber y u) P p
    obtain ⟨_, rfl, s, z, rfl⟩ := (c1 y u).le w
    refine (joinedRays G _).2 (fun j o => ?_) s z
    have := h P p j o _ (hZMemFiber _ u)
    rw [e, MixedShimura2.toFiltration_smul2 (hc j G)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (e ▸ a)))
  have hZetaBounded : ProjectiveModel2 L J Θ (Γ ⊓ level2 L J M) (ackermannBound2 s) ζ := ⟨hZetaSpec.card.trans hRBound.le, hZetaSpec.form.imp fun _ u => ⟨u.1, u.2.1.trans hRBound.le, u.2.2⟩, hZetaSpec.ne,
    hZetaSpec.sep, hZetaSpec.alg.imp fun _ u => ⟨u.1, polynomial_size_mono3 u.2.1 hRBound.le, u.2.2⟩, hZetaSpec.eqn.imp fun _ => Exists.imp fun _ u => ⟨fun P p => polynomial_size_mono3 (u.1 P p) hRBound.le, u.2⟩⟩
  suffices h : _ ∧ _ from ⟨ζ, hZetaBounded, h.1, h.2, subgroup_bounds_of_equation_height (D := ⟨n, L, J, m⟩) lv fr ho coordForm exists_bezout_on_zero_locus n1 hSubgroupInput sl.1 M0 hFiniteIndex hZetaBounded h.1 h.2⟩
  have exists_injective_family_of_distinct_fibers : 65536 ≤ R := B
  refine ⟨fun V c => ⟨hSubgroupInput n L J r' Θ _ _ ζ Γ V hZetaSpec inf_le_left c, fun δ d e K e0 f z hFieldCondition => ?_⟩, fun Γ' a S => ⟨fun ω c => ?_, (el Γ' a S).2⟩⟩
  · have hCoeffsMemAdjoin := fun P p i d => IntermediateField.adjoin_simple_le_iff.2 z ((hPolynomialCoeffs P p i).2 d)
    have hThetaDescent : PeriodRepresentation L J θ (Γ ⊓ level2 L J M) Θ K R := ⟨hZetaSpec.form.imp fun _ u => ⟨u.2.1, u.2.2.1⟩, hZetaSpec.sep, fun σ fx y u => by
      obtain ⟨𝓔, 𝓧, -, eq⟩ := hZetaSpec.eqn
      have w := fun P x => aeval_option_comp_of_fix (ι := Fin r') σ (fx ζ z) x P
      obtain ⟨y₀, a, b⟩ := hZMemFiber y u
      have h0 := eq.le ⟨y₀, Set.singleton_subset_iff.2 u a, b⟩
      obtain ⟨y', u', b'⟩ : σ ∘ Z y ∈ cone2 L J Θ (hermitianDomain2 L J) := eq.ge ⟨fun P p => (w P _).trans (by rw [h0.1 P p, map_zero]),
        h0.2.imp fun P p => ⟨p.1, (w P _).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
      obtain ⟨x, hx, t, t0, e⟩ : σ ∘ Z y ∈ Closure3.natSmulCancels {y'} Z := (c2 y' u').le ⟨y', rfl, b'⟩
      rw [show x = y' from hx] at e
      obtain ⟨P, p, o⟩ := (hPolynomialSpec y u _ (hZMemFiber y u)).2
      obtain ⟨a, e1⟩ := hEvalSmulPhi y u _ (hZMemFiber y u) P p
      obtain ⟨b, e2⟩ := hEvalSmulPhi y' u' _ ⟨y', rfl, b'⟩ P p
      have hEvalMapSigma : evalFamily4 P (σ ∘ Z y) = σ ∘ evalFamily4 P (Z y) := funext fun i => by
        have : MvPolynomial.map σ.toRingHom (P i) = P i := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (fx _ (hCoeffsMemAdjoin P p i d))
        exact (congrArg (eval (σ ∘ Z y)) this.symm).trans ((eval_map _ _ _).trans (eval₂_comp σ.toRingHom (Z y) (P i)).symm)
      have a0 := (map_ne_zero σ).2 (left_ne_zero_of_smul (e1 ▸ o))
      have exists_injective_family_of_distinct_fibers : b ≠ 0 := fun v => o (_root_.funext fun i => σ.injective ((congrFun (hEvalMapSigma.symm.trans e2) i).trans (by simp [v])))
      refine ⟨_, u', (congrArg _ (c1 _ u)).trans ((aut_image_singleton_cone_eq σ (div_ne_zero exists_injective_family_of_distinct_fibers a0) (_root_.funext fun i => ?_)).trans (c1 _ u').symm),
        (congrArg _ (c2 _ u)).trans ((aut_image_singleton_cone_eq σ t0 e).trans (c2 _ u').symm)⟩
      have := congrFun (hEvalMapSigma.symm.trans e2) i
      rw [e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]
      exact (map_mul σ _ _).symm.trans this⟩
    obtain ⟨a1, a2, a3⟩ := FinitenessProof.CongruenceCountingBounds.boundedSet_mono hAuxBound (lt_of_lt_of_le (by omega) (le_ackermann_bound R)) (hDegLe4.mono hRBound.le) Γ
      ⟨hFiniteIndex.1, hFiniteIndex.2.imp fun _ t => ⟨t.1.trans k, t.2⟩⟩ V c r' Θ δ d e K e0 f z hThetaDescent hFieldCondition
    have hRMulBoundLe : ∀ e, (R : ℝ) * SampleDomain n (ackermannBound2 R) δ e ≤ SampleDomain n (ackermannBound2 (ackermannBound2 s)) δ e := fun e => by
      exact_mod_cast FinitenessProof.CongruenceCountingBounds.mul_le_count_bound_of_succ_le n δ e (le_ackermann_bound R) le_rfl (ackermann_bound_add_one_le_of_lt hRBound)
    have hBoundLe : ∀ e, (SampleDomain n (ackermannBound2 R) δ e : ℝ) ≤ SampleDomain n (ackermannBound2 (ackermannBound2 s)) δ e := fun e =>
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 (by omega))).trans (hRMulBoundLe e)
    have d0 := Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))
    refine ⟨a1, a2.trans (mul_le_mul_of_nonneg_right (hBoundLe e) d0), fun W o => ⟨?_, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q =>
      ⟨fun x m i => (q.1 x m i).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) d.cast_nonneg) (mul_le_mul_of_nonneg_right (hBoundLe 1) d.cast_nonneg) _), q.2⟩⟩⟩⟩
    obtain ⟨Y, ⟨𝒢, g1, g2⟩, c⟩ := (a3 W o).1
    refine ⟨Y, ⟨{H | ∃ G ∈ 𝒢, ∃ P ∈ 𝒬, ∃ j ≤ G.totalDegree, H = bind₁ P (homogeneousComponent j G)}, ?_, g2.trans (Set.ext fun y =>
      and_congr_right fun u => ⟨fun h => ?_, fun h G g => (im y u G).2 fun P p j o x w =>
        (MixedShimura2.eval_bind _ _ _).symm.trans (h _ ⟨G, g, P, p, j, o, rfl⟩ x w)⟩)⟩, c⟩ <;> rintro _ ⟨G, g, P, p, j, o, rfl⟩
    · refine ⟨(Nat.cast_le.2 ((total_degree_bind_le_mul (fun i => (hPolynomialCoeffs P p i).1.1) _).trans (Nat.mul_le_mul_left _ ((hc j G).totalDegree_le.trans o)))).trans ?_,
        mem_coeff_subring_iff.1 (bind_mem_coeff_subring (homogeneous_component_mem_subring j (mem_coeff_subring_iff.2 (g1 G g).2)) fun i => mem_coeff_subring_iff.2 (hCoeffsMemAdjoin P p i))⟩
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (g1 G g).1 R.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (hRMulBoundLe e) d0))
    · exact fun x w => (MixedShimura2.eval_bind _ _ _).trans ((im y u G).1 (h G g) P p j o x w)
  obtain ⟨η, ⟨P₀, p⟩, 𝓔, x, y⟩ := (el Γ' a S).1 ω c
  have E : A 9 (ackermannBound2 (ω + R)) ≤ ackermannBound2 (ω + ackermannBound2 s) := (hCeilLe _).trans (hDegLe4.mono (by omega))
  have hRLeAckermann : R ≤ ackermannBound2 (ω + R) := le_add_self.trans (le_ackermann_bound _)
  beta_reduce at p x ⊢
  generalize ackermannBound2 (ω + R) = N, ackermannBound2 (ω + ackermannBound2 s) = E' at E hRLeAckermann p x ⊢
  have BN : ScaleAtLeast65536 N := B.trans hRLeAckermann
  have B' := hundred_le_lam (j := 4) BN
  obtain ⟨-, -, ξ, a1, -, -, a3, -⟩ := everyAtom.kerFixedField _ {z | flagWeightsSatisfy (A 4 N) z} B' fun _ h => h
  have e : A 1 (A 4 N) ≤ A 1 (A 4 N) := le_rfl
  have e' : A 5 (A 4 N) ≤ E' := A_comp_eq_add.le.trans E
  refine ⟨ξ, hSizeBound10 (AlgebraicHeight.alg_bound_mono a1 ((Setup6.up e).trans e')), {H | SizeAtMost2 E' H ∧ ∀ v ∈ orbitSet (level2 L J M) S, ∀ x ∈ cone2 L J Θ {v},
    aeval (fun o => o.elim ξ x) H = 0}, fun _ => And.left, Set.ext fun v => ⟨fun h => ⟨(y.le h).1, fun H g => g.2 v h⟩, fun h =>
      y.ge ⟨h.1, fun G g => ?_⟩⟩⟩
  obtain ⟨G', g1, g2⟩ := exists_bounded_polynomial_specialization BN (hThetaAux.card.trans hRLeAckermann) (Closure3.Coordinates3.bounded_root_of_integer_equation BN p.1 p.2.1 p.2.2) (x G g)
  refine fun x₁ o₁ => (g2 x₁).symm.trans ((im v h.1 G').2 (fun P p' j o w w' => ?_) x₁ o₁)
  obtain ⟨Q, s1, s2⟩ := exists_bounded_polynomial_composition (hundred_le_lam (j := 3) BN) ((Fintype.card_fin r').trans_le (standardProductBasis (hZetaSpec.card.trans hRLeAckermann)))
    ((Fintype.card_fin r).trans_le (standardProductBasis (hThetaAux.card.trans hRLeAckermann))) (fun i => polynomial_bound_mono2 (hPolynomialCoeffs P p' i).1 (standardProductBasis hRLeAckermann)) (H := homogeneousComponent j G')
    ⟨(hc j G').totalDegree_le.trans (o.trans g1.1), fun d => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [g1.2 d, AlgebraicHeight.bounded_zero3 (constantLift BN (by decide))]⟩
  obtain ⟨H, h1, h2⟩ := exists_int_polynomial_same_zeros everyAtom.algebraic_height_properties a3 (R := E') ((Setup6.up (Setup6.ad B' e (standardProductBasis le_rfl))).trans e') ((Setup6.up (segmentProfile B' (toPoint2 B' e) (Setup6.up e))).trans e')
    (polynomial_bound_mono2 s1 A_comp_eq_add.le)
  exact (s2 w).symm.trans ((h2 w).1 (h.2 H ⟨h1, fun t u z z' => (h2 z).2 ((s2 z).trans ((im t (y.le u).1 G').1
    (fun x o => (g2 x).trans ((y.le u).2 G g x o)) P p' j o z z'))⟩ w w'))
end PureShimuraBounds2.ProjectiveModelReduction.satisfiesChartEquations
