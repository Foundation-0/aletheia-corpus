/- Reading edition
Bounds the complexity of two parameterized domain predicates and obtains bounded integer
matrix witnesses for sufficiently large parameters under an integral basis condition.
-/

import P.SpecialPoints.G.GradedProjectionsCountability

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily
open PureShimura2 PureShimura2.L PureShimura2.N.NilpotentOrbitDegeneration Matrix K
open Siegel2 (intMatrixToReal2)
variable {D : Datum2} {R : ℕ} (s : isBoundedDatum D R) {w : Vec2 D.n ℝ} {G : SquareMatrix D.n ℤ}
include s
theorem small {P : IntGL D.n} (p : CellAssignment R P) {J : Set (Fin D.n)} {𝔮 : Submodule ℝ (Vec2 D.n ℝ)} (q : ∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (hgZero2 ℝ P⁻¹ *ᵥ x) i = 0)
    (o : N.A.withinBounds 𝔮 w) {V : RationalSubspace D.n} (e : project2 V = N.A.ev w 2) : ∃ G, SubFamily (A 47 R) G (N.A.ev w 2) := by
  have := everyAtom.real_equivalence_extension.hcLe3 s.1
  have : DomainSizeBound (hcLe3 s.1) D 0 := ⟨s⟩
  have : ∀ i j, levelPowerOperator (hcLe3 s.1) (P⁻¹.1 i j).natAbs 0 := fun i j => .abs2 (p i j).2
  obtain ⟨π, a, b, c⟩ := consequence_of_common_and_shared V
  have b' : ∀ x, realMatrix π *ᵥ x ∈ N.A.ev w 2 := fun x => e ▸ mem_real_span_iff_rho_add_central.2 fun φ => functional_comp_realMatrix_mulVec φ π x ▸ b _
  have c' : ∀ x ∈ N.A.ev w 2, realMatrix π *ᵥ x = x := fun x m => (realSpan_le_iff (W := LinearMap.eqLocus (realMatrix π).mulVecLin .id)).2
    (fun x m => (realMatrix_mulVec_cast π x).trans (congrArg countable_algebraicClosure_rat (c x m))) (e.ge m)
  have d : PointedDifferentialAlgebra (A 40 R) (IsWeightTwoOrthogonalProjection (hgZero2 ℝ P⁻¹) J) := by
    unfold IsWeightTwoOrthogonalProjection IsGradingElement2
    exact predicate_bound_of_prod_unit (hcLe3 s.1) 40
  have h := ((real_bounded_witness (Setup6.hundred_le_lam s.1) (le_affineLineGrading_of_le (hcLe3 s.1) _ 40) d (x := realMatrix π) ⟨w, ⟨(q w).1 o.1, fun z m v u => N.A.mem_realSpan_adjoin.1
    (o.2.1 z ((q z).2 m) v (N.A.mem_realSpan_adjoin.2 u)), by rintro v _ _ _ _ rfl rfl rfl rfl; exact o.2.2 v⟩, (transpose_map ..).symm.trans (congrArg realMatrix a),
    fun x => N.A.mem_realSpan_adjoin.1 (b' x), fun x m => c' x (N.A.mem_realSpan_adjoin.2 m)⟩).2 (grading_projections_countable _ _)).1
  replace h := fun i j => (everyAtom.algebraic_height_properties _ _ (K.P.height_bound_map (Rat.castHom ℂ) (embed2 (h (i, j, ()))))).2.2.2.2.2.2 _ rfl
  have k : (A 45 R).factorial * A 45 R ≤ A 47 R := le_affineLineGrading_of_le (hcLe3 s.1) (((hcLe3 s.1).affineLineGrading 45).factorial * (hcLe3 s.1).affineLineGrading 45) 47
  rw [Setup6.A_comp_eq_add] at h
  generalize A 45 R = r at h k
  choose f hf using fun i j => Nat.dvd_factorial (π i j).den_pos (h i j).1
  have z : intMatrixToReal2 (of fun i j => f i j * (π i j).num) = (r.factorial : ℝ) • realMatrix π := Matrix.ext fun i j => by
    simp only [intMatrixToReal2, realMatrix, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hf i j, Rat.cast_def]
    push_cast
    field_simp
  have hFactNeZero : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  refine ⟨of fun i j => f i j * (π i j).num, fun i j => ?_, fun x => ⟨fun m => ⟨(r.factorial : ℝ)⁻¹ • x, by
    rw [z, smul_mulVec, mulVec_smul, c' x m, smul_inv_smul₀ hFactNeZero]⟩, ?_⟩⟩
  · rw [of_apply, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd r.factorial_pos (Dvd.intro_left _ (hf i j).symm))) (h i j).2 (abs_nonneg _)
      (Nat.cast_nonneg _)).trans (by exact_mod_cast k)
  · rintro ⟨v, rfl⟩
    rw [z, smul_mulVec]
    exact Submodule.smul_mem _ _ (b' v)

open Complex Filter Topology
theorem domain_pair_predicate_complexity : PointedDifferentialAlgebra (A 99 R) fun p : ℝ × Vec2 D.n ℝ => TaggedIndex D p.1 p.2 := by
  have := everyAtom.real_equivalence_extension.hcLe3 s.1
  have : DomainSizeBound (hcLe3 s.1) D 0 := ⟨s⟩
  unfold TaggedIndex
  exact predicate_bound_at_level (hcLe3 s.1) 99
theorem matrix_witness_predicate_complexity : PointedDifferentialAlgebra (A 120 R) (productCoeff D R) := fun w a w' a' e ⟨m, G, i, h⟩ => ⟨m, G, i, by
  have := everyAtom.real_equivalence_extension.hcLe3 s.1
  have : DomainSizeBound (hcLe3 s.1) D 0 := ⟨s⟩
  have : levelPowerOperator (hcLe3 s.1) m 0 := ⟨i.1.trans s.2.1.1⟩
  have : ∀ j, K.smallCols ℝ (hcLe3 s.1) (intMatrixToReal2 (G j)) 1 := fun j =>
    have : ∀ x y, levelPowerOperator (hcLe3 s.1) (G j x y).natAbs 0 := fun x y => .abs2 ((i.2.choose_spec.2.2 j).choose_spec.2.1 x y)
    .intCastMatrix
  have : levelPowerOperator (hcLe3 s.1) (A 99 R) 99 := ⟨le_rfl⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 s.1) (domain_pair_predicate_complexity s)).comp₂ (S := fun _ => TaggedIndex D)
  have : PointedDifferentialAlgebra (A 120 R) (HasStableConeRepresentation G) := by
    unfold HasStableConeRepresentation
    exact predicate_bound_at_level (hcLe3 s.1) 120
  exact this w a w' a' e h⟩
theorem eventually_bounded_chart_representation {P : IntGL D.n} (p : CellAssignment R P) {c : ℝ} (c0 : 0 < c) : ∀ᶠ ρ in atTop, ∀ y, D.IntegralChangeOfBasis P c y → productCoeff D (A 47 R) (ρ, y) := by
  obtain ⟨𝒞, -, fin, h⟩ := EntrywiseAnalyticAt.B.exists_level {y | D.IntegralChangeOfBasis P c y} Set.univ (fun ρ : ℝ => {y | productCoeff D (A 47 R) (ρ, y)}) fun 𝒰 hS => by
    obtain ⟨J, 𝔮, m, w, S, C, B, a1, a2, a3, hIterPowAckFour, hIterPowAckFive, hIterAckSix, a7⟩ := exists_ultrafilter_cone_data P c0 𝒰 hS
    choose G hG using fun o => small s p a1 (hIterPowAckFour o).1 (hIterPowAckFour o).2.2.choose_spec
    choose σ hσ using fun j => ((hG (some j)).2 _).1 (hIterPowAckFive j).1
    choose ε ε0 hε using fun j => Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := (intMatrixToReal2 (G (some j))).mulVec)
      (intMatrixToReal2 _).mulVecLin.continuous_of_finiteDimensional _ _ (hσ j)).eventually (hIterPowAckFive j).2)
    obtain ⟨ρ, r1, r2⟩ := ((eventually_ge_atTop B).and (eventually_all.2 fun j => (eventually_ge_atTop ‖σ j‖).and
      (eventually_gt_atTop (ε j)⁻¹))).exists
    refine ⟨ρ, trivial, a7.mono fun y ⟨x, m, l, t, t0, tr⟩ => ⟨_, fun j => G (some j), ⟨a2, _, a3, ⟨_, hG _⟩, fun j => ⟨_, (hIterPowAckFour _).2.1, hG _⟩⟩,
      x, σ, t, ⟨m, l.trans r1⟩, fun j => ⟨t0 j, fun i => (norm_le_pi_norm (σ j) i).trans (r2 j).1⟩, by simpa only [hσ] using tr,
      fun τ v k x m => (hIterAckSix _ (fun j => intMatrixToReal2 (G (some j.1)) *ᵥ v j) τ (fun j => hε _ ((dist_pi_lt_iff (ε0 _)).2 fun i => ?_) (((hG _).2 _).2 ⟨_, rfl⟩)) (fun j => (k j).1) x m).imp
        fun _ q => ⟨q.1, q.2.trans r1⟩⟩⟩
    have a := (k j).2 i
    have b := (inv_pos.2 (ε0 j.1)).trans (r2 _).2
    rw [abs_mul, abs_of_pos b, ← le_div_iff₀' b, one_div] at a
    exact a.trans_lt ((inv_lt_comm₀ (ε0 _) b).1 (r2 _).2)
  obtain ⟨B, hB⟩ := fin.bddAbove
  exact (eventually_ge_atTop B).mono fun ρ l y r =>
    let ⟨_, a, m, G, i, k⟩ := h y r; ⟨m, G, i, k.up ((hB a).trans l)⟩
end PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily
