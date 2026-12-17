/- Reading edition
Constructs a surjective additive uniformization, identifies its fibres through
proportional theta coordinates, and obtains a projective embedding with the prescribed
period lattice.
-/

import P.Periods.T.ThetaFormsOverBoundedGaloisExtensions
import P.Periods.E.EvenThetaLevelProjectiveImmersion

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyGalois Matrix CategoryTheory

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {σ : K →+* ℂ} {g k N m : ℕ} (X : ThetaUniformization3 A σ g k N m)

namespace ThetaUniformization3

noncomputable def uniformizationHom : V (Fin g) →+ CoordinateFamily A σ :=
  .mk' (fun x => X.exp (X.linear *ᵥ remaining_condition X.Ω x)) fun a b => by rw [periodMap_add, mulVec_add, map_add]

private def toProjectiveCoordCover7 : Torsion5.ProjectiveCoordCover A.X (Fin m) :=
  let c := X.toChartAtlas
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem uniformization_surjective2 : Function.Surjective X.uniformizationHom := fun Q => by
  obtain ⟨v, rfl⟩ := X.uniformization2.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.siegelProof.exists_differential_equiv_rat
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]; rfl⟩

theorem uniformization_k_smul_int_eq_zero (l) : X.uniformizationHom ((k : ℝ) • localShiftPoint l) = 0 := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (diagonalEqualizer.stepFiber.period_map_int_eq_fromCols_mulVec X.Ω (Sum.elim l.1 l.2)).symm⟩

theorem isSection2 (l) : IsWeightedAutomorphic (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.isSection4 l, fun v => X.periodic l _ (Eq.trans (congrArg X.uniformizationHom (by ext <;> simp [localShiftPoint] <;> ring))
    (X.uniformization_k_smul_int_eq_zero (2 • v)))⟩

theorem map_eq_uniformization_iff_matches {R : Type} [Field R] (ψ : R →+* ℂ) {i : K →+* R} (hi : ψ.comp i = σ) {P : CoordinateFamily A i} {y : Fin m → R}
    (h : X.toChartAtlas.IsChartCoordinates P.schemeHom y) (x) : CoordinateFamily.map A ψ hi P = X.uniformizationHom x ↔ LatticeDescription ψ y (X.form · x) := by
  have k : X.toProjectiveCoordCover7.FieldInequalityAt (CoordinateFamily.map A ψ hi P).hom.left fun l => ψ (y l) := Torsion5.ProjectiveCoordCover.FieldInequalityAt.map X.toProjectiveCoordCover7 ψ h
  refine ⟨fun e => ?_, fun ⟨κ, hKappa, e⟩ => Torsion5.ProjectiveCoordCover.FieldInequalityAt.ext X.toProjectiveCoordCover7
    ((Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul X.toProjectiveCoordCover7 k).2 ⟨Units.mk0 κ hKappa, e⟩) (X.unitFactor2 x)⟩
  rw [e] at k
  obtain ⟨u, hu⟩ := (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul X.toProjectiveCoordCover7 k).1 (X.unitFactor2 x)
  exact ⟨u, u.ne_zero, hu⟩

theorem exists_chart_coordinates {R : Type} [Field R] {i : K →+* R} (P : CoordinateFamily A i) : ∃ y, X.toChartAtlas.IsChartCoordinates P.schemeHom y :=
  X.toProjectiveCoordCover7.exists_coords_of_local_ring P.schemeHom

private theorem form_ne_zero (x) : (X.form · x) ≠ 0 := fun z => by
  obtain ⟨l, -, u, -⟩ := X.unitFactor2 x
  exact u.ne_zero (congrFun z l)

private theorem uniformization_eq_iff_forms_smul (x y) : X.uniformizationHom x = X.uniformizationHom y ↔ ∃ c : ℂ, (X.form · x) = c • (X.form · y) := by
  have k : X.toProjectiveCoordCover7.FieldInequalityAt (X.uniformizationHom y).hom.left (X.form · y) := X.unitFactor2 y
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => Torsion5.ProjectiveCoordCover.FieldInequalityAt.ext X.toProjectiveCoordCover7 (X.unitFactor2 x) ((Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul X.toProjectiveCoordCover7 k).2
    ⟨Units.mk0 c (left_ne_zero_of_smul (e ▸ X.form_ne_zero x)), e⟩)⟩
  rw [← e] at k
  obtain ⟨u, hu⟩ := (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul X.toProjectiveCoordCover7 k).1 (X.unitFactor2 x)
  exact ⟨u, hu⟩

theorem exists_transported_theta_immersion (N₀ : N ≠ 0) (hN : Even N) : ∃ f Λ, IsProjectiveLatticeEmbedding f Λ ∧ (∀ x, remaining_condition X.Ω x ∈ Λ ↔ X.uniformizationHom x = 0) ∧
    ∀ x, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • f (remaining_condition X.Ω x) := by
  choose f hf e using X.isSection4
  obtain ⟨R, hR⟩ := X.siegelProof.exists_differential_equiv_rat
  have value (x) : (X.form · x) = ex ((N : ℂ) ^ 2 * (hcLe2 x.1 ⬝ᵥ remaining_condition X.Ω x)) • fun l => f l (remaining_condition X.Ω x) :=
    funext fun l => by simpa using e l x
  have diff : Differentiable ℂ fun z l => f l z := differentiable_pi.2 hf
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.hSpan35 b)
  let B : (Fin m → ℂ) →L[ℂ] (LayeredIndex (Fin g) N → ℂ) := (of C).mulVecLin.toContinuousLinearMap
  have comp : thetaLevel N X.Ω = B ∘ fun z l => f l z := funext fun z => by
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    refine smul_right_injective _ (PiIExponential.ex_ne_zero ((N : ℂ) ^ 2 * (hcLe2 x.1 ⬝ᵥ remaining_condition X.Ω x))) ?_
    beta_reduce
    rw [← X.siegelProof.shifted_eq_exp_smul, Function.comp_apply, ← map_smul, ← value]
    funext b
    rw [Transcendence.K.scaledTranslatedThetaChar, ← theta_const_eq_translate X.siegelProof, ← congrFun (hC b) x]
    simp [B, mulVec, dotProduct]
  refine ⟨fun z l => f l z, (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).ker, ⟨diff, fun z o => ?_, fun z t c h => ?_,
    fun z w => ?_, R '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image R.continuous, fun z => ?_⟩,
    fun _ => Iff.rfl, fun x => ⟨_, PiIExponential.ex_ne_zero _, value x⟩⟩
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    exact X.form_ne_zero x (by rw [value, o, smul_zero])
  · refine (theta_level_projective_immersion X.siegelProof hN N₀).hNondegenerate16 z t c ?_
    rw [comp, fderiv_comp z B.differentiableAt (diff z), B.fderiv, ContinuousLinearMap.comp_apply, h, map_smul]
    rfl
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    obtain ⟨y, rfl⟩ := hR ▸ R.surjective w
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine Iff.trans ⟨fun ⟨c, h⟩ => ?_, fun ⟨c, h⟩ => ?_⟩ (X.uniformization_eq_iff_forms_smul x y).symm
    · exact ⟨_, by rw [value, value y, h, smul_smul, smul_smul, div_mul_cancel₀ _ (PiIExponential.ex_ne_zero _)]⟩
    · rw [value, value y, smul_smul, ← eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _), smul_smul] at h
      exact ⟨_, h⟩
  · obtain ⟨a, rfl⟩ := R.surjective z
    have p : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    obtain ⟨a, rfl⟩ : ∃ a', (k : ℝ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨R ((k : ℝ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · rw [← map_sub, hR, ← smul_sub]
      refine Eq.trans (congrArg (fun y => X.uniformizationHom ((k : ℝ) • y)) ?_) (X.uniformization_k_smul_int_eq_zero (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      ext i <;> simp [localShiftPoint]

end ThetaUniformization3

end PeriodLatticeRealization
