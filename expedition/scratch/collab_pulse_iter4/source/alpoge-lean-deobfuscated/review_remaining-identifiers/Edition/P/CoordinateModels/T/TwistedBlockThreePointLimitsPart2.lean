/- Reading edition
Studies grading filtrations attached to a coordinate pair, shows twisted block values
cancel on steps, and computes three-point limit values, a pair reflection symmetry and
resulting distance estimates.
-/

module

public import P.CoordinateModels.G.GradingThreePointTorusApproxPart2
public import P.CoordinateModels.T.ThreePointInterpolationLimitPart2
public import P.CoordinateModels.P.PairIndicatorAndPairReflectionPart2

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)
  {a b : ℕ} (h : a ≠ b)

abbrev pairGrading (a b : ℕ) : GradingRep Ω := X.leftComponent (selectedPoint a b)
abbrev constrainedValue (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (twistedBlock 0 a b s)
abbrev orbitPoint2 (a b : ℕ) (s : OnePoint (PrimeFieldClosure p)) : Ω.F := gradingThreePointLimit (X.coordGrading a) (constrainedValue X a b 1) s
abbrev basisThreePointLimit (a b : ℕ) (s : OnePoint (PrimeFieldClosure p)) : Ω.F :=
  threePointLimit (X.ζ (toFamily2 (basisVector a))) (constrainedValue X a b 1) (X.ζ (toFamily2 (basisVector b))) s

omit [Fact p.Prime] in
theorem admissible_line (v : LevelVector p m) : isTame (toFamily2 v) := .inl (Submodule.fg_span_singleton v)
theorem coord_up_law_singleton_zero (a : ℕ) (c : ℝ) : (X.coordGrading a).up.extendedGroupLaw {c} = 0 := by
  rw [X.coordGrading_up, X.law_eq_basis_zero (a := a) (by simp), X.law_basis_singleton_zero]
include h
theorem pairGrading_up : (pairGrading X a b).up = X.ζ (.span _ {basisVector a, basisVector b}) :=
  (X.gradingOf_indicator _ (selectedPoint_apply h)).1.trans (congrArg X.ζ (levelSet_selectedPoint_one h))
theorem pairGrading_cancels_constrainedValue (s : ZMod (p ^ (m + 1))) : (pairGrading X a b).CancelsOnSteps (constrainedValue X a b s) :=
  X.gradingOf_cancels_zeta (.inl (slopeBlock_fg 0 s)) (homogeneous_of_le_grade ((twistedBlock_le_span_pair 0 s).trans (levelSet_selectedPoint_one h).ge))
theorem pairGrading_cancels_finCoord (s : OnePoint (PrimeFieldClosure p)) : (pairGrading X a b).CancelsOnSteps (orbitPoint2 X a b s) :=
  threePointLimit_cancelsOnSteps (X.gradingOf_cancels _ _).1 (pairGrading_cancels_constrainedValue X h 1) (X.gradingOf_cancels _ _).2 s
theorem coord_down_add_pair_up : (X.coordGrading a).down2 ⊞₂ (pairGrading X a b).up = X.ζ (toFamily2 (basisVector b)) := by
  rw [X.coordGrading_down, pairGrading_up X h, X.additionLawsExistIff.mod _ _ (.inr (cofinite_hyp 1 a)) (.inl (fg_span_pair _ _)), hyp_sup_span_pair_eq_top,
    hyp_inf_span_pair h, X.additionLawsExistIff.top, zero_box]
theorem basis_limit_eq_finCoord_add_up (s : OnePoint (PrimeFieldClosure p)) : basisThreePointLimit X a b s = orbitPoint2 X a b s ⊞₂ (pairGrading X a b).up := by
  rw [basisThreePointLimit, ← coord_down_add_pair_up X h, ← X.coordGrading_up a]
  exact threePointLimit_add_up_right (X.gradingOf_cancels _ _).1 (pairGrading_cancels_constrainedValue X h 1) (X.gradingOf_cancels _ _).2 s
theorem basis_limit_one : basisThreePointLimit X a b (1 : PrimeFieldClosure p) = constrainedValue X a b 1 ⊞₂ (pairGrading X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_basis_images_zero_one (p := p) (m := m) h
  rw [box_comm, pairGrading_up X h]
  convert X.additionLawsExistIff.fibre_property g 1 using 2 <;> simp [h₀, h₁, skewLattice_eq_twistedBlock h₀ h₁, ZMod.val_one, embed2]
theorem finCoord_one : orbitPoint2 X a b (1 : PrimeFieldClosure p) = constrainedValue X a b 1 := by
  have e := congrArg (· ⊞₂ (pairGrading X a b).down2) ((basis_limit_eq_finCoord_add_up X h _).symm.trans (basis_limit_one X h))
  simpa only [(pairGrading X a b).of_equiv2.box_opposite_cancel (pairGrading_cancels_finCoord X h _),
    (pairGrading X a b).of_equiv2.box_opposite_cancel (pairGrading_cancels_constrainedValue X h 1)] using e
theorem reflection_smul_basis_limit (s : PrimeFieldClosure p) : X.a (pairReflection p m a b) • basisThreePointLimit X a b s = basisThreePointLimit X a b (1 - s : PrimeFieldClosure p) := by
  obtain ⟨g, h₀, h₁⟩ := exists_basis_images_zero_one (p := p) (m := m) h
  have e := X.additionLawsExistIff.base g
  simp only [h₀, h₁, skewLattice_eq_twistedBlock h₀ h₁] at e
  rw [smul_threePointLimit, constrainedValue, X.action_smul_zeta _ (admissible_line _), X.action_smul_zeta _ (.inl (slopeBlock_fg 0 1)),
    X.action_smul_zeta _ (admissible_line _), modularAction_span_singleton, modularAction_span_singleton, pairReflection_basis_left h, pairReflection_basis_right h, toFamily_neg, pairReflection_twistedBlock_one h,
    ← threePointLimit_swap_one_sub, threePointLimit, ← generic_fiber_projective_limit, ← e, generic_fiber_projective_limit]
theorem reflection_smul_finCoord (s : PrimeFieldClosure p) : X.a (pairReflection p m a b) • orbitPoint2 X a b s = orbitPoint2 X a b (1 - s : PrimeFieldClosure p) := by
  set g := X.a (pairReflection p m a b)
  have M := X.limitSmul_gradingOf (pairReflection_mapsLevels h)
  have up : g • (pairGrading X a b).up = _ := congrArg GradingRep.up M
  have k := ValPreservingAut.eval_pairing_cancels g (pairGrading_cancels_finCoord X h s)
  rw [up, show g • (pairGrading X a b).down2 = _ from congrArg GradingRep.down2 M] at k
  have e := congrArg (g • ·) (basis_limit_eq_finCoord_add_up X h s)
  rw [reflection_smul_basis_limit X h, basis_limit_eq_finCoord_add_up X h, ValPreservingAut.smul_box, up] at e
  simpa only [(pairGrading X a b).of_equiv2.box_opposite_cancel k, (pairGrading X a b).of_equiv2.box_opposite_cancel (pairGrading_cancels_finCoord X h _)] using
    congrArg (· ⊞₂ (pairGrading X a b).down2) e.symm
theorem reflection_torus_eq_shear_torus (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : X.a (pairReflection p m a b) • unitAction2 ((X.coordGrading a).tor p D t)⁻¹ •
    constrainedValue X a b 1 =
    X.a (transvectionElem a (basisVector b)) • unitAction2 ((X.coordGrading a).tor p D t)⁻¹ • constrainedValue X a b (-1) := by
  rw [pairReflection, map_mul, mul_smul, ← map_inv ((X.coordGrading a).tor p D), ← mul_smul (X.a (scaleCoordinate b (-1))),
    X.action_mul_torus, mul_smul, constrainedValue, X.action_smul_zeta _ (.inl (slopeBlock_fg 0 1)), scaleCoordinate_twistedBlock h, TorusOrbits.coordGrading,
    X.limitSmul_gradingOf (scaleCoordinate_preserves_grading _ b _), one_mul, Units.val_neg, Units.val_one]
theorem controlledApprox_of_units_add_one (D : ℕ) {σ τ : (PrimeFieldClosure p)ˣ} (e : (σ : PrimeFieldClosure p) + τ = 1) :
    ControlledApprox (X.a (transvectionElem a (basisVector b)) • unitAction2 ((X.coordGrading a).tor p D σ)⁻¹ • constrainedValue X a b (-1))
      (unitAction2 ((X.coordGrading a).tor p D τ)⁻¹ • constrainedValue X a b 1) (6 / (p : ℝ) ^ D) := by
  have fr : (1 - (σ : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p) = (τ : PrimeFieldClosure p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have n := controlled_limit_inverse_torus (coord_up_law_singleton_zero X a) (finCoord_one X h) D
  have hs := ((n σ).smul (X.a (pairReflection p m a b))).symm
  rw [reflection_torus_eq_shear_torus X h, reflection_smul_finCoord X h, fr] at hs
  exact (hs.trans (n τ)).mono (by ring_nf; rfl)
theorem primeFiltrationFamily_constrainedValue (D : ℕ) : (X.coordGrading a).PrimeFiltrationFamily p D 1 (constrainedValue X a b 1) :=
  of_binomial_eigen p (localPairScore (coord_up_law_singleton_zero X a) (finCoord_one X h)) D
end AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
