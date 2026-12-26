/- Reading edition
Combines endpoint Gram estimates, separation of two generic fibers and reflection symmetry
to bound the three-point model’s degree and local pairings at every finite point.
-/

import P.NumberFields.I.InterlacingPairWitnessReductionPart3
import P.CoordinateModels.T.TwistedBlockThreePointLimitsPart2

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.ThreePointProjectiveLimit

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

abbrev threePointFiltration : PrimeCoordinates.FrobeniusProjectiveFiltration p Ω :=
  projectiveLimit p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2)

theorem model_generic_fiber_eq_star (s : OnePoint (PrimeFieldClosure p)) : (threePointFiltration X).eval2 s = TwistedBlockOrbits.orbitPoint2 X 0 1 s := generic_fiber_projective_limit p _ _ s

private theorem three_points_card : (threePoints p).card = 3 := by
  classical
  simp [threePoints]

private theorem sum_three_points (f : OnePoint (PrimeFieldClosure p) → ℝ) :
    ∑ v ∈ threePoints p, f v = f ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) + f ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) + f ∞ := by
  classical
  simp [threePoints, Finset.sum_insert, add_assoc]

theorem norm_sq_le_pairing_away_zero_one (t : PrimeFieldClosure p) (hScalarCondition : t ≠ 0) (hOneLeT4 : t ≠ 1) :
    norm2 (threePointFiltration X) ^ 2 ≤ (threePointFiltration X).localPairing (t : PrimeFieldClosure p) ((threePointFiltration X).eval2 (t : PrimeFieldClosure p)) := by
  have hs : ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ∉ threePoints p := by simp [threePoints, hScalarCondition, hOneLeT4]
  have := gram_div_le_local_pairing p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2) (by rw [three_points_card]; norm_num)
    hs 1 (by rw [three_points_card]; norm_num) one_ne_zero (threePointFiltration X)
  rw [inner_self, NNReal.coe_one, div_one, inv_one, one_smul, ← generic_fiber_projective_limit] at this
  exact this


private theorem three_local_pairings_sub_degree_eq_norm_sq :
    (threePointFiltration X).localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.coordGrading 0).up + (threePointFiltration X).localPairing ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
        (TwistedBlockOrbits.constrainedValue X 0 1 1) + (threePointFiltration X).localPairing ∞ (X.coordGrading 0).down2 - (threePointFiltration X).degree4 = norm2 (threePointFiltration X) ^ 2 := by
  have H := (projective_limit_condition p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2)).eq
  rw [LocalModels.ProjectiveFiltration.filtrationScore, sum_three_points, TwistedBlockOrbits.projectiveTriple_zero, TwistedBlockOrbits.projectiveTriple_one, TwistedBlockOrbits.projectiveTriple_infty] at H
  exact H

private theorem pairing_one_le_norm_sq :
    (threePointFiltration X).localPairing ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (TwistedBlockOrbits.constrainedValue X 0 1 1) ≤ norm2 (threePointFiltration X) ^ 2 := by
  have h := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (threePointFiltration X) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (TwistedBlockOrbits.constrainedValue X 0 1 1)
  have fib : (threePointFiltration X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = TwistedBlockOrbits.constrainedValue X 0 1 1 := by
    rw [model_generic_fiber_eq_star]; exact TwistedBlockOrbits.finCoord_one X zero_ne_one
  have n := LocalModels.ProjectiveFiltration.normFromZero_genericFiber (threePointFiltration X) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
  rw [fib] at h n
  rwa [inner_self, n] at h

theorem degree_le_of_endpoint_gram_sum (hsum : pairing2 (X.coordGrading 0).up (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      pairing2 (X.coordGrading 0).down2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) ≤ κ) : (threePointFiltration X).degree4 ≤ κ := by
  have e := three_local_pairings_sub_degree_eq_norm_sq X
  have h0 := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (threePointFiltration X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.coordGrading 0).up
  have hinf := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (threePointFiltration X) ∞ (X.coordGrading 0).down2
  rw [model_generic_fiber_eq_star] at h0 hinf
  linarith [pairing_one_le_norm_sq X]

theorem le_degree_of_generic_gram_gap (hgen : ∃ a b : PrimeFieldClosure p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ norm2 (threePointFiltration X) ^ 2 - pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 (a : PrimeFieldClosure p)) (TwistedBlockOrbits.orbitPoint2 X 0 1 (b : PrimeFieldClosure p))) :
    κ ≤ (threePointFiltration X).degree4 := by
  obtain ⟨a, b, hab, ha0, haNeOne, hbNeZero, hb1, hk⟩ := hgen
  have fin : (threePointFiltration X).HasFiniteDegree2 :=
    (projective_limit_condition p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2)).fin
  rw [← model_generic_fiber_eq_star, ← model_generic_fiber_eq_star] at hk
  have hActionEq := local_pairing_pair_sub_degree_le_gram p (a := ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (b := ((b : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
    (by simpa using hab) ((threePointFiltration X).eval2 (a : PrimeFieldClosure p)) ((threePointFiltration X).eval2 (b : PrimeFieldClosure p)) fin
  have hNormSqA := norm_sq_le_pairing_away_zero_one X a ha0 haNeOne
  have hNormSqB := norm_sq_le_pairing_away_zero_one X b hbNeZero hb1
  have box := LocalModels.ProjectiveFiltration.local_pairing_add_limit_le (threePointFiltration X) ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) 0
    ((threePointFiltration X).eval2 (a : PrimeFieldClosure p) ⊞₂ (threePointFiltration X).eval2 (b : PrimeFieldClosure p))
  rw [LocalModels.ProjectiveFiltration.local_pairing_zero_left, zero_add, box_comm 0, box_zero] at box
  have hBoxA := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (threePointFiltration X) ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
    ((threePointFiltration X).eval2 (a : PrimeFieldClosure p) ⊞₂ (threePointFiltration X).eval2 (b : PrimeFieldClosure p))
  have self := MetricCone2.gram_box_self_right ((threePointFiltration X).eval2 (a : PrimeFieldClosure p)) ((threePointFiltration X).eval2 (b : PrimeFieldClosure p))
  have hNormEq : norm2 ((threePointFiltration X).eval2 (a : PrimeFieldClosure p)) = norm2 (threePointFiltration X) := LocalModels.ProjectiveFiltration.normFromZero_genericFiber _ _
  have c1 := inner_comm (threePointFiltration X) (LocalModels.ProjectiveFiltration.constantLift (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p)
    ((threePointFiltration X).eval2 (a : PrimeFieldClosure p) ⊞₂ (threePointFiltration X).eval2 (b : PrimeFieldClosure p)))
  have c2 := inner_comm ((threePointFiltration X).eval2 (a : PrimeFieldClosure p) ⊞₂ (threePointFiltration X).eval2 (b : PrimeFieldClosure p)) ((threePointFiltration X).eval2 (a : PrimeFieldClosure p))
  have hNormSqEq : norm2 ((threePointFiltration X).eval2 (a : PrimeFieldClosure p)) ^ 2 = norm2 (threePointFiltration X) ^ 2 := by rw [hNormEq]
  linarith

theorem norm_sq_le_pairing_one_of_bounds (hsum : pairing2 (X.coordGrading 0).up (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      pairing2 (X.coordGrading 0).down2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) ≤ κ) (third_joint_of_generation_and_bounds : κ ≤ (threePointFiltration X).degree4) :
    norm2 (threePointFiltration X) ^ 2 ≤
      (threePointFiltration X).localPairing ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((threePointFiltration X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
  have e := three_local_pairings_sub_degree_eq_norm_sq X
  have h0 := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (threePointFiltration X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.coordGrading 0).up
  have hinf := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (threePointFiltration X) ∞ (X.coordGrading 0).down2
  rw [model_generic_fiber_eq_star] at h0 hinf
  rw [model_generic_fiber_eq_star, TwistedBlockOrbits.finCoord_one X zero_ne_one]
  linarith

open Classical in
private def oneSubMatrix : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

open Classical in
private theorem one_sub_matrix_smul_coe (t : PrimeFieldClosure p) : (oneSubMatrix : GL (Fin 2) (PrimeFieldClosure p)) • ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    ((1 - t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [oneSubMatrix, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem one_sub_matrix_smul_infty : (oneSubMatrix : GL (Fin 2) (PrimeFieldClosure p)) • (∞ : OnePoint (PrimeFieldClosure p)) = ∞ := by
  simp [oneSubMatrix, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem reflect_model_eq_pair_action
    (hinf : X.a (TwistedBlockOrbits.pairReflection p m 0 1) • TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) :
    (threePointFiltration X).changeCoordinates oneSubMatrix =
      (threePointFiltration X).hom (X.act.hom (TwistedBlockOrbits.pairReflection p m 0 1)) (X.act.size2 (TwistedBlockOrbits.pairReflection p m 0 1) Unit) := by
  refine LocalModels.ProjectiveFiltration.ext_genericFiber _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [LocalModels.ProjectiveFiltration.generic_fiber_change_coordinates, one_sub_matrix_smul_infty, LocalModels.ProjectiveFiltration.generic_fiber_hom, model_generic_fiber_eq_star]; exact hinf.symm
  | coe t =>
    rw [LocalModels.ProjectiveFiltration.generic_fiber_change_coordinates, one_sub_matrix_smul_coe, LocalModels.ProjectiveFiltration.generic_fiber_hom, model_generic_fiber_eq_star, model_generic_fiber_eq_star]
    exact (TwistedBlockOrbits.reflection_smul_finCoord X zero_ne_one t).symm

open Classical in
private theorem pairing_zero_eq_one_of_reflection
    (hinf : X.a (TwistedBlockOrbits.pairReflection p m 0 1) • TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) :
    (threePointFiltration X).localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((threePointFiltration X).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) =
      (threePointFiltration X).localPairing ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((threePointFiltration X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
  have e := reflect_model_eq_pair_action X hinf
  have hActZeroEqOne : (oneSubMatrix (p := p)) • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [one_sub_matrix_smul_coe, sub_zero]
  have ms := (LocalModels.ProjectiveFiltration.change_coordinates_pairing_formulas (threePointFiltration X) (threePointFiltration X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
    ((threePointFiltration X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (oneSubMatrix (p := p))).2.2
  have fib : (threePointFiltration X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      FiniteRankModel.mapFiltration (X.act.hom (TwistedBlockOrbits.pairReflection p m 0 1)) (X.act.size2 (TwistedBlockOrbits.pairReflection p m 0 1) Unit)
        ((threePointFiltration X).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
    rw [← LocalModels.ProjectiveFiltration.generic_fiber_hom, ← e, LocalModels.ProjectiveFiltration.generic_fiber_change_coordinates, hActZeroEqOne]
  rw [hActZeroEqOne, e] at ms
  have key : LocalModels.ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
      (FiniteRankModel.mapFiltration (X.act.hom (TwistedBlockOrbits.pairReflection p m 0 1)) (X.act.size2 (TwistedBlockOrbits.pairReflection p m 0 1) Unit)
        ((threePointFiltration X).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))))
      ((threePointFiltration X).hom (X.act.hom (TwistedBlockOrbits.pairReflection p m 0 1)) (X.act.size2 (TwistedBlockOrbits.pairReflection p m 0 1) Unit)) =
      (threePointFiltration X).localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((threePointFiltration X).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) :=
    LocalModels.ProjectiveFiltration.local_pairing_hom _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem basis_one_inf_p_basis_zero_eq_bot : toFamily2 (basisVector 1 : LevelVector p m) ⊓ toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : LevelVector p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem basis_one_inf_p_basis_sum_eq_bot : toFamily2 (basisVector 1 : LevelVector p m) ⊓ toFamily2 ((p : ZMod (p ^ (m + 1))) • (basisVector 0 + basisVector 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : LevelVector p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem basis_one_sup_p_basis_sum_eq : toFamily2 (basisVector 1 : LevelVector p m) ⊔ toFamily2 ((p : ZMod (p ^ (m + 1))) • (basisVector 0 + basisVector 1)) =
    toFamily2 (basisVector 1 : LevelVector p m) ⊔ toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • basisVector 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • basisVector 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • basisVector 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (basisVector 0 + basisVector 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem pair_reflection_fixes_infty
    (hinf : TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = X.ζ (toFamily2 (basisVector 1)) ⊞₂ X.ζ (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 0))) :
    X.a (TwistedBlockOrbits.pairReflection p m 0 1) • TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ := by
  have fg := fun v : LevelVector p m => (Or.inl (Submodule.fg_span_singleton v) : isTame (toFamily2 v))
  rw [hinf, ValPreservingAut.smul_box, X.action_smul_zeta _ (fg _), X.action_smul_zeta _ (fg _), modularAction_span_singleton, modularAction_span_singleton, map_smul,
    TwistedBlockOrbits.pairReflection_basis_left zero_ne_one, TwistedBlockOrbits.pairReflection_basis_right zero_ne_one]
  have neg : toFamily2 (-basisVector 1 : LevelVector p m) = toFamily2 (basisVector 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (basisVector 1 : LevelVector p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.additionLawsExistIff.mod _ _ (fg _) (fg _), X.additionLawsExistIff.mod _ _ (fg _) (fg _), basis_one_inf_p_basis_zero_eq_bot, basis_one_inf_p_basis_sum_eq_bot, basis_one_sup_p_basis_sum_eq]

theorem model_degree_and_pairing_bounds
    (hinf : TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = X.ζ (toFamily2 (basisVector 1)) ⊞₂ X.ζ (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 0)))
    (hsum : pairing2 (X.coordGrading 0).up (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      pairing2 (X.coordGrading 0).down2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : PrimeFieldClosure p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ norm2 (threePointFiltration X) ^ 2 - pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 (a : PrimeFieldClosure p)) (TwistedBlockOrbits.orbitPoint2 X 0 1 (b : PrimeFieldClosure p))) :
    (threePointFiltration X).HasFiniteDegree2 ∧ (threePointFiltration X).degree4 ≤ κ ∧
      ∀ t : PrimeFieldClosure p, norm2 (threePointFiltration X) ^ 2 ≤ (threePointFiltration X).localPairing (t : PrimeFieldClosure p) ((threePointFiltration X).eval2 (t : PrimeFieldClosure p)) := by
  have third_joint_of_generation_and_bounds := le_degree_of_generic_gram_gap X hgen
  refine ⟨(projective_limit_condition p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2)).fin,
    degree_le_of_endpoint_gram_sum X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [pairing_zero_eq_one_of_reflection X (pair_reflection_fixes_infty X hinf)]
    exact norm_sq_le_pairing_one_of_bounds X hsum third_joint_of_generation_and_bounds
  by_cases h1 : t = 1
  · subst h1
    exact norm_sq_le_pairing_one_of_bounds X hsum third_joint_of_generation_and_bounds
  exact norm_sq_le_pairing_away_zero_one X t h0 h1

end Omega
end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.ThreePointProjectiveLimit
