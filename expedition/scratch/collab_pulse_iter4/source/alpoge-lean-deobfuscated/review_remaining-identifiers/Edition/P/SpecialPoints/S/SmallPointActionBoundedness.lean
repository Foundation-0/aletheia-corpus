/- Reading edition
Shows bounded projective coordinates survive scaling, bounded matrices map bounded vectors
to bounded vectors, and congruence elements with bounded entries send small points to
small points, yielding bounded theta action matrices.
-/

import P.SpecialPoints.F.FormExpansionFromVanishing
import P.PureShimura.M.ModularDescentOfCorrespondences

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds2.ThetaCoordinateBounds.Morphism3
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial
open SubdataAndModularForms.J (mem_coeff_space_inf_level grading_rep)
variable {D : Datum2} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : PureShimura2.F.CanonicalHeights2) (hDistLe6 : ThetaBaseExistence) (it : HasLocalProductExpansion.AlgebraicRelationProperty) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms)
open scaleFactor5.ModularDescentOfCorrespondences (roundedWeight_le_scaled slash_eq_of_congruence slash_eq_of_coset)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
open AlgebraicHeight K.P

omit [Fintype κ] in
theorem bounded_projective_coords_smul {x : κ → ℂ} {c : ℂ} (h : HasBoundedProjectiveCoords Z x) (n : c ≠ 0) : HasBoundedProjectiveCoords Z fun i => c * x i :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => (mul_eq_zero.1 (congrFun e i)).resolve_left n), s * c⁻¹, mul_ne_zero a (inv_ne_zero n), fun i => by
    rw [mul_assoc, inv_mul_cancel_left₀ n]; exact b i⟩
theorem modularAction {G : Matrix (Fin r) (Fin r) ℝ} {y : Fin r → ℝ} (z : ScaleAtLeast65536 Z) (l : r ≤ Z) (a : hasBoundedCoords ℝ Z G) (b : hasBoundedCoords ℝ Z y) :
    hasBoundedCoords ℝ (A 1 Z) (G *ᵥ y) :=
  have : levelPowerOperator (hFrame7 z) r 0 := ⟨l⟩
  have : smallCols ℝ (hFrame7 z) G 0 := ⟨a⟩
  have : smallCols ℝ (hFrame7 z) y 0 := ⟨b⟩
  bounded_coords_mono (K.degreeBlock (hFrame7 z) 99) (double_ack_level_le_ack_six z 99)
variable (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity)
include lv overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput
theorem small_point_action_bounded {γ : IntGL D.n} {y} (z : ScaleAtLeast65536 Z) (n : D.n ≤ Z) (h : γ ∈ D.level2 M) (s : ∀ i j, |γ.1 i j| ≤ Z) (c : fiberTranslationCentralizer D Z y) :
    fiberTranslationCentralizer D (A 1 Z) (act2 γ y) := by
  obtain ⟨-, -, a, b, -⟩ := map_arithmeticAction2 D D _ _ y ((lv D 3).2 γ (isAut_of_mem_congruence h))
    (L.compatible_of_admissible (overflow_le_bucket_capacity D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩).2.2.2.2.1)
  rw [show realMatrix (castMap2 γ) = L.hgZero2 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨((frameworkInput D).2.1 _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv h c.1.1)).2 ((congrArg (D.hFinMod · _) b).trans (a.trans (((frameworkInput D).2.1 y c.1.1).1 c.1))),
    modularAction z n (fun x => of_int_cast_abs_le (s x.1 x.2.1) (le_trans (by decide) z)) c.2⟩
include hDistLe6 it ho
theorem bounded_theta_action_matrices_of_invariance (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (g : MonotoneWithAckermannLowerBound F) : BoundedThetaActionMatrices F := fun D R q B b M w r η m l u v γ h => by
  have z : ScaleAtLeast65536 B := le_trans q.sd.1 b
  have a1 := le_apply_of_ground_relation g B
  have a2 := le_apply_of_ground_relation g (F B)
  have a3 := le_apply_of_ground_relation g (F (F B))
  have hBoundF := le_apply_of_ground_relation g (F (F (F B)))
  have hEtaCoord : ∀ i, D.IsAutomorphicForm M w (η · i) := fun i => by
    have := (u.2.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
    rwa [mul_one] at this
  have hCongrLe : D.level2 M ≤ D.level2 3 := roundedWeight_le_scaled m.2.1
  obtain ⟨δ, t1, t2, hDeltaBound⟩ : ∃ δ ∈ D.level2 3, γ * δ⁻¹ ∈ D.level2 M ∧ ∀ i j, |δ.1 i j| ≤ F B :=
    let ⟨t, a, _, c⟩ := (q.gen B b M m).2 γ⁻¹ (roundedWeight_le_scaled (one_dvd 3) (inv_mem h))
    ⟨t⁻¹, inv_mul_cancel_right t⁻¹ γ ▸ mul_mem (hCongrLe c) h, inv_mem_iff.1 (by rwa [_root_.mul_inv_rev, inv_inv]), fun i j => (a i j).2⟩
  have hAutFormula : ∀ β y, (fun i => EntrywiseAnalyticAt.certificateBoxes D β w (η · i) y) = fun i => (D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D β) y ^ w)⁻¹ * η (act2 β y) i := fun β y =>
    funext fun i => div_eq_inv_mul _ _
  have : levelPowerOperator (hFrame7 z) w 0 := ⟨le_trans (by omega) l⟩
  have z' : 65536 ≤ B := z
  obtain ⟨τ, P, -, hP⟩ := vanishing_of_bounds lv hDistLe6 it ho (Z := F (F (F (F B)))) (j := 1) (f := fun y i => EntrywiseAnalyticAt.certificateBoxes D γ w (η · i) y) m.1
    (le_trans z (by omega)) (by rw [Fintype.card_fin]; omega) u.2
    (fun i => by rw [mul_one]; exact ((haStep D).2.2 _ _ _ (isAut_of_mem_congruence h)).2.1 _ (hEtaCoord i))
    ⟨by simpa using u.2.1, fun j φ a => by
      rw [mul_one] at a
      obtain ⟨P, p1, p2⟩ := (u.2.2 j φ).1 ⟨a.1, fun β e => a.2 β (hCongrLe e)⟩
      refine (hb p1).imp fun C c y e => le_of_eq_of_le (congrArg _ ?_) (c _)
      simp only [hAutFormula]
      rw [hom p1, ← p2 _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv h e), ← slash_eq_of_congruence cn a h e, EntrywiseAnalyticAt.certificateBoxes, inv_pow, ← pow_mul, div_eq_inv_mul]⟩
    (fun k e _ => growthBound_scale lv g q b m (e.trans (FirstAuxIndex g (le_ack_six_of_scale_bound z _)))) fun y c => ⟨c.1.1, (v _ (by omega) y c).mono hBoundF, by
      rw [← funext fun i => slash_eq_of_coset cn (hEtaCoord i) t1 t2 c.1.1, hAutFormula]
      exact bounded_projective_coords_smul (v _ (by omega) _ ((small_point_action_bounded lv overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput (le_trans z (by omega)) (q.sd.2.1.1.trans (by omega)) t1
        (fun i j => (hDeltaBound i j).trans (Nat.cast_le.2 a2)) c).mono (FirstAuxIndex g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (isAut_of_mem_congruence t1) c.1.1).1))⟩
  obtain ⟨N, n1, hNSpec⟩ : ∃ N : Matrix (Fin r) (Fin r) ℂ, (∀ i a, flagWeightsSatisfy (A 4 (F (F (F (F B))))) (N i a)) ∧
      ∀ y ∈ D.X, ∀ i, EntrywiseAnalyticAt.certificateBoxes D γ w (η · i) y = ((τ • N) *ᵥ η y) i :=
    ⟨fun i a => (P i).coeff (.single a 1), fun i a => (hP i).2.1 _, fun y e i => ((hP i).2.2 y e).trans (by
      rw [eval_eq_sum_of_linear (hP i).1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)⟩
  have hPowFormula : ∀ n, ∀ y ∈ D.X, ∀ i, EntrywiseAnalyticAt.certificateBoxes D (γ ^ n) w (η · i) y = ((τ • N) ^ n *ᵥ η y) i := fun n => by
    induction n with
    | zero => exact fun y e i => by rw [pow_zero, pow_zero, one_mulVec]; exact slash_eq_of_congruence cn (hEtaCoord i) (one_mem _) e
    | succ n ih =>
      intro y e i
      rw [pow_succ, ← scaleFactor5.K.intSlash_slash_eq_slash_mul cn _ h e, EntrywiseAnalyticAt.certificateBoxes, ih _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv h e), pow_succ, ← mulVec_mulVec, ← funext (hNSpec y e)]
      simp only [EntrywiseAnalyticAt.certificateBoxes, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  obtain ⟨n, n0, hnLeIndex, nm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (grading_rep lv m.1).2.1.ne' h
  have dt := congrArg det (show (τ • N) ^ n = 1 from Matrix.ext fun i a => sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 u.1 (((τ • N) ^ n - 1) i) (funext fun y => (Finset.sum_apply _ _ _).trans
      ((congrFun (sub_mulVec _ _ (η y)) i).trans (sub_eq_zero.2 ((hPowFormula n y y.2 i).symm.trans
        ((slash_eq_of_congruence cn (hEtaCoord i) nm.1.1 y.2).trans (congrFun (one_mulVec _) i).symm))))) a))
  rw [det_pow, det_smul, det_one, Fintype.card_fin] at dt
  replace hnLeIndex := hnLeIndex.trans ((grading_rep lv m.1).2.2.trans (finiteIndex g (isBoundedDatum_mono3 q.sd b) m))
  have hBoundA := ThetaCoordinateBounds.le_ack_iterate2 4 (F (F (F (F B))))
  have e : A 5 (A 4 (F (F (F (F B))))) ≤ F^[9] B := (ack_iterate_comp _ _ _).trans_le ((g.le _).trans (ground_iterate_mono_index g (j := 5) (k := 9) (by omega) B))
  generalize A 4 _ = Y at n1 hBoundA e
  have y : ScaleAtLeast65536 Y := le_trans z (by omega)
  refine ⟨τ • N, fun i a => ?_, hNSpec⟩
  have : levelPowerOperator (hFrame7 y) r 0 := ⟨show r ≤ Y by omega⟩
  have : levelPowerOperator (hFrame7 y) n 0 := ⟨show n ≤ Y by omega⟩
  have : smallCols ℂ (hFrame7 y) N 0 := ⟨fun x => n1 x.1 x.2.1⟩
  have hPolySet : ArithmeticCompatibleForms ℂ ((hFrame7 y).affineLineGrading 99) fun p : Unit × ℂ => (p.2 ^ r * N.det) ^ n - 1 := bracket2 _ 99
  have : smallCols ℂ (hcLe3 y) τ 2 := ⟨bounded_coords_mono (everyAtom.coordinate_height_transfer.1 Unit ℂ _ ((hFrame7 y).exists_model_with_given_periods 99) (Nat.zero_le _) (le_affineLineGrading_of_le _ _ 99) () τ (·.elim)
    (dependent_of_nontrivial_root hPolySet (sub_eq_zero.2 dt) ⟨0, by simp [i.pos.ne', n0.ne']⟩)) ((ack_monotone 1 (double_ack_level_le_ack_six y 99)).trans_eq (ack_iterate_comp 1 1 Y))⟩
  have : smallCols ℂ (hcLe3 y) (N i a) 0 := ⟨fun _ => n1 i a⟩
  have := K.degreeBlock (K := ℂ) (hcLe3 y) 5 (b := τ * N i a)
  exact weight_mono4 (this ()) e

end PureShimuraBounds2.ThetaCoordinateBounds.Morphism3
