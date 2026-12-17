/- Reading edition
Combines bounds for products of theta coordinates, transformed forms and congruence
generators to establish uniform height data for bounded domains.
-/

import P.SpecialPoints.H.HeightLevelArithmeticClosure
import P.SpecialPoints.S.SmallPointActionBoundedness
import P.PureShimura.W.WronskianSlashAndTwistedAutomorphy
import P.PureShimura.R.RationalMatrixActionsAndCongruence

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.ThetaProductBounds
open Matrix MvPolynomial PureShimura2 PureShimura2.Datum2 PureShimuraBounds2.K
open PureShimura2.H (modularAction)
open PureShimura2.heightSubmodule (exceptionRateNNReal ratMatrixToComplex DomainSizeBound)
open PureShimura2.heightSubmodule.P (map_mul_sq slash_of_integral_eq slash_eq_of_invariant action_mem_domain det_ne_zero_of_equivariant automorphic_of_tuple_coord automorphic_pow)
open PureShimura2.Z.logT (intMatrixSubring exists_integral_conjugate exists_mem_congruence_eq_one_add_smul congr_one_of_mem_congruence basisChange_of_mem_congruence basisChange_mul basisChange_inv isUnit_det_of_basisChange smul_mem_integral_of_den_dvd)
open PureShimura2.LinearGroup.Ab (homogeneousCoeffs_of_level_dvd)
open PureShimuraBounds2.ThetaCoordinateBounds (HasBoundedProjectiveCoords fiberTranslationCentralizer Db Val HasScaledHomogeneousExpansion le_apply_of_ground_relation ground_iterate_mono_index ack_iterate_mono_index2 isBoundedDatum_mono3 weight_mono4 complex_invariant_mono)
variable {D : Datum2} {α : SquareMatrix D.n ℚ} {q k n r M Z : ℕ} {f : Vec2 D.n ℝ → ℂ} {θ g : Vec2 D.n ℝ → Fin r → ℂ} {y : Vec2 D.n ℝ} {F : ℕ → ℕ} {S : Scheme2}
  (lv : PureShimura2.F.CanonicalHeights2) (it : HasLocalProductExpansion.AlgebraicRelationProperty) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL)

theorem hMax2 {κ : Type} [Fintype κ] (i₀ : κ) (x : κ → ℂ) : ∃ i, ‖x‖ ≤ ‖x i‖ :=
  have : Nonempty κ := ⟨i₀⟩
  (Finite.exists_max fun i => ‖x i‖).imp fun _ h => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem bounded_rat_cast_real {z : ℚ} (h : flagWeightsSatisfy Z z) : flagWeightsSatisfy Z (z : ℝ) := h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom z P).trans (by rw [u.2.2.2, map_zero])⟩
def thetaPowerProducts (θ g : Vec2 D.n ℝ → Fin r → ℂ) (n : ℕ) (x : Vec2 D.n ℝ) (p : Fin r × Fin r) : ℂ := θ x p.1 ^ n * g x p.2
theorem theta_power_products_bounded (B : ScaleAtLeast65536 Z) (l : n ≤ Z) (a : HasBoundedProjectiveCoords Z (θ y)) (b : HasBoundedProjectiveCoords Z (g y)) : HasBoundedProjectiveCoords (A 2 Z) (thetaPowerProducts θ g n y) := by
  obtain ⟨a0, s, s0, a⟩ := a
  obtain ⟨base2, t, t0, b⟩ := b
  obtain ⟨i, u⟩ := Function.ne_iff.1 a0
  obtain ⟨j, v⟩ := Function.ne_iff.1 base2
  refine ⟨Function.ne_iff.2 ⟨(i, j), mul_ne_zero (pow_ne_zero n u) v⟩, s ^ n * t, mul_ne_zero (pow_ne_zero n s0) t0, fun p => ?_⟩
  rw [thetaPowerProducts, mul_mul_mul_comm, ← mul_pow]
  exact matchesActivity_rho B (IsPadicLimit B (j := 0) (a p.1) l) (PureShimuraBounds2.heightSubmodule.height_bound_iterate (b p.2))
theorem theta_power_products_height_dominated (W : HasLocalProductExpansion.LaurentPoly D 3 θ k) {c : ℝ} (h : ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖g y j‖) : Db D ((n + 1) * k) (thetaPowerProducts θ g n) := by
  refine ⟨Nat.mul_pos n.succ_pos W.1, fun j f m => ?_⟩
  rw [mul_comm _ k, mul_assoc] at m
  obtain ⟨P, p, e⟩ := (W.2 _ f).1 m
  obtain ⟨C, b⟩ := ThetaCoordinateBounds.Morphism3.hb p
  refine ⟨|C| * |c| ^ j, fun y u => ?_⟩
  obtain ⟨l, v⟩ := h y u
  obtain ⟨i, w⟩ := hMax2 l (θ y)
  have t : ‖θ y‖ ^ (n + 1) ≤ |c| * ‖thetaPowerProducts θ g n y‖ := by
    have := norm_le_pi_norm (thetaPowerProducts θ g n y) (i, l)
    rw [thetaPowerProducts, norm_mul, norm_pow] at this
    rw [pow_succ]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w n) v (norm_nonneg _) (by positivity)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left this (abs_nonneg c)))
  rw [e y u, mul_assoc, ← mul_pow]
  refine (b _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) t j
theorem height_bound_modular_action (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (z : ScaleAtLeast65536 Z) (n : D.n ≤ Z) (h : D.EquivariantBasisChanges D α) (s : ReducedFourVertexData Z α) (c : fiberTranslationCentralizer D Z y) :
    fiberTranslationCentralizer D (A 1 Z) (modularAction D α y) := by
  obtain ⟨-, -, a, b, -⟩ := map_arithmeticAction2 D D _ _ y h (L.compatible_of_admissible (overflow_le_bucket_capacity D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩).2.2.2.2.1)
  exact ⟨((frameworkInput D).2.1 _ (action_mem_domain h c.1.1)).2 ((congrArg (D.hFinMod · _) b).trans (a.trans (((frameworkInput D).2.1 y c.1.1).1 c.1))),
    ThetaCoordinateBounds.Morphism3.modularAction z n (fun x => bounded_rat_cast_real (s x.1 x.2.1)) c.2⟩
theorem co (G : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (sd : isBoundedDatum D Z) (l : logT M Z) (c : fiberTranslationCentralizer D Z y) : coeffBound2 (F (F Z)) (offsetBound D ((S.C D).θ M)) := by
  have z : realMatrix (0 : SquareMatrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.inducedMap D D 0 y M M Z sd sd l l (fun _ _ => AlgebraicHeight.bounded_zero3 (l.1.trans_le l.2.2)) c.2
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], c.1.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact c.1.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M Z sd l).r
  have B : ScaleAtLeast65536 (F Z) := sd.1.trans (le_apply_of_ground_relation G Z)
  generalize (S.C D).θ M = θ at *
  have := everyAtom.complex_equivalence_extension.hcLe3 B
  have : levelPowerOperator (hcLe3 B) ((S.C D).r M) 0 := ⟨r⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 B) d).comp
  have e : coeffBound2 (A 9 (F Z)) fun x : Fin ((S.C D).r M) → ℂ => ∃ a, scaledThetaPairs D.X θ (fun _ => θ y) (x, a) := predicate_bound_at_level (hcLe3 B) 9
  have e' : (fun x : Fin ((S.C D).r M) → ℂ => ∃ a, scaledThetaPairs D.X θ (fun _ => θ y) (x, a)) = offsetBound D θ := _root_.funext fun x => propext
    ⟨fun ⟨_, u, m, s, _, a, _, b⟩ => ⟨u, m, s, a, congrArg Prod.fst b⟩,
      fun ⟨u, m, s, a, b⟩ => ⟨_, u, m, s, 1, a, one_ne_zero, Prod.ext b rfl⟩⟩
  rw [e'] at e
  exact complex_invariant_mono e (G.le _)

include lv it in
theorem rowSchedule {𝒯} (B : D.Base 3 θ 𝒯) (W : HasLocalProductExpansion.LaurentPoly D 3 θ k) (p : 0 < M) (m : D.IsAutomorphicForm M k f) : ∃ c : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ c * ‖θ y‖ := by
  have L := SubdataAndModularForms.J.grading_rep (D := D) lv p
  obtain ⟨P, o, e⟩ := it D 3 _ θ 𝒯 (by decide) dvd_rfl B k 1 _ f m.1 W ⟨L.1, ⟨L.2.1.ne'⟩⟩ fun γ i y u => by
    rw [mul_one]; exact m.2 γ i.1 y u
  refine (ThetaCoordinateBounds.Morphism3.channelSide o 1).imp fun c h y u => ?_
  have ρ := norm_pos_iff.2 (B.model.ne y u)
  have := h _ (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ρ.ne']) _ (e (‖θ y‖ : ℂ)⁻¹ y u)
  rwa [pow_one, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀' ρ] at this
include cn sl
theorem transform_mem_level_three_mul_sq (h : D.EquivariantBasisChanges D α) (a : q • α ∈ intMatrixSubring D.n) (a' : q • α⁻¹ ∈ intMatrixSubring D.n) (m : D.IsAutomorphicForm 3 k f) : D.IsAutomorphicForm (3 * q ^ 2) k (PureShimura2.heightSubmodule.exists_lattice_matrix_factorization α k f) := by
  obtain ⟨M, -, s⟩ := (sl D α h).1 3 three_pos
  refine ⟨(s k f m).1, fun γ i y u => ?_⟩
  obtain ⟨S, s, e⟩ := exists_integral_conjugate h a a' dvd_rfl (congr_one_of_mem_congruence i)
  obtain ⟨δ, d, e'⟩ := exists_mem_congruence_eq_one_add_smul (basisChange_mul (basisChange_mul h (basisChange_of_mem_congruence i)) (basisChange_inv h)) s e
  have e1 := map_mul_sq cn (α := α) (k := k) (f := f) (basisChange_of_mem_congruence i) u
  have e2 := map_mul_sq cn (α := castMap2 δ) (k := k) (f := f) h u
  rw [slash_of_integral_eq] at e1 e2
  rw [e', mul_assoc, nonsing_inv_mul _ (isUnit_det_of_basisChange h), mul_one, e1] at e2
  have hValEq : PureShimura2.heightSubmodule.exists_lattice_matrix_factorization α k (EntrywiseAnalyticAt.certificateBoxes D δ k f) y = PureShimura2.heightSubmodule.exists_lattice_matrix_factorization α k f y := congrArg (· / _) (slash_eq_of_invariant cn m d (action_mem_domain h u))
  exact ((div_eq_iff (pow_ne_zero k (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) u).1)).1 (e2.trans hValEq)).trans (mul_comm _ _)
include lv it
theorem low {𝒯} (B : D.Base 3 θ 𝒯) (W : HasLocalProductExpansion.LaurentPoly D 3 θ k) (h : D.EquivariantBasisChanges D α) :
    ∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖PureShimura2.heightSubmodule.exists_lattice_matrix_factorization α k (θ · j) y‖ := by
  obtain ⟨M, p, s⟩ := (sl D _ (basisChange_inv h)).1 3 three_pos
  choose c hc using fun i => rowSchedule lv it (f := PureShimura2.heightSubmodule.exists_lattice_matrix_factorization α⁻¹ k (θ · i)) B W p (s k _ (automorphic_of_tuple_coord W i))
  obtain ⟨C, l⟩ := Finite.exists_le c
  refine ⟨C, fun y u => ?_⟩
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (B.model.ne y u)
  obtain ⟨i, a⟩ := hMax2 i₀ (θ y)
  obtain ⟨j, b⟩ := hMax2 i₀ (θ (modularAction D α y))
  have e := map_mul_sq cn (α := α⁻¹) (k := k) (f := (θ · i)) h u
  rw [nonsing_inv_mul _ (isUnit_det_of_basisChange h), ← show castMap2 (1 : IntGL D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, slash_of_integral_eq,
    slash_eq_of_invariant cn (automorphic_of_tuple_coord W i) (one_mem _) u] at e
  refine ⟨j, a.trans ((congrArg norm e).trans_le ?_)⟩
  change ‖PureShimura2.heightSubmodule.exists_lattice_matrix_factorization α⁻¹ k (θ · i) (modularAction D α y) / D.idx5 (ratMatrixToComplex α) y ^ k‖ ≤ |C| * ‖θ (modularAction D α y) j / D.idx5 (ratMatrixToComplex α) y ^ k‖
  rw [norm_div, norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hc i _ (action_mem_domain h u)).trans (mul_le_mul ((l i).trans (le_abs_self C)) b (norm_nonneg _) (abs_nonneg C)))
    (norm_nonneg _)

variable (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (G : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S)
include ho overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput G nm
theorem bounded_theta_product_expansions_of_setup (paired_bounds_of_height_and_growth : ThetaChartSetup.TorsionEmbeddingInputs F) (va : ThetaChartSetup.CanonicalThetaValueBounds F S) {B Y : ℕ} (sd : isBoundedDatum D B) (W : HasLocalProductExpansion.LaurentPoly D 3 ((S.C D).θ 3) k) (k1_2 : k ≤ B) (r1 : (S.C D).r 3 ≤ B)
    (c : fiberTranslationCentralizer D B y) (l : q ≤ B) (p : 0 < q) (d : DomainSizeBound D q α) (s : ReducedFourVertexData B α) (hIterLe17 : F^[30] B ≤ Y) : BoundedThetaProductExpansions (S.C D) k Y y α := by
  have u := le_apply_of_ground_relation G
  have up : ∀ j ≤ 30, F^[j] B ≤ Y := fun j e => (ground_iterate_mono_index G e B).trans hIterLe17
  have : levelPowerOperator (hFrame7 sd.1) q 0 := ⟨l⟩
  have hDivisible : logT (3 * q ^ 2) (F B) := ⟨by positivity, dvd_mul_right _ _, ThetaCoordinateBounds.Morphism3.FirstAuxIndex G (le_ack_six_of_scale_bound sd.1 _)⟩
  have exists_singleton_norm_lower_bound : logT 3 B := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have f1 := fun i => transform_mem_level_three_mul_sq cn sl d.1.1 (smul_mem_integral_of_den_dvd d.1.2) (smul_mem_integral_of_den_dvd d.2.1.2) (automorphic_of_tuple_coord W i)
  generalize 3 * q ^ 2 = M at hDivisible f1
  have s1 := isBoundedDatum_mono3 sd (u B)
  have N := nm.nm D M _ s1 hDivisible
  obtain ⟨k', hKSpec, bs⟩ := N.bs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero bs.2.1.ne'
  have hLe := (u B).trans (u _)
  have hLeF := hLe.trans (u _)
  have hSpecialLinear : ScaleAtLeast65536 (F (F B)) := le_trans sd.1 hLe
  have : levelPowerOperator (hFrame7 hSpecialLinear) n 0 := ⟨n.le_succ.trans hKSpec⟩
  have : levelPowerOperator (hFrame7 hSpecialLinear) k 0 := ⟨k1_2.trans hLe⟩
  have : levelPowerOperator (hFrame7 hSpecialLinear) ((S.C D).r M) 0 := ⟨N.r⟩
  have : levelPowerOperator (hFrame7 hSpecialLinear) ((S.C D).r 3) 0 := ⟨r1.trans hLe⟩
  have sz : n + 1 + (S.C D).r M + k + (S.C D).r 3 * (S.C D).r 3 ≤ F (F (F B)) := ThetaCoordinateBounds.Morphism3.FirstAuxIndex G (le_ack_six_of_scale_bound hSpecialLinear _)
  have hLeIter : F ≤ F^[3] := fun x => ground_iterate_mono_index G (j := 1) (k := 3) (by decide) x
  have hVal : Val F D (F B) ((S.C D).θ M) := va D M _ s1 hDivisible
  have v3 : Val F D B ((S.C D).θ 3) := va D 3 B sd exists_singleton_norm_lower_bound
  have hLv := fun i => homogeneousCoeffs_of_level_dvd lv hDivisible.2.1 (automorphic_of_tuple_coord W i)
  have T : ∀ g : _ → Fin _ → ℂ, (∀ j, D.IsAutomorphicForm M k (g · j)) → (∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖(S.C D).θ 3 y‖ ≤ |c| * ‖g y j‖) →
      (∀ Z ≥ B, ∀ x, fiberTranslationCentralizer D Z x → HasBoundedProjectiveCoords (F (F Z)) (g x)) → ∀ i, HasScaledHomogeneousExpansion D (flagWeightsSatisfy Y) k ((S.C D).θ M) fun x j => thetaPowerProducts ((S.C D).θ 3) g n x (i, j) := by
    rintro g fg ⟨c, hc⟩ hBound i
    obtain ⟨t, P, t0, h⟩ := ThetaCoordinateBounds.Morphism3.kernel_test_holds lv (fun D M a b => ⟨_, _, _, ((S.C D).base M a b).1⟩) it ho (ThetaCoordinateBounds.ground_iterated_scale G (j := 3) (by decide)) D B
      (ThetaCoordinateBounds.BoundedFormData.mono hLeIter le_rfl (paired_bounds_of_height_and_growth D B sd).1) _ hLeF M (n + 1) _ _ k _ (thetaPowerProducts ((S.C D).θ 3) g n) (ThetaCoordinateBounds.level_bound_mono2 hDivisible ((u _).trans (u _))) (by simpa using sz)
      (ThetaCoordinateBounds.faithful_of_theta_system bs) (ThetaCoordinateBounds.Val.mono hLeIter ((u _).trans (u _)) hVal)
      (fun p => by rw [add_one_mul]; exact PureShimura2.LinearGroup.Ab.homogeneous_mul (automorphic_pow (hLv p.1) n) (fg p.2)) (theta_power_products_height_dominated W hc) fun Z z x m =>
        (theta_power_products_bounded (le_trans sd.1 ((hLeF.trans z).trans ((u Z).trans (u _)))) ((n.le_succ.trans hKSpec).trans (G.mono (G.mono (hLeF.trans z))))
          ((v3 Z (hLeF.trans z) x m).mono (u _)) (hBound Z (hLeF.trans z) x m)).mono ((ack_iterate_mono_index2 (by decide) _).trans (G.le _))
    exact ⟨t, fun j => P (i, j), t0, fun j => ⟨(h _).1, fun m => weight_mono4 ((h _).2.1 m) (up 30 le_rfl), (h (i, j)).2.2⟩⟩
  have b := ((S.C D).base 3 (by decide) dvd_rfl).1
  refine ⟨M, n + 1, hDivisible.1, hDivisible.2.1, (ThetaCoordinateBounds.faithful_of_theta_system bs).2, (le_trans (by omega) sz).trans (up 3 (by decide)), f1,
    complex_invariant_mono (co G nm s1 hDivisible (c.mono (u B))) (up 3 (by decide)), (hVal _ le_rfl y (c.mono (u B))).mono (up 2 (by decide)),
    (v3 B le_rfl y c).mono (up 1 (by decide)), fun i => ⟨T _ hLv ⟨1, fun y m => ?_⟩ (fun Z z x m => (v3 Z z x m).mono (u _)) i,
      T (fun x j => PureShimura2.heightSubmodule.exists_lattice_matrix_factorization α k (exceptionRateNNReal (S.C D) j) x) f1 (low lv it cn sl b W d.1.1) (fun Z z x m => ?_) i⟩⟩
  · simpa only [abs_one, one_mul] using hMax2 i _
  · have z' := isBoundedDatum_mono3 sd z
    have := ThetaCoordinateBounds.Morphism3.bounded_projective_coords_smul (v3 _ (z.trans (u Z)) _ ((height_bound_modular_action overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput z'.1 z'.2.1.1 d.1.1 (ThetaCoordinateBounds.rational_matrix_bound_mono s z) m).mono (ThetaCoordinateBounds.Morphism3.FirstAuxIndex G le_rfl)))
      (inv_ne_zero (pow_ne_zero k (det_ne_zero_of_equivariant cn d.1.1 m.1.1)))
    simp only [← div_eq_inv_mul] at this
    exact this
variable (cm : ValuationMatrixBounds.IsSpecialPoint F) (paired_bounds_of_height_and_growth : ThetaChartSetup.TorsionEmbeddingInputs F) (va : ThetaChartSetup.CanonicalThetaValueBounds F S) (wr : ThetaChartSetup.WronskianPowerRepresentation F S)
include height_bound_of_offdiag cm paired_bounds_of_height_and_growth va wr
theorem uniform_theta_data_of_iterate_bound {H : ℕ → ℕ} (hH : ∀ x, F^[30] x ≤ H x) {R R' : ℕ} (sd : isBoundedDatum D R) (l : F (F (F R)) ≤ R') : isAdmissibleRange H (S.C D) R' := by
  have u := le_apply_of_ground_relation G
  have hTrans := (u _).trans l
  have l1 := (u _).trans hTrans
  have hTrans2 := (u _).trans l1
  have exists_singleton_norm_lower_bound : ∀ x, ScaleAtLeast65536 x → logT 3 x := fun x b => ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
  have s1 := isBoundedDatum_mono3 sd (u R)
  have N := nm.nm D 3 R sd (exists_singleton_norm_lower_bound R sd.1)
  obtain ⟨k, k1_2, bs⟩ := N.bs
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨y, m, a, e⟩ := cm D R _ sd le_rfl
  have hReg : fiberTranslationCentralizer D (F R) y := ⟨⟨m.1, e⟩, a⟩
  obtain ⟨t, Q, t0, h⟩ := wr D 3 _ s1 (exists_singleton_norm_lower_bound _ s1.1) c k k1_2 bs
  have cN : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have : levelPowerOperator (hFrame7 s1.1) c.N 0 := ⟨cN.trans s1.2.1.1⟩
  have : levelPowerOperator (hFrame7 s1.1) k 0 := ⟨k1_2⟩
  have : levelPowerOperator (hFrame7 s1.1) ((S.C D).r 3) 0 := ⟨N.r⟩
  refine ⟨isBoundedDatum_mono3 sd hTrans2, ThetaCoordinateBounds.congruence_generation_mono ((paired_bounds_of_height_and_growth D R sd).1.gen R le_rfl 3 (exists_singleton_norm_lower_bound R sd.1)) l1, weight_mono4 N.ζ l1, complex_invariant_mono (co G nm s1 (exists_singleton_norm_lower_bound _ s1.1) hReg) l, c, k, t⁻¹, y,
    (ThetaCoordinateBounds.faithful_of_theta_system bs).2, (ThetaCoordinateBounds.Morphism3.FirstAuxIndex G (le_ack_six_of_scale_bound s1.1 _)).trans hTrans, ⟨inv_ne_zero t0, fun I => ⟨Q I, by rw [mul_comm]; exact (h I).1,
      fun ν => weight_mono4 ((h I).2.1 ν) hTrans, fun x v => (congrArg (t⁻¹ * ·) ((h I).2.2 x v)).trans (inv_mul_cancel_left₀ t0 _)⟩⟩, hReg.mono l1,
    fun B b q lq α p d s => bounded_theta_product_expansions_of_setup lv it cn sl ho overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput G nm paired_bounds_of_height_and_growth va (isBoundedDatum_mono3 sd (hTrans2.trans b)) (ThetaCoordinateBounds.faithful_of_theta_system bs).2 (k1_2.trans (l1.trans b))
      (N.r.trans (l1.trans b)) (hReg.mono (l1.trans b)) lq p d s (hH B)⟩
theorem generatorInAdjoin (D : Datum2) (R : ℕ) (sd : isBoundedDatum D R) : isAdmissibleRange (hxPolar^[3] F) (S.C D) (hxPolar^[3] F R) := by
  rw [ThetaCoordinateBounds.iterNinetyNine_iterate]
  exact uniform_theta_data_of_iterate_bound lv it cn sl ho overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput height_bound_of_offdiag G nm cm paired_bounds_of_height_and_growth va wr (ground_iterate_mono_index G (by norm_num)) sd (ground_iterate_mono_index G (j := 3) (by norm_num) R)

end PureShimuraBounds2.heightSubmodule.ThetaProductBounds
