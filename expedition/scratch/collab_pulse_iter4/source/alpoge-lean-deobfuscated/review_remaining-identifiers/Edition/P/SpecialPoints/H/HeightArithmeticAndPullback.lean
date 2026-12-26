/- Reading edition
Tracks how bounded complexity grows under addition, subtraction, sums, matrix products and
matrix vector products, bounds Killing form scale factors, and assembles the finite set
pullback reduction.
-/

import P.SpecialPoints.R.RationalSubdomainEmbeddings
import P.SpecialPoints.C.ComplexityBoundBookkeeping
import P.SpecialPoints.K.KillingFormRationalityUnderEmbedding
import P.SpecialPoints.A.AdjointIntertwiningRealCast

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.CurveValuation
open PureShimura2 Matrix PureShimura2.L Function IntegralityBounds
open W (isIrreducibleDatum)
open SubdataAndModularForms (queryKey coefficientSpace GradingRep ModelDimensionFormula)
open EntrywiseAnalyticAt.P (base_point_mem_domain channelSide)
section
variable {S j n : ℕ} (b : ScaleAtLeast65536 S) {K : Type} [Field K] {x y : K} {H D : Datum2}
include b
theorem intStep : AlgebraicHeight.scale2^[4] (A j S) ≤ A (j + 1) S := (AlgebraicHeight.iterate_le_A_one_of_large (Setup6.hundred_le_lam b)).trans_eq Setup6.A_succ_eq.symm
theorem height_bound_mul2 (h : flagWeightsSatisfy (A j S) x) (k : flagWeightsSatisfy (A j S) y) : flagWeightsSatisfy (A (j + 1) S) (x * y) := weight_mono4 (AlgebraicHeight.bounded_mul6 h k (Setup6.constantLift b (by norm_num))) (intStep b)
theorem add_mem6 (h : flagWeightsSatisfy (A j S) x) (k : flagWeightsSatisfy (A j S) y) : flagWeightsSatisfy (A (j + 1) S) (x + y) := weight_mono4 (AlgebraicHeight.bounded_add4 h k (Setup6.constantLift b (by norm_num))) (intStep b)
theorem height_bound_sub2 (h : flagWeightsSatisfy (A j S) x) (k : flagWeightsSatisfy (A j S) y) : flagWeightsSatisfy (A (j + 2) S) (x - y) := by
  have o : 1 ≤ A j S := Setup6.constantLift b (by norm_num)
  have := add_mem6 b (weight_mono4 h (ack_iterate_mono_index2 j.le_succ S)) (height_bound_mul2 b (AlgebraicHeight.of_int_cast_abs_le (c := -1) (by rw [abs_neg, abs_one]; exact_mod_cast o) o) k)
  rwa [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
theorem height_bound_sum2 (l : n ≤ S) {f : Fin n → K} (h : ∀ i, flagWeightsSatisfy (A j S) (f i)) : flagWeightsSatisfy (A (j + 1) S) (∑ i, f i) :=
  weight_mono4 (AlgebraicHeight.bounded_sum4 ((Finset.card_fin n).trans_le (Setup6.standardProductBasis l)) fun i _ => h i) (intStep b)
theorem bounded_matrix_mul2 {σ τ : Type} {P : Matrix σ (Fin n) ℚ} {Q : Matrix (Fin n) τ ℚ} (l : n ≤ S) (h : ReducedFourVertexData (A j S) P) (k : ReducedFourVertexData (A j S) Q) :
    ReducedFourVertexData (A (j + 2) S) (P * Q) := fun i t => height_bound_sum2 b l fun a => height_bound_mul2 b (h i a) (k a t)
theorem mulVec_mem4 {n' : ℕ} {P : Matrix (Fin n') (Fin n) ℚ} {v : Vec2 n ℝ} (l : n ≤ S) (h : ReducedFourVertexData S P) (s : ∀ i, flagWeightsSatisfy (A j S) (v i)) (i) :
    flagWeightsSatisfy (A (j + 2) S) ((realMatrix P *ᵥ v) i) := height_bound_sum2 b l fun a => height_bound_mul2 b (weight_mono4 (K.EqualityExpansion.height_bound_map (Rat.castHom ℝ) (h i a)) (le_ack_iterate2 j S)) (s a)
theorem killing_matrix_bound_of_small (s : Small2 D.L S) : ReducedFourVertexData (A 3 S) (killingMatrix2 D.L ℚ) := fun i k => by
  have o : 1 ≤ S := le_trans (by norm_num) b
  show flagWeightsSatisfy _ (((D.L.c i * D.L.c k).trace : ℤ) : ℚ)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  exact height_bound_sum2 b s.1 fun a => height_bound_sum2 b s.1 fun t => height_bound_mul2 (j := 0) b (AlgebraicHeight.of_int_cast_abs_le (s.2 ..) o) (AlgebraicHeight.of_int_cast_abs_le (s.2 ..) o)
theorem hDegBound7 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {q : ℚ} (hSmallH : Small2 H.L S) (hSmallD : Small2 D.L S) (s : isIrreducibleDatum H) (h : ReducedFourVertexData (A 3 S) φ)
    (k : φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ) (q0 : 0 ≤ q) {Z : ℕ} (l : A 8 S ≤ Z) :
    ∃ a : ℕ, (Z.factorial : ℝ) * q = a ∧ a ≤ Z.factorial * Z := by
  obtain ⟨i, t, n⟩ : ∃ i t, killingMatrix2 H.L ℚ i t ≠ 0 := by
    by_contra! z
    have : NeZero H.n := ⟨(ModularFunctionBounds.GaloisTransferData.hNormLeR s).ne'⟩
    exact killing_det_ne_zero (R := ℚ) H.mem (by rw [show killingMatrix2 H.L ℚ = 0 from Matrix.ext z, det_zero])
  have a := bounded_matrix_mul2 b hSmallD.1 (bounded_matrix_mul2 b hSmallD.1 (P := φᵀ) (fun i j => h j i) (killing_matrix_bound_of_small b hSmallD)) (rational_matrix_bound_mono h (ack_iterate_mono_index2 (by omega) S)) i t
  rw [k, Matrix.smul_apply, smul_eq_mul] at a
  have := height_bound_mul2 b a (K.EqualityExpansion.bounded_inv (weight_mono4 (killing_matrix_bound_of_small b hSmallH i t) (ack_iterate_mono_index2 (by omega) S)))
  rw [mul_inv_cancel_right₀ n] at this
  obtain ⟨d, u⟩ := (K.everyAtom.algebraic_height_properties _ _ (K.EqualityExpansion.height_bound_map (Rat.castHom ℂ) this)).2.2.2.2.2.2 q rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos (d.trans l)
  refine ⟨c * q.num.natAbs, ?_, Nat.mul_le_mul (Nat.le_of_dvd Z.factorial_pos (Dvd.intro_left _ hc.symm))
    ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le u)).trans l)⟩
  rw [hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 q0), mul_comm (q.den : ℝ), mul_assoc]
  exact congrArg _ (by exact_mod_cast q.den_mul_eq_num)
end
variable {F : ℕ → ℕ} {D : Datum2} {R : ℕ}
theorem exists_scaled_trace_projection (h : BoundedIrreducibleDecomposition F) (s : isBoundedDatum D R) : ∃ m E π ι, IsProductDecomp (m := m) D E π ι ∧ ∀ j, Small2 (E j).L (F R) ∧ ReducedFourVertexData (F R) (π j) ∧ ReducedFourVertexData (F R) (ι j) := by
  obtain ⟨m, E, π, ι, a, p⟩ := h D R s
  have x := fun j => smooth_hypersurfaces_result (a j).2.2.2.2.1 base_point_mem_domain
  refine ⟨m, fun j => channelSide (x j), π, ι, ⟨fun j => ⟨fun e => (a j).2.1.1 ?_, (a j).2.1.2⟩, fun j => ⟨(a j).2.2.2.2.1.1, fun y t =>
    (EntrywiseAnalyticAt.P.rebased_domain_eq (x j)).ge ((a j).2.2.2.2.1.2 y t)⟩, fun j => (a j).2.2.2.2.2.1, fun i j => (a j).2.2.2.2.2.2 i, fun y t =>
      (Finset.sum_congr rfl fun j _ => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (ratMatrixToReal_mul (ι j) (π j)).symm)).trans (p y t),
        fun _ => rfl⟩, fun j => ⟨(a j).1.2.1, (a j).2.2.1, (a j).2.2.2.1⟩⟩
  obtain ⟨g, g', -, -, u, f⟩ := Z.Lattice5.exists_inverse_pair_moving_base (x j)
  rw [← one_mulVec (E j).y₀, ← mul_eq_one_comm.1 u, ← mulVec_mulVec, f.trans e, mulVec_zero]
theorem agreeOff {M w r Z : ℕ} {η : Vec2 D.n ℝ → Fin r → ℂ} (h : scaleFactor5.ExpansionTermIndex M w η) (l : w ≤ Z) {ι : Type} [Finite ι] (v : ι → Vec2 D.n ℝ)
    (m : ∀ i, v i ∈ D.X) : ∃ g ∈ CorrespondenceActsOnThetaBases D (D.level2 M) Z.factorial, ∀ i, g (v i) ≠ 0 := by
  obtain ⟨⟨𝒯, a, -⟩, hTSpec, f, -⟩ := h
  obtain ⟨t, ht⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun i => η (v i)) fun i => a.model.ne _ (m i)
  obtain ⟨e, he⟩ := Nat.dvd_factorial hTSpec l
  have s : (∑ i, (t fun j => if i = j then 1 else 0) • fun y => η y i) ∈ CorrespondenceActsOnThetaBases D (D.level2 M) w :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (f i)
  refine ⟨_ ^ e, ⟨pow_mem (S := EntrywiseAnalyticAt.P.relMatrix D) s.1 e, fun γ c y u => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ c y u, mul_pow, ← pow_mul, he]⟩, fun i => pow_ne_zero e fun z => ht i (Eq.trans ?_ z)⟩
  rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem finite_set_pullback_reduction (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (tensor2 : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (g : MonotoneWithAckermannLowerBound F) : FiniteSetPullbackReduction F := fun de hArg hs D D' α z M R s s' lv sq az p => by
  obtain ⟨m, E, π, ι, c, e⟩ := exists_scaled_trace_projection de s
  have h : mappedPoly D D' (realMatrix α) z := ⟨MatrixSubspaceSizeProperties.real_ad_intertwine p.lie, p.lieCenter.1, p.mem⟩
  have r := le_apply_of_ground_relation g R
  have b : ScaleAtLeast65536 (F R) := le_trans s.1 r
  have r1 := le_ack_iterate2 9 (F R)
  have r2 : F (A 9 (F R)) ≤ F (F (F R)) := g.mono (g.le _)
  have hBound := (le_apply_of_ground_relation g _).trans r2
  have hErr := s.2.1.1.trans r
  have hYZeroMem : ∀ i, flagWeightsSatisfy (A 0 (F R)) (D.y₀ i) := fun i => weight_mono4 (s.2.2 (i, ())) r
  have hStepE := fun j => mulVec_mem4 b hErr (e j).2.1 hYZeroMem
  have hEBound : ∀ j, isBoundedDatum (E j) (A 9 (F R)) := fun j => ⟨Setup6.hundred_le_lam b, ⟨(e j).1.1.trans r1, fun i k t => ((e j).1.2 i k t).trans (Nat.cast_le.2 r1)⟩,
    fun i => by rw [c.b j]; exact weight_mono4 (hStepE j i.1) (ack_iterate_mono_index2 (by omega) _)⟩
  have hZeroStep := fun j => bounded_matrix_mul2 (j := 0) b hErr (rational_matrix_bound_mono sq r) (e j).2.2
  choose q sq_le_mul_self using fun j => MatrixSubspaceSizeProperties.killing_form_pullback_proportional (E j) D' _ (c.s j) (intertwines_ad_comp_inclusion c p.lie j)
  choose a exists_fourth_roots al using fun j => hDegBound7 b (e j).1 (isBoundedDatum_mono3 s' r).2.1 (c.s j) (rational_matrix_bound_mono (hZeroStep j) (ack_iterate_mono_index2 (by omega) _)) (sq_le_mul_self j) (nonneg8 c h p.lie (sq_le_mul_self j))
    ((ack_iterate_mono_index2 (by omega) _).trans hBound)
  choose Γ l1 routing_lower_bound using fun j => hArg (E j) D' _ (totalVariationDistance π ι α z j D.y₀) M _ (hEBound j) (isBoundedDatum_mono3 s' (r.trans r1)) (c.s j) (level_bound_mono2 lv (r.trans r1))
    (rational_matrix_bound_mono (hZeroStep j) (ack_iterate_mono_index2 (by omega) _)) (fun i => add_mem6 b (mulVec_mem4 b hErr (rational_matrix_bound_mono sq r) (fun t => height_bound_sub2 b (weight_mono4 (hYZeroMem t) (ack_iterate_mono_index2 (by omega) _))
      (mulVec_mem4 b (e j).1.1 (e j).2.2 (hStepE j) t)) i.1) (weight_mono4 (az i) (r.trans (le_ack_iterate2 8 _)))) (intertwines_ad_comp_inclusion c p.lie j) (hCard7 c h j _) (hMeas4 c h base_point_mem_domain _ base_point_mem_domain)
  have n' := s'.2.1.1.trans (r.trans (r1.trans hBound))
  have hErrChain := hErr.trans (r1.trans hBound)
  have down2 := fun j => relIndex_projected_le (S := AuxiliaryBounds (π j)) (fun β i => c.down2 (fun j => factorial_mul_mem_int (rational_matrix_bound_mono (e j).2.1 (r1.trans hBound)))
    (fun j => factorial_mul_mem_int (rational_matrix_bound_mono (e j).2.2 (r1.trans hBound))) dvd_rfl i j) (l1 j).2.1.ne'
  have hExistsW : ∀ j, ∃ w r η, w ≤ F (F (F R)) ∧ scaleFactor5.ExpansionTermIndex (D := E j) 3 w (r := r) η := fun j =>
    let ⟨w, r, η, _, u, v, _⟩ := hs _ _ (hEBound j) _ le_rfl 3 1 ⟨three_pos, dvd_rfl, Setup6.constantLift b (by norm_num)⟩ one_pos (Setup6.constantLift b (by norm_num))
    ⟨w, r, η, (le_self_add.trans u).trans r2, v.1⟩
  have o : ∀ {x}, x ≤ A 5 (F (F (F R))) → x ≤ hxPolar F R := fun t => le_iter_ninety_nine_of_le_iter g t
  replace b : ScaleAtLeast65536 (F (F (F R))) := le_trans b (r1.trans hBound)
  generalize F (F (F R)) = Z at r2 exists_fourth_roots al n' hErrChain down2 hExistsW o b
  have f1 := Setup6.toPoint2 b (j := 0) (le_refl Z)
  have u : ∀ {x i j}, x ≤ A i Z → i ≤ j → x ≤ A j Z := fun t l => t.trans (ack_iterate_mono_index2 l Z)
  refine ⟨(⨅ j, projectedSubgroup (AuxiliaryBounds (π j)) (D.level2 (3 * (Z.factorial * Z.factorial))) (Γ j)) ⊓ D.level2 (3 * (Z.factorial * Z.factorial)),
    Z.factorial * Z.factorial * Z.factorial, Z.factorial * Z * Z.factorial * Z.factorial, subgroup_bound_mono (grading_rep_of_bounded_index (Y := Z ^ m) inf_le_right ?_
      (by positivity) (dvd_mul_right _ _)) (o (Setup6.segmentProfile b (u (Setup6.scale2 b (j := 0) (le_refl Z) (c.card_le_dim.trans hErrChain)) (by omega))
        (Setup6.scale2 b (Setup6.segmentProfile b (Setup6.constantLift b (by norm_num)) (Setup6.segmentProfile b f1 f1)) (u (Setup6.scale2 b (j := 0) hErrChain (Setup6.constantLift b (by norm_num))) (by omega))))),
    by positivity, o (Setup6.ad b (u (Setup6.segmentProfile b (Setup6.segmentProfile b f1 f1) (u f1 (by omega))) (by omega))
      (Setup6.segmentProfile b (Setup6.segmentProfile b (Setup6.segmentProfile b f1 (le_ack_iterate2 1 Z)) (u f1 (by omega))) (u f1 (by omega)))), fun Ξ t => exists_nonvanishing_pullback_multiplier c h p.lie cn tensor2 inner_frame_apply_eq_matrix_sum lv.2.1 sq_le_mul_self exists_fourth_roots n'
        (fun j => Nat.mul_le_mul_right _ (al j)) (fun β i => ?_) t fun j => ?_⟩
  · rw [Subgroup.inf_relIndex_right]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (down2 j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (down2 j).2.trans ((l1 j).2.2.trans r2)).trans_eq (by rw [Finset.card_fin]))⟩
  · refine ⟨la (Subgroup.mem_inf.1 i).2, fun j => ?_⟩
    obtain ⟨-, δ, d, k⟩ := mem_projectedSubgroup.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 i).1 j)
    exact ⟨δ, (l1 j).1 d, k, routing_lower_bound j δ d⟩
  · obtain ⟨w, r, η, v, k⟩ := hExistsW j
    obtain ⟨f, x, y⟩ := agreeOff k v (fun i : Ξ => realMatrix (π j) *ᵥ i.1) fun i => smooth_hypersurfaces_result (c.h j) (t i.2)
    exact ⟨f, x, fun i m => y ⟨i, m⟩⟩
end PureShimuraBounds2.ThetaCoordinateBounds.CurveValuation
