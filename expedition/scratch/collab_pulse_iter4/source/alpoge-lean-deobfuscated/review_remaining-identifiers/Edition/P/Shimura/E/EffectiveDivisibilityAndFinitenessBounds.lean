/- Reading edition
Obtains bounded divisibility multipliers from spanning and trace conditions, then combines
congruence and finiteness estimates to derive explicit bounds for the secondary branch.
-/

import P.SpecialSubvarieties.R.RowScheduleBoundStatements
import P.PureShimura.A.AdaptedPrimeSetsAndAssembly
import P.Shimura.C.CentralizerDivisibilityAndDoubleBrackets
import P.PureShimura.C.ConstantScheduleRows
import P.PureShimura.E.ExplicitLatticeConstants
import P.SpecialPoints.S.ScaleDataFromBoundedInputs
import P.AdditionalResults.E.ExplicitTracePairingExponentBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura3.EffectiveDivisibility
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimura2.FinitenessEstimates PureShimura2.FinitenessEstimates.Ab PureShimura2.LinearGroup.EffectiveHeightBounds4
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 coeff_degree_bound_mul isLinearApproach_sub entryBound_transpose exists_pow_bound_const_mul trace_mul_pos shiftedVertexProduct)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
variable {n : ℕ}
theorem bounded_multiplier_of_trivial_kernel {bound26 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bound26) (κ : Type) [Fintype κ] (q : Fintype.card κ ≤ bound26) : ∃ c ≤ PureShimuraBounds2.A 2 bound26, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  have hc := PureShimuraBounds2.H.doubleCoverPoly (K := (Fintype.card κ).factorial) le_rfl (Fintype.card κ)
  refine ⟨(Fintype.card κ).factorial + Fintype.card κ, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods,
    fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, hSpanEq⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, hPhiNe, hKerLe⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact hPhiNe (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (hKerLe (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert hSpanEq.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem bounded_multiplier_of_trace_pairing {bound26 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bound26) (W K : SquareMatrix n ℤ) (q : n ≤ bound26) (hC : ∀ p : Fin n × Fin n, max ‖W p.1 p.2‖ ‖K p.1 p.2‖ ≤ bound26) : ∃ c ≤ PureShimuraBounds2.A 9 bound26,
    ∀ (τ : Type) (x : τ → SquareMatrix n ℤ) (B : ℝ), 2 ≤ B → (∀ i, Control B (x i)) →
    (∀ u : SquareMatrix n ℚ, (∀ i, Commute (queryKey (x i)) u) → (∀ z, (∀ i, Commute (queryKey (x i)) z) → (u * (queryKey W * zᵀ * queryKey K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : SquareMatrix n ℤ), (∀ z, (∀ i, Commute (queryKey (x i)) (queryKey z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, placeDividesInt l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  have q0 : bound26 ≤ bound26 := le_rfl
  replace q := (Fintype.card_fin n).trans_le q
  obtain ⟨c, hCBound, hc⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 3) (bounded_multiplier_of_trivial_kernel (PureShimuraBounds2.Setup6.hundred_le_lam exists_model_with_given_periods (j := 1)) (Fin n × Fin n) (by
    rw [Fintype.card_prod]
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods))
  obtain ⟨c₁, hC1Bound, H⟩ := PureShimuraBounds2.H.ofE (ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds (Fin n) bound26 exists_model_with_given_periods q)
  obtain ⟨a, hALe, ha⟩ : ∃ a ≤ PureShimuraBounds2.A 2 bound26, ∀ B : ℝ, 2 ≤ B → 2 * Fintype.card (Fin n) * B ^ 1 ≤ B ^ a := ⟨2 * Fintype.card (Fin n) + 1, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods,
    PureShimuraBounds2.H.doubleCoverPoly (by push_cast; exact le_rfl) _⟩
  obtain ⟨k, hKLe, hk⟩ : ∃ k ≤ PureShimuraBounds2.A 5 bound26, ∀ B : ℝ, 2 ≤ B → Fintype.card (Fin n) * Fintype.card (Fin n) * bound26 * bound26 * B ^ ((a + 2) * c₁) ≤ B ^ k :=
    ⟨Fintype.card (Fin n) * Fintype.card (Fin n) * bound26 * bound26 + (a + 2) * c₁, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods,
    PureShimuraBounds2.H.doubleCoverPoly (by push_cast; exact le_rfl) _⟩
  refine ⟨(k + a + 1) * c, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods,
    fun τ x B hB hx nd => ?_⟩
  have b1 := one_le_two.trans hB
  let S : Set (SquareMatrix n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, Control (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : Control 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact bound_mono8 (isLinearApproach_sub (coeff_degree_bound_mul this (hx i)) (coeff_degree_bound_mul (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : SquareMatrix n ℚ, (∀ s ∈ S, (u * queryKey s).trace = 0) ↔ ∀ i, Commute (queryKey (x i)) u := fun u => by
    have e : ∀ i a b, (u * queryKey (single a b 1 * x i - x i * single a b 1)).trace = (queryKey (x i) * u - u * queryKey (x i)) b a := fun i a b => by
      rw [← trace_mul_single_commutator, queryKey, Matrix.map_sub _ Int.cast_sub, ← queryKey, ← queryKey, intMatrixToRat_mul, intMatrixToRat_mul, show queryKey (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have scaleChain := (H (Submodule.span ℚ (queryKey '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, rho_inv_mul_rho⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (queryKey (x i)) (queryKey z)) ∧ Control ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ b1 (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ b1 (by omega))
    · exact (coeff_degree_bound_mul (coeff_degree_bound_mul (fun i j => (le_max_left _ _).trans (hC (i, j))) (entryBound_transpose (bound_mono8 h (ThetaMatrixArithmetic.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ b1 (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * queryKey s).trace = 0 := fun s m => (trace_mul_eq_dotProduct _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : SquareMatrix n ℚ, (of (Function.curry u) * (queryKey W * zᵀ * queryKey K)).trace = ((queryKey K * of (Function.curry u) * queryKey W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (ThetaMatrixArithmetic.Z.trace_mul_eq_zero_of_mem_span ?_ (scaleChain fun y hy => ThetaMatrixArithmetic.Z.trace_mul_eq_zero_of_mem_span (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [intMatrixToRat_mul, intMatrixToRat_mul]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => rho_inv_mul_rho l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← trace_mul_eq_dotProduct]
  · exact trace_mul_single_commutator w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _
theorem exists_bounded_congruence_exponent (overflow_le_bucket_capacity : F.SpecialLieStructure) {D : Datum2} {R : ℕ} (z : PureShimuraBounds2.H.hzPrimeBound D R) : ∃ c ≤ PureShimuraBounds2.A 15 R, ShimuraComponentBounds.R.baseRowSchedule D c := by
  obtain ⟨c, q, hc⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 15) (bounded_multiplier_of_trace_pairing (PureShimuraBounds2.Setup6.hundred_le_lam z.hundred_le_lam (j := 6)) (killingMatrix2 D.L ℤ).adjugate (killingMatrix2 D.L ℤ) (PureShimuraBounds2.Setup6.standardProductBasis z.sz.1) fun p =>
    max_le (le_trans (show |(((killingMatrix2 D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| ≤ |(((killingMatrix2 D.L ℤ).det * (killingMatrix2 D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| by
      rw [Int.cast_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by
        exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem))))) ((PureShimuraBounds2.H.G.traceOrthogonalCenter z).w _ _))
      ((PureShimuraBounds2.H.G.traceOrthogonalCenter z).2.1 _ _))
  refine ⟨c, q, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := bicommutant_compatible_of_stab o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ project2 (A_comp_add x) ⊓ D.pp y ≤ project2 V ∧ ∀ U', D.Sub U' → project2 (A_comp_add x) ⊓ D.pp y ≤ project2 U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ project2 (A_comp_add x) ⊓ D.pp y ≤ project2 U'}, sInf_isSub fun _ => And.left, fun x a => mem_realSpan_sInf_iff.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.IsMinimalLie V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ project2 V, a ∈ adjointBicommutant x := fun a m => mem_real_span_iff_bicommutant.1 (realSpan_le_realSpan_iff.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨mem_real_span_iff_bicommutant.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (overflow_le_bucket_capacity D V y t.1).1
  obtain ⟨p, hp⟩ := exists_cell_projection d
  have δ0 : ((killingMatrix2 D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem)
  have hTraceEq : ∀ u z : SquareMatrix D.n ℝ, (u * (toReal2 (killingMatrix2 D.L ℤ).adjugate * zᵀ * toReal2 (killingMatrix2 D.L ℤ))).trace =
      (killingMatrix2 D.L ℤ).det * shiftedVertexProduct (killingMatrix2 D.L ℝ)⁻¹ (killingMatrix2 D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (toReal2 (killingMatrix2 D.L ℤ).adjugate) isUnit_killingMatrix_det, show toReal2 _ * killingMatrix2 D.L ℝ = _ from (castReal_mul _ (killingMatrix2 D.L ℤ)).symm,
      adjugate_mul, show toReal2 (_ • 1) = _ • toReal2 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, castReal_one, Siegel2.uniformHeightOrSubspace.G.traceForm_eq]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have hCastEq : realMatrix (weightedDoubleCommutator D (queryKey p * (killingMatrix2 D.L ℚ)⁻¹) (queryKey v)) = weightedDoubleCommutator D (toReal2 p * (killingMatrix2 D.L ℝ)⁻¹) (toReal2 v) := by
    rw [inv_eq_left_inv (show realMatrix (killingMatrix2 D.L ℚ)⁻¹ * killingMatrix2 D.L ℝ = 1 by
      rw [show killingMatrix2 D.L ℝ = realMatrix (killingMatrix2 D.L ℚ) from (real_cast_rat_cast_int_matrix (killingMatrix2 D.L ℤ)).symm, ← ratMatrixToReal_mul, killing_matrix_inv_mul, realMatrix_one]), ← real_cast_rat_cast_int_matrix, ← real_cast_rat_cast_int_matrix, ← ratMatrixToReal_mul]
    exact map_double_bracket (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, rho_inv_mul_rho⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := involution_mul_self (PrimeFiltrationFamily.mem_period_points_of_mem_domain o.1).1
    have f := trace_formula (δ := 1) ((nonsing_inv_mul _ isUnit_killingMatrix_det).trans (one_smul _ _).symm) o.1 (realMatrix u) (realMatrix u)
    have q := commute_conjugate_of_span_mem k (fun i => involution_conj_mem_realSpan o.1 st (intCast_mem_realSpan ⟨i, rfl⟩)) (commute_real_cast_of_commute_rat a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (trace_mul_pos (PrimeFiltrationFamily.twisted_killing_posDef o.1).inv (PrimeFiltrationFamily.twisted_killing_posDef o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((hTraceEq _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (commute_map_of_commute_real q ψ))))
    rw [← transpose_map, ← map_rat_mul_real, ← map_real_mul_rat, ← map_rat_mul_real, real_cast_rat_cast_int_matrix, real_cast_rat_cast_int_matrix]
    exact map_sum ψ _ _
  generalize hC : weightedDoubleCommutator D (queryKey p * (killingMatrix2 D.L ℚ)⁻¹) (queryKey v) = C at hCastEq
  obtain ⟨r, w, e⟩ := ResidueSubspaceFamily.exists_scalar_mul_integral_poly fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (scaled_adjoint_product_nonneg hp t.1 (hCastEq.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have hCurryEq : queryKey (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, hCurryEq.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((rho_inv_mul_rho l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => commutator_dvd_of_commute (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← int_to_real_trace, show Siegel2.intMatrixToReal2 _ = _ from castReal_mul _ _, castReal_mul, castReal_mul, show toReal2 zᵀ = (toReal2 z)ᵀ from rfl, hTraceEq, ← real_cast_rat_cast_int_matrix (of _), hCurryEq,
    show realMatrix (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • realMatrix C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, hCastEq,
    trace_zero_on_real_span hp fun a m => h5 a m _ (real_cast_rat_cast_int_matrix z ▸ commute_real_cast_of_commute_rat q), smul_zero, mul_zero, Int.cast_zero]
end MixedShimura3.EffectiveDivisibility
namespace PureShimura2.FinitenessEstimates.ExponentAssembly
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.H PureShimura2.FinitenessEstimates.Ab
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat lie_image_span_mono)
open PureShimura2.LinearGroup (commutatorPreimage)
open PureShimura2.LinearGroup.HeightBoundedSubspaces (mem_commutatorPreimage_iff ad_cast_int)
open Siegel2.uniformHeightOrSubspace (Control IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 isLinearApproach_one)
open MixedShimura3 (DoubleBracketRelation)
def reducedFinitenessBound (D : Datum2) := PureShimuraBounds2.Setup6.rowSchedule fun h : ConjugateCommutationDivisorBound => h D
def congruenceReductionBound (D : Datum2) := PureShimuraBounds2.Setup6.rowSchedule fun h : F.CanonicalHeights2 ∧ SpanCongruenceBound ∧ MixedShimura3.StabilizerSubspaceBound => exists_coordStep_or_divisor_bound h.1 h.2.1 h.2.2 D
def lieReductionBound (D : Datum2) := PureShimuraBounds2.Setup6.rowSchedule fun h : F.SubvarietyBasicProperties ∧ F.MinimalLieDomainProperties ∧ LatticeIndexBound => small_of_coordStep h.1 h.2.1 h.2.2 D
variable {D : Datum2} {c c₁ c₂ : ℕ}
theorem reduction_of_height_and_congruence (lv : F.CanonicalHeights2) (height_bound_of_growth_and_placement : PureShimuraBounds2.H.chartConst2 D c₁) (cg : ShimuraComponentBounds.R.baseRowSchedule D c₂) : congruenceReductionBound D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  refine fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh hMem64 hn hp st integerLift hAux ne => ?_
  obtain ⟨b, n, w, -, hw, -, sp⟩ := height_bound_of_growth_and_placement H σ σ' A y B hB hy sh hMem64
  obtain ⟨sub, e⟩ := right_independent_of_basis_change hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (scale_le_level_bound hB _)) (fun i => bound_mono8 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (realPeriodCoords lv F hs integerLift st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => exists_cm_field_of_imaginary_roots (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (intCast_mem_realSpan (sub ⟨i, rfl⟩))⟩)) hAux ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem finiteness_of_congruence_reduction (lv : F.CanonicalHeights2) (eq : heightComparison3) (un : PolyGrowthCongruentIsUnipotent) (rr : congruenceReductionBound D c) : reducedFinitenessBound D c := by
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh hNormHeight2 => ⟨fun hMem64 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := pairOrbit_isPairingInvolution (ρ := ρ) gen
    have hStabB : Stab (DomainSizeBound b b) (pairOrbit ρ A) := realSpan_map_mem_of_generators _ _ (pairOrbit_induction
      (by rw [castReal_one, pairAd_apply, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => pairing_mem_span_conj lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ := (rr G _ ρ 𝒯 F s hs _ _ (generatorPairs ρ A) 1 B U N v (s true - s false) hB (bound_mono8 isLinearApproach_one (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, hMem64 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => pairAd_sub _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (hStabB y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (intCast_mem_realSpan mem_twoSidedOrbit_self)
        rwa [castReal_one, pairAd_apply, mul_one, one_mul, ← ad_sub, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, ad_mulVec_self, sub_zero] at k)).symm).resolve_left hNormHeight2
    exact ⟨w, m, m0, m1, rho_inv_mul_rho, fun l q hl => base_ad_cube_mul_vec l q (pairOrbit_reduction_commute hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : IsInvariant3 (ρ false) (ρ false) (twoSidedOrbit (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => conj_mem_twoSidedOrbit (top γ)
    have hConjugateEq : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have hStabConjugates : Stab (DomainSizeBound (s false) (s false)) (twoSidedOrbit (ρ false) (ρ false) A (ρ false T).1.1) := realSpan_map_mem_of_generators _ _ fun z hz => by
      obtain ⟨Z, hSplitLeft, hSplitRight⟩ := F.split
      rw [← pairAd_sub _ _ Z Z]
      refine add_mem (hSplitRight _ st s hs _ (intCast_mem_realSpan hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := ad_action_eq_conj lv (ρ false (γ * T * γ⁻¹)) Z
      rw [hSplitLeft] at this
      simp only [hConjugateEq]
      rw [pairAd_apply, congrArg (· * toReal2 _) this, mul_assoc, endoRange, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - act2 (ρ false T).1 (s false)) hB hT sh sh hn hp hStabConjugates st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left hNormHeight2).imp fun w ⟨m, m0, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ =>
        ⟨m, m0, m1, rho_inv_mul_rho, fun l q hl => base_ad_cube_mul_vec l q ?_⟩
    · have m' : Commute (toReal2 (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ congruenceCentralizer z from h _ (intCast_mem_realSpan mem_twoSidedOrbit_self))
      have := (h _ (hStabConjugates _ (intCast_mem_realSpan mem_twoSidedOrbit_self))).mul_left m'
      rw [pairAd_apply, sub_mul, mul_assoc (ad D.L ℝ _), toReal2_mul_inv_eq_one, mul_one, ← ad_action_eq_conj lv, ← ad_sub] at this
      exact this
    · rw [mulVec_sub, ad_mulVec_self, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (PrimeFiltrationFamily.arithmetic_action_mem_domain (isAut_unipotent_real lv _) hn.1)).1 k
      have scale2 : ∀ k : ℕ, s false = act2 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (PrimeFiltrationFamily.arithmeticAction_one_apply _).symm
        | succ k ih => rw [pow_succ, PrimeFiltrationFamily.arithmeticAction_mul_apply, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (scale2 k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [hConjugateEq] using hl γ
theorem lie_reduction_of_generator_bound (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (defectIdeal : PureShimuraBounds2.H.G.latticeIndexConst D c) : lieReductionBound D (2 * c) := by
  refine fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, k2, ne, k1_2, hWeightedMul, hLeftCombined, z⟩ ha' hd hN hn => ?_
  have hDiagonalCondition : ∀ {U y}, D.TorsionMatrixCompatibility U y → D.IsAdmissibleExtension (commutatorPreimage D U U) y := fun o => ⟨o.1, commutatorPreimage_isSub, mem_commutatorPreimage_iff2.2 o.2.2⟩
  have pf := ((minLie D V _).2 k2).2.1
  have m1 : V ≤ D.partner (s false) := k2.2 _ (admissible_minimal_subspace hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    mem_commutatorPreimage_iff2.2 ((diffOp_self_eq_zero_iff p (compatible_of_admissible ha.1) _).1 (z a m))).trans (tripleUltrafilter ha.1 ha.2))
  have o' := compatible_of_admissible ha'.1
  have m0 := (((energyBounds D U' _ o').2.1 _ (compatible_of_admissible (hDiagonalCondition o')) fun _ m => ⟨m.1, lie_image_span_mono (fun a q => mem_commutatorPreimage_iff.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (tripleUltrafilter ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (hDiagonalCondition hn).2.2 (hDiagonalCondition o').2.2⟩
  have rho_inv_mul_rho : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have base_ad_cube_mul_vec : D.partner (τ false) ≤ commutatorPreimage D W W := sInf_le (hDiagonalCondition (hLeftCombined τ hτ)).2
  obtain ⟨M, n1, hNewLevelSpec⟩ := defectIdeal U' V _ N' hn k2.1 rho_inv_mul_rho (fun z q => ad_mem_of_mem_commutatorPreimage pf le_rfl fun a h => le_of_compatible k2 (hLeftCombined s hs) k1_2 hWeightedMul
    (ad_mem_of_mem_commutatorPreimage pf k1_2 (fun a h => base_ad_cube_mul_vec (ha'.2 z q a (rho_inv_mul_rho h))) a h)) pf hd
  refine ⟨V, M, ne, k2, m1, hNewLevelSpec, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end PureShimura2.FinitenessEstimates.ExponentAssembly
namespace PureShimura2.FinitenessEstimates.ExponentAssembly
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric PureShimura2.FinitenessEstimates.encodedChartWitness
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt combine_exceptional_moduli)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Siegel2.uniformHeightOrSubspace.G (has_small_quotient_mono two_le_exp_of_two_le)
open MixedShimura3 (DoubleBracketRelation)
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
def combinedFinitenessBound (D : Datum2) (c₀ : ℕ) := PureShimuraBounds2.Setup6.rowSchedule fun h : F.SubvarietyBasicProperties ∧ F.MinimalLieDomainProperties ∧ LatticeIndexBound ∧ heightComparison3 ∧ GradedFamilyAuxiliaryData ∧ QuadraticFieldExtensionBound ∧ SpanCongruenceBound ∧ ConjugateCommutationDivisorBound ∧ MainReduction3 =>
  one2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 D c₀
variable {D : Datum2} {c₀ c₁ c₂ c₃ c₄ stepCount c1 c2 : ℕ}
theorem combine_finiteness_exponents (weightedColumnBlocks : GradedFamilyAuxiliaryData) (gram_bound_holds : PureShimuraBounds2.H.killingPositivityConst D c₁) (main_assembly2 : reducedFinitenessBound D c₂) (fin : levelBoundRows D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : lieReductionBound D c₄) (hNormSmul : PureShimuraBounds2.H.scheduledBound D c₀ stepCount) : combinedFinitenessBound D c₀ (c₃ + (stepCount + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp scaleChain => ?_
  have G := P.hRelation3 weightedColumnBlocks
  have hY := P.two
  have ms := mem_weightPairs (R := R) P.cast_val_of_dvd.1 hs
  have hNormHeight2 : ¬ CoordStepRel (weightPairs R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := hNormSmul g R Γ _ A a Y G hb
    refine scaleChain (small_mono27 ?_ (en _ _ (hY.trans (scale_le_level_bound hY stepCount)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) stepCount.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := two_le_exp_of_two_le hY
  have l1 := scale_le_level_bound e0 c₁
  have routing_lower_bound := l1.trans (scale_le_level_bound (e0.trans l1) c₁)
  have exists_singleton_norm_lower_bound := routing_lower_bound.trans (scale_le_level_bound (e0.trans routing_lower_bound) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((gram_bound_holds y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have rowSchedule := fun j (γ : D.level2 3) q n => ((sz _ (m0 j) _ (arithmeticAction_mem_of_terms γ (m0 j)) q _ routing_lower_bound n).2 _ γ.2 rfl).imp (isLinearApproach_mono · (up routing_lower_bound))
    (isLinearApproach_mono · (up routing_lower_bound))
  have s0 : TaggedSlotIndex (taggedConsistencyRows R Γ false) A _ := fun γ m => rowSchedule false _ (P.eq γ m false) (hb.trans routing_lower_bound)
  obtain ⟨r1, r2⟩ := main_assembly2 Γ _ _ A _ G.weightedColumnBlocks G.gen (e0.trans exists_singleton_norm_lower_bound) _ ms U N v (L.compatible_of_admissible ha.1) hp s0 hNormHeight2
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (stepCount + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b hbSpec q ne => ?_, fun T q ne => ?_⟩
  · have s1 : TaggedSlotIndex (taggedConsistencyRows R Γ true) A _ := fun γ m => rowSchedule true _ (P.eq γ m true) ((sz _ (hbSpec.2 true) _ (m0 true) (eqv_symm2 (q true)) _ l1
      ((sz _ (m0 false) _ (hbSpec.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, hK6, k1_2, k2, hLower8⟩ := r1 s1 ⟨b, hbSpec⟩ ne
    refine isAdapted_mono2 w (fun l p k => forall_of_commuting_reductions_dvd (G := Γ) hK6 _ (hLower8 l p) fun u z v' => has_small_quotient_mono (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.weightedColumnBlocks.four true) (G.weightedColumnBlocks.four false) hY (e0.trans exists_singleton_norm_lower_bound) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans exists_singleton_norm_lower_bound)) s1 s0 k1_2 k2)
    obtain rfl : gatherAt l u = v' := by simpa using a 1
    exact a
  · have hFalse := (rowSchedule false _ q (hb.trans routing_lower_bound)).1
    obtain ⟨u, m, hK6, k1_2, k2, hLower8⟩ := r2 T hFalse ne
    exact isAdapted_mono2 w (fun l p k => forall_of_commuting_reductions_dvd (G := Γ) hK6 _ (hLower8 l p) fun u z => has_small_quotient_mono (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.weightedColumnBlocks.four false) (G.weightedColumnBlocks.four false) hY (e0.trans exists_singleton_norm_lower_bound) hFalse s0 s0 k1_2 k2)
theorem secondary_bound_of_combined_bounds (lv : F.CanonicalHeights2) (h1 : assemblyExponent D c₀ c1) (h2 : combinedFinitenessBound D c₀ c2) (d : Type) [Fintype d] : ShimuraComponentBounds.R.blockDecompositionConst D c₀ d ((c1 + 2) * c2 + 5) := by
  refine fun g R e _ X h S Γ hX a1 a2 a3 hA4 hA5 hAckLe a7 => ?_
  obtain ⟨r, y, n, β, hBetaSpec, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 hA4 hA5 hAckLe a7
  refine ⟨r, y, n, β, hBetaSpec, T, hP, fun s hs U N v K κ b1 hKappaF => or_iff_not_imp_left.2 fun hNotLeft => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hOneLeXK : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hOneLeXK (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hOneLeXK (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.modularAction fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (bracketClosed_action α b1)
    (Ab.cellProjection_conj (isAut_unipotent_real α) hKappaF) fun k => hNotLeft (small_mono27 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (arithmetic_action_inv_apply2 α.1 (R.pt false s.2.1) ▸ small_action α⁻¹ k))
  have hActionComp : ∀ i z, act2 (α * (κ i)⁻¹).1 (act2 (κ i).1 z) = act2 α.1 z := fun i z => (arithmeticAction_mul_apply _ _ _).trans (congrArg _ (arithmetic_action_inv_apply2 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, IsAdapted ((X ^ c1 + K) ^ c2) fun l => (∃ b, HasTaggedMatrixLimit D (fun u => R.pt false (β i u).1) b ∧
      HasTaggedMatrixLimit D (fun u => R.pt true (β i u).1) (act2 (κ i).1 b)) → R.pt true s.2.1 ≠ act2 (κ i).1 (R.pt false s.2.1) →
      EntrywiseLimit {w | DoubleBracketRelation D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', IsSpanQuotient K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (gatherAt l w) v' (κ i) (T i) γ true := fun i => by
    refine IsAdapted.imp_of_const p0 fun ⟨b, l1, routing_lower_bound⟩ => IsAdapted.imp_of_const p0 fun ne => IsAdapted.mono le_rfl (fun l => avoidsSubspace_of_conj α fun w k v' => ?_)
      ((H i).1 (act2 α.1 b) ?_ ?_ fun z => ne ?_)
    · refine has_small_quotient_mono (fun γ q => ?_) cc (k (gatherAt l (α * (κ i)⁻¹).1.1 * v' * gatherAt l (α * (κ i)⁻¹).1⁻¹.1))
      have := conj_commutation_transfer l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have hActionCont : ∀ γ : D.level2 3, Continuous (act2 γ.1) := fun γ => (L.hgZero2 ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => act2 (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.monoElt i).2 (t * I) (by simpa [upperHalf] using ht), rfl⟩), fun _ => arithmeticAction_mem_of_terms α l1.1⟩
      cases j
      · exact ((hActionCont α).tendsto _).comp l1.2
      · have := ((hActionCont (α * (κ i)⁻¹)).tendsto _).comp routing_lower_bound.2
        rw [hActionComp] at this
        exact this
    · rintro (_ | _)
      · exact eqv_arithmeticAction α ((hE i false).2 b l1)
      · have := eqv_arithmeticAction (α * (κ i)⁻¹) ((hE i true).2 _ routing_lower_bound)
        rw [hActionComp] at this
        exact this
    · exact (arithmetic_action_inv_apply2 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (hActionComp i _).symm)).trans (arithmetic_action_inv_apply2 _ _))
  have A2 : ∀ i, IsAdapted ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → EntrywiseLimit {w | DoubleBracketRelation D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', IsSpanQuotient K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (gatherAt l w) v' (κ i) (T i) γ false := fun i => by
    refine IsAdapted.imp_of_const p0 fun ne => IsAdapted.mono le_rfl (fun l => avoidsSubspace_of_conj α fun w k _ => has_small_quotient_mono (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (action_conj_comm α _ _)).mpr (eqv_arithmeticAction α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := conj_commutation_transfer l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← reduction_mul4 l α.1.1, ← reduction_mul4 l (α.1.1 * w)] at this
    exact this
  refine isAdapted_mono2 ?_ (fun l p k => ?_) (isAdapted_exclude_small_primes (n + n) (combine_exceptional_moduli _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ hOneLeXK three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have hMulLe := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) hOneLeXK))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := card_avoiding_permutations_bound (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => avoidsSubspace_imp fun a => avoidsSubspace_imp ((k.2 i).1 a), fun i => avoidsSubspace_imp (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩
theorem assemble_secondary_finiteness_bounds (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (hRecursiveBound : FunctionalTranscendence.recursive_bound_spec) (bp : Siegel2.uniformHeightOrSubspace.GoodSliceBasePointExists) (two : Siegel2.uniformHeightOrSubspace.DiagonalJoinBound) (ind : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists)
    (weightedColumnBlocks : GradedFamilyAuxiliaryData) (g1 : PureShimuraBounds2.H.hOneLe11) : ShimuraComponentBounds.R.EffectiveDomainAndChartBounds := fun D R c₀ d _ z hZProp => by
  have exists_model_with_given_periods := z.hundred_le_lam
  obtain ⟨⟨_, l1, eq⟩, ⟨_, routing_lower_bound, height_bound_of_growth_and_placement⟩, ⟨_, exists_singleton_norm_lower_bound, gp⟩, -, -, ⟨_, hChBound, ch⟩, _, hFinal, hNormSmul⟩ := g1 D R c₀ z hZProp
  obtain ⟨_, hCgBound, cg⟩ := MixedShimura3.EffectiveDivisibility.exists_bounded_congruence_exponent overflow_le_bucket_capacity z
  obtain ⟨_, hBpSpec, bp⟩ := PureShimuraBounds2.H.ofE (bp R exists_model_with_given_periods)
  obtain ⟨_, hTwoSpec, two⟩ := PureShimuraBounds2.H.ofE (two R exists_model_with_given_periods)
  obtain ⟨_, hUsBound, us⟩ := z.us
  have hSzBound := PureShimuraBounds2.Setup6.killing_det_le_ack exists_model_with_given_periods z.sz
  have hSzFst := z.sz.1
  refine ⟨_, ?_, secondary_bound_of_combined_bounds lv (bound_of_component_bounds hRecursiveBound ind bp (chartGenerationExponent_of_principal two) ch (fiberEquivalenceExponent_of_bound us) (transportExponent_six_mul us) (rowSchedule_trivial_bound _ _ _))
    (combine_finiteness_exponents weightedColumnBlocks eq (finiteness_of_congruence_reduction lv gram_bound_holds unique_up_to_congruence (reduction_of_height_and_congruence lv height_bound_of_growth_and_placement cg)) (combined_bound3 height_bound_of_growth_and_placement gp) (lie_reduction_of_generator_bound energyBounds minLie (GradingEigenBounds.det_based_constant_holds D)) hNormSmul) d⟩
  clear eq height_bound_of_growth_and_placement gp cg ch hNormSmul bp two us
  exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
end PureShimura2.FinitenessEstimates.ExponentAssembly
