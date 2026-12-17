/- Reading edition
Studies matrices that scale the Killing form on a subspace by a factor N. Proves trace
positivity facts for adjoint-compatible matrices and bounds eigenvalues of a derived
operator by |d|·N².
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.PureShimura.C.CellProjectionsAndSlTwoFrames
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections
import P.PureShimura.I.IntegralAdjointCastsAndCommutation
import P.Siegel.E.EigenvalueBoundsForIntegerMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.GradingEigenBounds
open Matrix PureShimura2.L PureShimura2.LinearGroup.IntegralAdjointCasts
variable {D : Datum2} {W : Submodule ℝ (Vec2 D.n ℝ)} {N : ℝ} {e : SquareMatrix D.n ℝ} {w t y : Vec2 D.n ℝ}

structure HasIntegralGrading (D : Datum2) (W : Submodule ℝ (Vec2 D.n ℝ)) (N : ℝ) (e : SquareMatrix D.n ℝ) : Prop where
  mem : ∀ w, e *ᵥ w ∈ W
  kernel_iff_of_simple_factors : ∀ w, ∀ z ∈ W, (e *ᵥ w) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z = N * (w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z)
  nd : ∀ w ∈ W, (∀ z ∈ W, w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z = 0) → w = 0
theorem HasIntegralGrading.perm_apply_eq_of_fixes_torsion (h : HasIntegralGrading D W N e) (m : w ∈ W) : e *ᵥ w = N • w := sub_eq_zero.1 (h.nd _ (sub_mem (h.mem w) (W.smul_mem _ m))
  fun _ k => by rw [sub_dotProduct, h.kernel_iff_of_simple_factors w _ k, smul_dotProduct, smul_eq_mul, sub_self])
theorem HasIntegralGrading.genericFiberMap (h : HasIntegralGrading D W N e) (k : ∀ z ∈ W, ad D.L ℝ t *ᵥ z ∈ W) : Commute e (ad D.L ℝ t) := ext_iff_mulVec.2 fun z => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_eq_zero.1 (h.nd _ (sub_mem (h.mem _) (k _ (h.mem z))) fun u m => by
    rw [sub_dotProduct, h.kernel_iff_of_simple_factors _ u m, killing_ad_mulVec_left, killing_ad_mulVec_left, h.kernel_iff_of_simple_factors _ _ (k u m), mul_neg, sub_self])
theorem HasIntegralGrading.exceptionRateNNReal (h : HasIntegralGrading D W N e) (k : ∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) : Commute e (twistMatrix D.L y) :=
  (Commute.one_right e).add_right (((h.genericFiberMap k).pow_right 2).smul_right _)
theorem trace_mul_nonneg_of_posDef_adjoint {n : ℕ} {Q M M' : SquareMatrix n ℝ} (h : Q.PosDef) (s : Mᵀ * Q = Q * M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', -, e1, e2, -⟩ := exists_simultaneous_diagonalization4 (T := 1) h (by rw [transpose_one, one_mul, mul_one])
  have e3 := mul_eq_one_comm.1 e1
  have hTransposeInv : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, e3, transpose_one]
  rw [show (M' * M).trace = ((P' * M * P)ᴴ * (P' * M * P)).trace by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      show Pᵀ * (Mᵀ * P'ᵀ) * (P' * M * P) = P' * (M' * M) * P by
        linear_combination (norm := noncomm_ring) Pᵀ * s * M * P - Pᵀ * Mᵀ * e2 * M * P + Pᵀ * e2 * M' * M * P +
          hTransposeInv * P' * M' * M * P, trace_mul_cycle, e1, one_mul]]
  exact ⟨(posSemidef_conjTranspose_mul_self _).trace_nonneg, fun z => by
    linear_combination (norm := noncomm_ring) P * trace_conjTranspose_mul_self_eq_zero_iff.1 z * P' - e1 * M * P * P' -
      M * e1⟩
theorem trace_ad_mul_proj_nonpos (h : y ∈ periodPoints2 D.L) {r : SquareMatrix D.n ℝ} (s : rᵀ * extendModuli D.L y = extendModuli D.L y * r) (i : r * r = r) (x : Vec2 D.n ℝ) :
    (ad D.L ℝ (twistMatrix D.L y *ᵥ x) * ad D.L ℝ x * r).trace ≤ 0 ∧
      ((ad D.L ℝ (twistMatrix D.L y *ᵥ x) * ad D.L ℝ x * r).trace = 0 → ad D.L ℝ x * r = 0) := by
  have a := isAut_involution h.1 (twistMatrix D.L y *ᵥ x)
  rw [encoding_of_combined_input h] at a
  have k := trace_mul_nonneg_of_posDef_adjoint (M := ad D.L ℝ x * r) (M' := -(r * ad D.L ℝ (twistMatrix D.L y *ᵥ x))) (hodgeMetric_posDef2 h) (by
    rw [transpose_mul]
    simp only [extendModuli] at s ⊢
    linear_combination (norm := noncomm_ring) -(rᵀ * ad_transpose_killing (L := D.L) x * twistMatrix D.L y) - rᵀ * killingMatrix2 D.L ℝ * a -
      s * ad D.L ℝ (twistMatrix D.L y *ᵥ x))
  rwa [neg_mul, trace_neg, neg_nonneg, neg_eq_zero, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, i, ← mul_assoc] at k

theorem proj_mul_and_eigenvalue_bound_of_integral_grading {U V : RationalSubspace D.n} (hCompatU : D.TorsionMatrixCompatibility U y) (hCompatV : D.TorsionMatrixCompatibility V y) (le : V ≤ U)
    (id : ∀ x ∈ project2 U, ∀ z ∈ project2 V, ad D.L ℝ x *ᵥ z ∈ project2 V) (pf : D.shiftDerivation V = V) {p T : SquareMatrix D.n ℝ} {d : ℝ} (hPos13 : N ≠ 0)
    (d0 : d ≠ 0) (E : HasIntegralGrading D (project2 U) N e) (P : HasIntegralGrading D (project2 V) 1 p) (hT : ∀ a b, a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ T *ᵥ b =
      d * (ad D.L ℝ (e *ᵥ a) * ad D.L ℝ (e *ᵥ b) * p).trace) : p * T = T ∧ (∀ c, T *ᵥ c = 0 → p *ᵥ c = 0) ∧
    Tᵀ * extendModuli D.L y = extendModuli D.L y * T ∧ ∀ μ x, x ≠ 0 → T *ᵥ x = μ • x → |μ| ≤ |d| * N ^ 2 := by
  have h : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hCompatU.1
  have u := (isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℝ) h).isUnit
  have l := realSpan_le_realSpan_iff.2 le
  have c1 := fun a => P.genericFiberMap (id _ (E.mem a))
  have c2 := P.exceptionRateNNReal (ad_mulVec_mem_of_generators hCompatV.2.2)
  have hEProp := E.exceptionRateNNReal (ad_mulVec_mem_of_generators hCompatU.2.2)
  have hKillingSymm : ∀ a b, a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ p *ᵥ b = (p *ᵥ a) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ b := fun a b => by
    rw [killing_symm _ b, ← one_mul (b ⬝ᵥ _), ← P.kernel_iff_of_simple_factors b _ (P.mem a), killing_symm (p *ᵥ b), P.kernel_iff_of_simple_factors a _ (P.mem b), one_mul]
  have ii : p * p = p := ext_iff_mulVec.2 fun a => by rw [← mulVec_mulVec, P.perm_apply_eq_of_fixes_torsion (P.mem a), one_smul]
  have hAdP : ∀ a, ad D.L ℝ (e *ᵥ p *ᵥ a) * p = ad D.L ℝ (e *ᵥ a) * p := fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec b, ← mulVec_mulVec b]
    refine sub_eq_zero.1 (P.nd _ (sub_mem (id _ (E.mem _) _ (P.mem b)) (id _ (E.mem _) _ (P.mem b))) fun z m => ?_)
    have k := id _ (l (P.mem b)) z m
    rw [sub_dotProduct, ad_mul_vec_antisymm, ad_mul_vec_antisymm (e *ᵥ a), neg_dotProduct, neg_dotProduct, killing_ad_mulVec_left, killing_ad_mulVec_left, E.kernel_iff_of_simple_factors _ _ (l k),
      E.kernel_iff_of_simple_factors _ _ (l k), P.kernel_iff_of_simple_factors _ _ k, one_mul, sub_self]
  have t1 : p * T = T := u.mul_left_cancel (matrix_ext_of_dot_mul_vec fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hKillingSymm, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _),
      ← (c1 b).eq, ← mul_assoc (ad D.L ℝ _), ← mul_assoc (ad D.L ℝ _), hAdP])
  have t2 : T * p = T := u.mul_left_cancel (matrix_ext_of_dot_mul_vec fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _), hAdP])
  have hAdSkew : ∀ a b, a ⬝ᵥ extendModuli D.L y *ᵥ b = -((twistMatrix D.L y *ᵥ a) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ b) := fun a b => by
    rw [extendModuli, ← involution_transpose_killing h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s : pᵀ * extendModuli D.L y = extendModuli D.L y * p := matrix_ext_of_dot_mul_vec fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, hAdSkew, hAdSkew, hKillingSymm, mulVec_mulVec a p, c2.eq,
      mulVec_mulVec a]
  have g : ∀ x ∈ project2 V, x ⬝ᵥ extendModuli D.L y *ᵥ T *ᵥ x =
      d * N ^ 2 * -(ad D.L ℝ (twistMatrix D.L y *ᵥ x) * ad D.L ℝ x * p).trace := fun x m => by
    rw [hAdSkew, hT, mulVec_mulVec, hEProp.eq, ← mulVec_mulVec, E.perm_apply_eq_of_fixes_torsion (l m), mulVec_smul, ad_smul, ad_smul, smul_mul_smul_comm,
      smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  refine ⟨t1, fun c z => P.nd _ (P.mem c) fun x m => ?_, matrix_ext_of_dot_mul_vec fun a b => ?_, fun μ x x0 k => ?_⟩
  · have k := g _ (P.mem c)
    rw [mulVec_mulVec c T, t2, z, mulVec_zero, dotProduct_zero] at k
    replace k := (trace_ad_mul_proj_nonpos h s ii _).2 (neg_eq_zero.1 ((mul_eq_zero.1 k.symm).resolve_left (mul_ne_zero d0 (pow_ne_zero 2 hPos13))))
    refine (toBilin'_apply' _ _ _).symm.trans ((realSpan_le_iff (W := LinearMap.ker (toBilin' (killingMatrix2 D.L ℝ) (p *ᵥ c)))).2
      (fun v a => ?_) m)
    rw [← pf] at a
    induction a using Submodule.span_induction with
    | mem v a =>
      obtain ⟨a, a1, b, -, rfl⟩ := a
      refine (toBilin'_apply' _ _ _).trans (neg_eq_zero.1 ?_)
      rw [← ad_cast_mulVec_cast, ← killing_ad_mulVec_left, ad_mul_vec_antisymm, ← one_smul ℝ (countable_algebraicClosure_rat a), ← P.perm_apply_eq_of_fixes_torsion (cast_mem_realSpan a1), mulVec_mulVec, k, zero_mulVec, neg_zero,
        zero_dotProduct]
    | zero => exact (show countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero).symm ▸ zero_mem _
    | add v w _ _ a b => exact (ratCast_add v w).symm ▸ add_mem a b
    | smul r w _ a => exact (show countable_algebraicClosure_rat (r • w) = (r : ℝ) • countable_algebraicClosure_rat w from funext fun i => Rat.cast_mul _ _).symm ▸
        Submodule.smul_mem _ _ a
  · have k : ∀ a, ad D.L ℝ (e *ᵥ twistMatrix D.L y *ᵥ a) = twistMatrix D.L y * ad D.L ℝ (e *ᵥ a) * twistMatrix D.L y := fun a => by
      rw [mulVec_mulVec, hEProp.eq, ← mulVec_mulVec, (isAut_involution h.1).ad_mulVec_eq_conj (involution_mul_self h.1)]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, hAdSkew a, extendModuli, neg_mulVec, dotProduct_neg,
      ← mulVec_mulVec, killing_symm, hT, hT, k, k, mul_assoc (_ * ad D.L ℝ (e *ᵥ a)), mul_assoc (_ * ad D.L ℝ (e *ᵥ a)),
      trace_mul_comm (_ * ad D.L ℝ (e *ᵥ a)) (_ * _ * _), mul_assoc _ p, (c2.mul_right (c1 a)).eq]
    simp only [mul_assoc]
  obtain rfl | hMuNe7 := eq_or_ne μ 0
  · rw [abs_zero]; positivity
  have a := g x (((project2 V).smul_mem_iff hMuNe7).1 (by rw [← k, ← t1, ← mulVec_mulVec]; exact P.mem _))
  have b := (trace_ad_mul_proj_nonpos h s ii x).1
  have c := (trace_ad_mul_proj_nonpos h (r := 1 - p) (by rw [transpose_sub, transpose_one, sub_mul, mul_sub, s, one_mul, mul_one])
    (by rw [sub_mul, mul_sub p, ii, one_mul, mul_one, sub_self, sub_zero]) x).1
  have o := (hodgeMetric_posDef2 h).dotProduct_mulVec_pos x0
  rw [mul_sub, mul_one, trace_sub, ← killing_eq_trace_ad_mul, ← neg_eq_iff_eq_neg.2 (hAdSkew x x)] at c
  rw [star_trivial] at o
  rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at a
  refine le_of_mul_le_mul_right ?_ o
  rw [← abs_of_pos o, ← abs_mul, a, abs_of_pos o, abs_mul, abs_mul, abs_pow, sq_abs, abs_of_nonneg (neg_nonneg.2 b)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem defectIdeal : LatticeIndexBound := by
  intro D
  refine ⟨((killingMatrix2 D.L ℤ).det.natAbs + 3) * D.n, fun U V y N hCompatU hCompatV le id pf hLast => ?_⟩
  obtain ⟨v, hVectorSpec⟩ := LinearGroup.exists_cell_projection hLast
  obtain ⟨M, w, hMatrixRepresentation⟩ := exists_cell_projection2 hCompatV
  have M0 : (M : ℝ) ≠ 0 := (LinearGroup.EffectiveHeightBounds4.projection_zero_of_neg_eigenvector hMatrixRepresentation).ne'
  have E : HasIntegralGrading D (project2 U) N (frameZeroSet v) := ⟨LinearGroup.EffectiveHeightBounds4.weight_polynomial_matrix_bound hVectorSpec, fun a _ m => LinearGroup.EffectiveHeightBounds4.two_pow_mono hVectorSpec a m, killing_nondegenerate_on_real_span hCompatU⟩
  have P0 : HasIntegralGrading D (project2 V) M (frameZeroSet w) := ⟨LinearGroup.EffectiveHeightBounds4.weight_polynomial_matrix_bound hMatrixRepresentation, fun a _ m => LinearGroup.EffectiveHeightBounds4.two_pow_mono hMatrixRepresentation a m, killing_nondegenerate_on_real_span hCompatV⟩
  have P : HasIntegralGrading D (project2 V) 1 ((M : ℝ)⁻¹ • frameZeroSet w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.kernel_iff_of_simple_factors a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have hTraceCastEq : ∀ S : SquareMatrix D.n ℤ, (frameZeroSet S * ((M : ℝ)⁻¹ • frameZeroSet w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (LinearGroup.EffectiveHeightBounds4.int_to_real_trace _)
  generalize (M : ℝ)⁻¹ • frameZeroSet w = p at P hTraceCastEq
  replace id : ∀ x ∈ project2 U, ∀ z ∈ project2 V, ad D.L ℝ x *ᵥ z ∈ project2 V := bracket_mem_of_generators fun x a z b => cast_mem_realSpan (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : SquareMatrix D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (frameZeroSet v *ᵥ a) * ad D.L ℝ (frameZeroSet v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (adLinear D.L ℝ ∘ₗ (frameZeroSet v).mulVecLin) (adLinear D.L ℝ ∘ₗ (frameZeroSet v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (frameZeroSet v *ᵥ Pi.single i 1) = frameZeroSet (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [cast_ad_int]
      exact congrArg _ (funext fun j => by simp [countable_algebraicClosure_rat, matrixCentralizer])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (frameZeroSet v *ᵥ Pi.single i 1) * ad D.L ℝ (frameZeroSet v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.perm_apply_eq_of_fixes_torsion, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (Siegel2.LatticeIndexProof.trace_isInteger_of_idempotent _ p _ c (hTraceCastEq _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have hKillingCast : frameZeroSet (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℝ := rfl
  obtain ⟨t1, t2, hTraceRelation, hTraceBound⟩ := proj_mul_and_eigenvalue_bound_of_integral_grading hCompatU hCompatV le id pf (T := frameZeroSet ((killingMatrix2 D.L ℤ).adjugate * of g)) (d := (killingMatrix2 D.L ℤ).det)
    (LinearGroup.EffectiveHeightBounds4.projection_zero_of_neg_eigenvector hVectorSpec).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (killing_det_ne_zero D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← hKillingCast, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show frameZeroSet (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (killingMatrix2 D.L ℤ).adjugate * of g = T, (killingMatrix2 D.L ℤ).det = d at t1 t2 hTraceRelation hTraceBound ⊢
  have hTwoLeNAddTwo : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, hSSpec⟩ := Siegel2.LatticeIndexProof.exists_quasi_inverse_of_bounded_eigenvalues T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans hTwoLeNAddTwo))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (Siegel2.LatticeIndexProof.norm_charpoly_root_le _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := exists_simultaneous_diagonalization4 (hodgeMetric_posDef2 (connectedComponentIn_subset _ _ hCompatU.1)) hTraceRelation
      have e3 := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have hTransposeInv := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (frameZeroSet T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at hTransposeInv
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, e3, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at hTransposeInv
      rw [← mul_right_cancel₀ hi hTransposeInv, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (hTraceBound _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, e3, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, e3, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have hPowKernelLe : ∀ k c, frameZeroSet T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (frameZeroSet T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, cast_mem_realSpan_iff.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [intMatrixToRat_mul, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.kernel_iff_of_simple_factors (countable_algebraicClosure_rat (matrixCentralizer (((N' : ℤ) • (1 : SquareMatrix D.n ℤ) - T * S) *ᵥ a))) _ (cast_mem_realSpan m)
    rw [hPowKernelLe k _ (by rw [intMatrixToRat_mul, mulVec_mulVec, ← map_pow, ← map_mul, hSSpec, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      PrimeFiltrationFamily.killing_pairing_rat_cast_real, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [matrixCentralizer])).trans (Rat.cast_eq_zero.1 e.symm)

end PureShimura2.H.GradingEigenBounds
