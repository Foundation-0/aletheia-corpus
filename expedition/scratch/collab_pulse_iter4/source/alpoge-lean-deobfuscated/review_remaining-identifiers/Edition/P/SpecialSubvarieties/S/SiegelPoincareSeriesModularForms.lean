/- Reading edition
Defines the Siegel action, determinant kernel, and Poincaré series on Siegel space,
proving holomorphy, bounds, and modularity for large weights, and constructs forms
separating a point from finitely many inequivalent points.
-/

import P.SpecialSubvarieties.P.PoincareKernelSeriesLimits
import P.SpecialSubvarieties.M.MeanDeterminantOfPositiveForms
import P.SpecialSubvarieties.R.RestrictedArithmeticActionAndForms
import P.Siegel.C.ComplexStructureOfSiegelPoints
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel4.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel4.commonModelFieldGenerator Filter Topology Metric
variable {g : ℕ}

instance siegelMulAction (g : ℕ) : MulAction (SubFamily g) (siegelProof g) where
  smul γ τ := ⟨act2 γ.1 τ.1, arithmeticAction_mem_of_terms γ τ.2⟩
  one_smul _ := Subtype.ext arithmeticAction_one_apply
  mul_smul a b τ := Subtype.ext (arithmeticAction_mul_apply a b τ.2)
def kernelDet (τ σ : CoordinateFamily g) : ℂ := (-I • (τ - conjugateTauMatrix σ)).det
def siegelNormalizer (τ : CoordinateFamily g) : ℝ := √(2 ^ g * (τ.map im).det)
def survives (τ : CoordinateFamily g) : MatrixFamily g ℂ := fromCols (periodGraphInclusion τ) (periodGraphInclusion (conjugateTauMatrix τ))
theorem normalizer_pos {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : 0 < siegelNormalizer τ ∧ siegelNormalizer τ * siegelNormalizer τ = 2 ^ g * (τ.map im).det :=
  have p : 0 < 2 ^ g * (τ.map im).det := mul_pos (by positivity) h.2.det_pos
  ⟨Real.sqrt_pos.2 p, Real.mul_self_sqrt p.le⟩
theorem kernelDet_self {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : kernelDet τ τ = (siegelNormalizer τ * siegelNormalizer τ : ℝ) := by
  have e : -I • (τ - conjugateTauMatrix τ) = ofRealHom.mapMatrix ((2 : ℝ) • τ.map im) := by
    ext i j
    apply Complex.ext <;> simp [conjugateTauMatrix, two_mul]
  rw [kernelDet, e, ← RingHom.map_det, det_smul, Fintype.card_fin, (normalizer_pos h).2]
  rfl
theorem pair2 {a b : CoordinateFamily g} {s t : ℂ} {A B : MatrixFamily g ℂ} (ha : A * periodGraphInclusion a = s • periodGraphInclusion a) (hb : B * periodGraphInclusion b = t • periodGraphInclusion b)
    (hA : (J (Fin g) ℂ * A)ᵀ = J (Fin g) ℂ * A) (h : aᵀ = a) :
    (periodGraphInclusion a)ᵀ * ((2 : ℂ)⁻¹ • (-(J (Fin g) ℂ * B) + -(J (Fin g) ℂ * A))) * periodGraphInclusion b = (2⁻¹ * (s - t)) • (b - a) := by
  have e : (periodGraphInclusion a)ᵀ * (J (Fin g) ℂ * periodGraphInclusion b) = b - a := by
    simp [periodGraphInclusion, J, transpose_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows, h, sub_eq_neg_add]
  have e1 : (periodGraphInclusion a)ᵀ * (J (Fin g) ℂ * A) = -(s • ((periodGraphInclusion a)ᵀ * J (Fin g) ℂ)) := by
    rw [← hA, ← transpose_mul, Matrix.mul_assoc, ha, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
      Matrix.mul_neg, smul_neg]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, e1]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hb, Matrix.mul_smul, e]
  module
theorem conj_periodGraph (τ : CoordinateFamily g) : (periodGraphInclusion τ).map (starRingEnd ℂ) = periodGraphInclusion (conjugateTauMatrix τ) := by
  ext (i | i) j <;> simp [periodGraphInclusion, conjugateTauMatrix, one_apply, apply_ite (starRingEnd ℂ)]
theorem frobeniusLift_involutive (τ : CoordinateFamily g) : conjugateTauMatrix (conjugateTauMatrix τ) = τ := Matrix.ext fun _ _ => Complex.conj_conj _
theorem hodge_eigen_relations {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : toC (hcLe2 τ) * periodGraphInclusion τ = I • periodGraphInclusion τ ∧
    toC (hcLe2 τ) * periodGraphInclusion (conjugateTauMatrix τ) = -I • periodGraphInclusion (conjugateTauMatrix τ) ∧ toC (extendModuli τ) = -(J (Fin g) ℂ * toC (hcLe2 τ)) ∧
    (J (Fin g) ℂ * toC (hcLe2 τ))ᵀ = J (Fin g) ℂ * toC (hcLe2 τ) := by
  obtain ⟨-, -, h1, -, h2⟩ := (complex_structure_properties g).1 τ h
  have e : toC (hcLe2 τ) * periodGraphInclusion τ = I • periodGraphInclusion τ := (h2 _).2 rfl
  have hIndexJ : (J (Fin g) ℝ).map ofRealHom = J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  have e3 : toC (extendModuli τ) = -(J (Fin g) ℂ * toC (hcLe2 τ)) := by
    rw [← hIndexJ]
    exact (Matrix.map_neg _ (map_neg ofRealHom) _).trans (congrArg Neg.neg (Matrix.map_mul (f := ofRealHom)))
  refine ⟨e, ?_, e3, neg_injective ?_⟩
  · have := congrArg (·.map (starRingEnd ℂ)) e
    simp only [Matrix.map_mul] at this
    rw [show (toC (hcLe2 τ)).map (starRingEnd ℂ) = toC (hcLe2 τ) from Matrix.ext fun _ _ => conj_ofReal _, conj_periodGraph] at this
    rw [this, ← conj_periodGraph]
    ext i j
    simp
  · rw [← transpose_neg, ← e3]
    exact congrArg toC (show (extendModuli τ)ᵀ = extendModuli τ from h1.1.eq)
theorem kernel_det_norm_identity {τ σ : CoordinateFamily g} (h : τ ∈ siegelProof g) (h' : σ ∈ siegelProof g) :
    ‖(survives σ).det‖ * |meanDet (extendModuli τ) (extendModuli σ)| * ‖(survives τ).det‖ = ‖kernelDet τ σ‖ * ‖kernelDet τ σ‖ := by
  obtain ⟨a1, a2, a3, -⟩ := hodge_eigen_relations h
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, hNormPowBound2⟩ := hodge_eigen_relations h'
  have s1 : σᵀ = σ := h'.1
  have s2 : (conjugateTauMatrix σ)ᵀ = conjugateTauMatrix σ := h'.1.map _
  have e0 : ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (extendModuli τ + extendModuli σ)) = (2 : ℂ)⁻¹ • (toC (extendModuli τ) + toC (extendModuli σ)) := by
    ext i j
    simp [toC, mul_add]
  have e1 : (starRingEnd ℂ).mapMatrix (survives σ) = fromCols (periodGraphInclusion (conjugateTauMatrix σ)) (periodGraphInclusion σ) := by
    rw [RingHom.mapMatrix_apply, survives, fromCols_map, conj_periodGraph, conj_periodGraph, frobeniusLift_involutive]
  have e2 : ((starRingEnd ℂ).mapMatrix (survives σ))ᵀ * ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (extendModuli τ + extendModuli σ)) * survives τ =
      fromBlocks (-I • (τ - conjugateTauMatrix σ)) 0 0 ((starRingEnd ℂ).mapMatrix (-I • (τ - conjugateTauMatrix σ))) := by
    rw [e0, e1, a3, first_index_card_le_two_pow_T, survives, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, pair2 b2 a1 hNormPowBound2 s2, pair2 b2 a2 hNormPowBound2 s2,
      pair2 b1 a1 hNormPowBound2 s1, pair2 b1 a2 hNormPowBound2 s1, sub_self, sub_self, mul_zero, zero_smul, zero_smul,
      show 2⁻¹ * (-I - I) = -I by ring, show 2⁻¹ * (I - -I) = I by ring]
    congr 1
    ext i j
    simp [conjugateTauMatrix]
  have e3 := congrArg (fun A => ‖A.det‖) e2
  simp only [det_mul, det_transpose, ← RingHom.map_det, det_fromBlocks_zero₂₁, norm_mul, Complex.norm_conj] at e3
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact e3
theorem kernel_meanDet_bounds {τ σ : CoordinateFamily g} (h : τ ∈ siegelProof g) (h' : σ ∈ siegelProof g) : 1 ≤ meanDet (extendModuli τ) (extendModuli σ) ∧
    (meanDet (extendModuli τ) (extendModuli σ) ≤ 1 → extendModuli τ = extendModuli σ) ∧ (∀ v, v ⬝ᵥ extendModuli σ *ᵥ v ≤ 4 * meanDet (extendModuli τ) (extendModuli σ) ^ 2 * (v ⬝ᵥ extendModuli τ *ᵥ v)) ∧
    ∀ κ, 1 ≤ κ → (∀ v, v ⬝ᵥ extendModuli σ *ᵥ v ≤ κ * (v ⬝ᵥ extendModuli τ *ᵥ v)) → meanDet (extendModuli τ) (extendModuli σ) ≤ κ ^ Fintype.card (SymplecticIndex g) :=
  hInvol ((complex_structure_properties g).1 τ h).2.2.1 ((complex_structure_properties g).1 σ h').2.2.1 ((complex_structure_properties g).1 τ h).2.2.2.1 ((complex_structure_properties g).1 σ h').2.2.2.1
abbrev siegelDistance (x y : siegelProof g) : ℝ := rho2 (fun x y : siegelProof g => kernelDet x.1 y.1) (fun x => siegelNormalizer x.1) x y
theorem limitForm_sq_eq (x y : siegelProof g) : siegelDistance x y ^ 2 = meanDet (extendModuli x.1) (extendModuli y.1) ∧ 1 ≤ siegelDistance x y := by
  have f : ∀ τ ∈ siegelProof g, ‖(survives τ).det‖ = siegelNormalizer τ * siegelNormalizer τ := fun τ h => by
    have e := kernel_det_norm_identity h h
    rw [meanDet, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, ((complex_structure_properties g).1 τ h).2.2.2.1, abs_one, mul_one, kernelDet_self h,
      Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _)] at e
    exact (mul_self_inj (norm_nonneg _) (mul_self_nonneg _)).1 e
  have e := kernel_det_norm_identity x.2 y.2
  have p := (normalizer_pos x.2).1
  have q := (normalizer_pos y.2).1
  have d := (kernel_meanDet_bounds x.2 y.2).1
  rw [f _ x.2, f _ y.2, abs_of_nonneg (zero_le_one.trans d)] at e
  have e2 : siegelDistance x y ^ 2 = meanDet (extendModuli x.1) (extendModuli y.1) := by
    rw [siegelDistance, rho2, div_pow, div_eq_iff (by positivity), sq, ← e]
    ring
  exact ⟨e2, (one_le_sq_iff₀ (div_nonneg (norm_nonneg _) (mul_pos p q).le)).1 (d.trans_eq e2.symm)⟩
theorem surjective_and_quadratic_invariant (γ : SubFamily g) : Function.Surjective (toR (intToRat γ.1)).mulVec ∧ ∀ τ ∈ siegelProof g, ∀ v,
    (toR (intToRat γ.1) *ᵥ v) ⬝ᵥ extendModuli (act2 γ.1 τ) *ᵥ (toR (intToRat γ.1) *ᵥ v) = v ⬝ᵥ extendModuli τ *ᵥ v := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  have hIndexJ : (J (Fin g) ℚ).map (Rat.castHom ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have e := congrArg (·.map (Rat.castHom ℝ)) (SymplecticGroup.mem_iff'.1 (h2 γ).1)
  simp only [Matrix.map_mul, hIndexJ] at e
  replace e : (toR (intToRat γ.1))ᵀ * J (Fin g) ℝ * toR (intToRat γ.1) = J (Fin g) ℝ := e
  have u := SymplecticGroup.symplectic_det (SymplecticGroup.mem_iff'.2 e)
  refine ⟨fun v => ⟨(toR (intToRat γ.1))⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩, fun τ h v => ?_⟩
  rw [← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, extendModuli, extendModuli, h1,
    ((h4 _ (h2 γ).1).2 τ h).2.1]
  conv_rhs => rw [← e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one]

def ImDetTransformLaw (g : ℕ) : Prop := ∀ γ : SubFamily g, ∀ τ ∈ siegelProof g,
  ‖(den γ.1 τ).det‖ ^ 2 * ((act2 γ.1 τ).map im).det = (τ.map im).det
theorem nsmul_eq_zero_of_mem_kernel (hP : ImDetTransformLaw g) (Δ : Subgroup (SubFamily g)) :
    SyzygyDegreeBound (fun x y : siegelProof g => kernelDet x.1 y.1) (fun (δ : Δ) x => (den δ.1.1 x.1).det) fun x => siegelNormalizer x.1 := by
  have pos : ∀ (x : siegelProof g) v, 0 ≤ v ⬝ᵥ extendModuli x.1 *ᵥ v := fun x v =>
    ((complex_structure_properties g).1 _ x.2).2.2.1.posSemidef.dotProduct_mulVec_nonneg v
  have cmp : ∀ (x y : siegelProof g) v, v ⬝ᵥ extendModuli y.1 *ᵥ v ≤ 4 * siegelDistance x y ^ 4 * (v ⬝ᵥ extendModuli x.1 *ᵥ v) ∧
      v ⬝ᵥ extendModuli x.1 *ᵥ v ≤ 4 * siegelDistance x y ^ 4 * (v ⬝ᵥ extendModuli y.1 *ᵥ v) := fun x y v => by
    rw [show siegelDistance x y ^ 4 = (siegelDistance x y ^ 2) ^ 2 by ring, (limitForm_sq_eq x y).1]
    exact ⟨(kernel_meanDet_bounds x.2 y.2).2.2.1 v, meanDet_comm (extendModuli y.1) (extendModuli x.1) ▸ (kernel_meanDet_bounds y.2 x.2).2.2.1 v⟩
  refine ⟨fun x => (normalizer_pos x.2).1, fun γ δ x => ?_, fun γ x => ?_, fun x => kernelDet_self x.2, fun x y h => ?_,
    ⟨16 ^ Fintype.card (SymplecticIndex g), 4 * Fintype.card (SymplecticIndex g), fun γ x y => ?_⟩, fun y => ?_⟩
  · exact (congrArg det ((((gram_bounds g).2.1 δ.1).2 x.1 x.2).2 γ.1)).trans (det_mul _ _)
  · refine (mul_self_inj (mul_nonneg (normalizer_pos (γ • x).2).1.le (norm_nonneg _)) (normalizer_pos x.2).1.le).1 ?_
    rw [mul_mul_mul_comm, (normalizer_pos (γ • x).2).2, (normalizer_pos x.2).2, ← hP γ.1 x.1 x.2]
    show 2 ^ g * ((act2 γ.1.1 x.1).map im).det * _ = _
    ring
  · refine (limitForm_sq_eq x y).2.lt_of_ne fun e => h (Subtype.ext ((complex_structure_properties g).2.1 x.2 y.2 ?_))
    have := congrArg (J (Fin g) ℝ * ·) ((kernel_meanDet_bounds x.2 y.2).2.1 (by rw [← (limitForm_sq_eq x y).1, ← e, one_pow]))
    simpa only [extendModuli, mul_neg, ← Matrix.mul_assoc, J_squared, neg_mul, one_mul, neg_neg] using this
  · have a1 := (limitForm_sq_eq x y).2
    have a2 := (limitForm_sq_eq (γ • x) y).2
    have a3 := one_le_pow₀ (n := 4) (one_le_mul_of_one_le_of_one_le a1 a2)
    have hActionBound := (kernel_meanDet_bounds (γ • y).2 y.2).2.2.2 (16 * (siegelDistance x y * siegelDistance (γ • x) y) ^ 4) (by linarith) fun v => by
      obtain ⟨w, rfl⟩ := (surjective_and_quadratic_invariant γ.1).1 v
      have b1 := (cmp (γ • x) y (toR (intToRat γ.1.1) *ᵥ w)).1
      rw [show _ ⬝ᵥ extendModuli (γ • x).1 *ᵥ _ = _ from (surjective_and_quadratic_invariant γ.1).2 x.1 x.2 w] at b1
      rw [show _ ⬝ᵥ extendModuli (γ • y).1 *ᵥ _ = _ from (surjective_and_quadratic_invariant γ.1).2 y.1 y.2 w]
      exact b1.trans ((mul_le_mul_of_nonneg_left (cmp x y w).2 (by positivity)).trans_eq (by ring))
    rw [← (limitForm_sq_eq _ _).1, mul_pow 16, ← pow_mul] at hActionBound
    exact (le_self_pow₀ (limitForm_sq_eq _ _).2 two_ne_zero).trans hActionBound
  · have hp := ((complex_structure_properties g).1 _ y.2).2.2.1
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : SymplecticIndex g × SymplecticIndex g => (extendModuli y.1)⁻¹ p.1 p.1 + 4 * extendModuli y.1 p.2 p.2).bddAbove
    refine summable_inv_pow_of_poly_bound (fun (δ : Δ) (p : SymplecticIndex g × SymplecticIndex g) => δ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Subtype.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ C 4 (fun γ => (limitForm_sq_eq _ _).2)
      fun γ p => ?_
    have b1 := (cmp (γ • y) y (toR (intToRat γ.1.1) *ᵥ Pi.single p.2 1)).1
    rw [show _ ⬝ᵥ extendModuli (γ • y).1 *ᵥ _ = _ from (surjective_and_quadratic_invariant γ.1).2 y.1 y.2 _, single_dotProduct, one_mul,
      mulVec_single_one (extendModuli y.1), col_apply] at b1
    have b2 := abs_le_inv_diag_add hp (toR (intToRat γ.1.1) *ᵥ Pi.single p.2 1) p.1
    have first_index_card_le_two_pow_T : (toR (intToRat γ.1.1) *ᵥ Pi.single p.2 1) p.1 = γ.1.1 p.1 p.2 := by simp [toR, intToRat]
    have hNormPowBound2 := one_le_pow₀ (n := 4) (limitForm_sq_eq (γ • y) y).2
    have hScaledCLe := mul_le_mul_of_nonneg_right (hC ⟨p, rfl⟩) (zero_le_one.trans hNormPowBound2)
    have hInvDiagLeMul := le_mul_of_one_le_right (hp.inv.diag_pos (i := p.1)).le hNormPowBound2
    rw [first_index_card_le_two_pow_T] at b2
    show _ ≤ C * siegelDistance (γ • y) y ^ 4
    linarith

theorem differentiableAt_tsum_of_bound {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ι → E → ℂ) {u : ι → ℝ} (hu : Summable u) {c : E}
    (h : ∀ᶠ x in 𝓝 c, ∀ i, DifferentiableAt ℂ (f i) x ∧ ‖f i x‖ ≤ u i) : DifferentiableAt ℂ (fun x => ∑' i, f i x) c := by
  obtain ⟨r, hRadiusPos, hr⟩ := Metric.eventually_nhds_iff_ball.1 h
  have r1 := half_pos hRadiusPos
  have b := fun x hx => hr x (ball_subset_ball (half_le_self hRadiusPos.le) hx)
  refine (hasFDerivAt_tsum_of_isPreconnected ((hu.add hu).div_const (r / 2)) isOpen_ball
    (convex_ball c (r / 2)).isPreconnected (fun i x hx => (b x hx i).1.hasFDerivAt) (fun i x hx => ?_)
    (mem_ball_self r1) (hu.of_norm_bounded fun i => (b c (mem_ball_self r1) i).2) (mem_ball_self r1)).differentiableAt
  have s := ball_half_subset x hx
  exact norm_fderiv_le_div_of_mapsTo_ball (fun y hy => (hr y (s hy) i).1.differentiableWithinAt)
    (fun y hy => (dist_le_norm_add_norm _ _).trans (add_le_add (hr y (s hy) i).2 (b x hx i).2)) r1
def hyPolar (x : Fin g → Fin g → ℂ) : CoordinateFamily g := of fun i j => 2⁻¹ * (x i j + x j i)
theorem symmetrize_eq {x : Fin g → Fin g → ℂ} (h : of x ∈ siegelProof g) : hyPolar x = of x := Matrix.ext fun i j => by
  have : x j i = x i j := h.1.apply i j
  simp only [hyPolar, of_apply, this]
  ring
theorem continuous_symmetrize : Continuous (hyPolar (g := g)) := continuous_matrix fun i j => by
  simp only [hyPolar, of_apply]
  fun_prop
theorem eventually_symmetrize_mem {c : Fin g → Fin g → ℂ} (h : hyPolar c ∈ siegelProof g) : ∀ᶠ x in 𝓝 c, hyPolar x ∈ siegelProof g := by
  have hc : Continuous fun z : (Fin g → Fin g → ℂ) × (Fin g → ℝ) => z.2 ⬝ᵥ (hyPolar z.1).map im *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_symmetrize.comp continuous_fst).matrix_map continuous_im).matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (hyPolar x).map im *ᵥ v) fun v hWitness => (hc.tendsto (c, v)).eventually_const_lt
      (h.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, hWitness⟩))] with x hx
  have s : (hyPolar x).IsSymm := Matrix.ext fun i j => by simp only [hyPolar, transpose_apply, of_apply, add_comm]
  refine ⟨s, PosDef.of_dotProduct_mulVec_pos (s.map im) fun v hWitness => ?_⟩
  have n := norm_pos_iff.2 hWitness
  have := hx (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
def pm (γ : MatrixFamily g ℤ) (σ τ : CoordinateFamily g) : ℂ := (-I • ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ +
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ - conjugateTauMatrix σ * den γ τ)).det
theorem pm_eq_kernel_mul_den (γ : SubFamily g) (σ : CoordinateFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : pm γ.1 σ τ = kernelDet (act2 γ.1 τ) σ * (den γ.1 τ).det := by
  rw [kernelDet, ← det_mul, Matrix.smul_mul, Matrix.sub_mul, act2,
    nonsing_inv_mul_cancel_right _ _ (((gram_bounds g).2.1 γ).2 τ h).1.isUnit, pm]
theorem differentiable_pm_symmetrize (γ : MatrixFamily g ℤ) (σ : CoordinateFamily g) : Differentiable ℂ fun x => pm γ σ (hyPolar x) := by
  simp only [pm, den, det_apply', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, hyPolar, of_apply,
    smul_eq_mul]
  fun_prop

structure IsSiegelModularForm (Δ : Subgroup (SubFamily g)) (k : ℕ) (f : CoordinateFamily g → ℂ) : Prop where
  holomorphic : IsHolomorphicOnSiegel f
  inv : ∀ γ ∈ Δ, ∀ τ ∈ siegelProof g, f (act2 γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∃ C : ℝ, ∀ τ ∈ siegelProof g, ‖f τ‖ * siegelNormalizer τ ^ k ≤ C
variable {Δ : Subgroup (SubFamily g)} {k l : ℕ} {f f' : CoordinateFamily g → ℂ}
theorem IsSiegelModularForm.const (c : ℂ) : IsSiegelModularForm Δ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖, fun _ _ => by simp⟩
theorem IsSiegelModularForm.mul (h : IsSiegelModularForm Δ k f) (h' : IsSiegelModularForm Δ l f') : IsSiegelModularForm Δ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.holomorphic.mul h'.holomorphic, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', fun τ t => ?_⟩
  have := (normalizer_pos t).1
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hC τ t) (hC' τ t) (by positivity) (le_trans (by positivity) (hC τ t))
theorem IsSiegelModularForm.sub2 (h : IsSiegelModularForm Δ k f) (h' : IsSiegelModularForm Δ k f') : IsSiegelModularForm Δ k fun τ => f τ - f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.holomorphic.sub h'.holomorphic, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C + C', fun τ t => ?_⟩
  have := mul_le_mul_of_nonneg_right (norm_sub_le (f τ) (f' τ)) (pow_pos (normalizer_pos t).1 k).le
  linarith [hC τ t, hC' τ t]
theorem IsSiegelModularForm.pow (h : IsSiegelModularForm Δ k f) (n : ℕ) : IsSiegelModularForm Δ (k * n) fun τ => f τ ^ n := by
  induction n with
  | zero => simpa only [pow_zero, mul_zero] using IsSiegelModularForm.const 1
  | succ n ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

def poincareSeries (Δ : Subgroup (SubFamily g)) (k : ℕ) (σ τ : CoordinateFamily g) : ℂ := ∑' δ : Δ, (kernelDet (act2 δ.1.1 τ) σ * (den δ.1.1 τ).det)⁻¹ ^ k
theorem continuous_volumeFactor : Continuous (siegelNormalizer (g := g)) :=
  Real.continuous_sqrt.comp (continuous_const.fun_mul (continuous_id.matrix_map continuous_im).matrix_det)
theorem continuous_kernel (σ : CoordinateFamily g) : Continuous fun τ => kernelDet τ σ :=
  Continuous.matrix_det (A := fun τ : CoordinateFamily g => -I • (τ - conjugateTauMatrix σ)) (by fun_prop)
theorem holomorphic_poincareSeries {σ : CoordinateFamily g} (hσ : σ ∈ siegelProof g) (h0 : ∀ δ : Δ, ∀ τ ∈ siegelProof g, pm δ.1.1 σ τ ≠ 0)
    (h : ∀ R : ℝ, ∃ u : Δ → ℝ, Summable u ∧ ∀ τ ∈ siegelProof g, ‖kernelDet τ σ‖ / (siegelNormalizer τ * siegelNormalizer σ) ≤ R → ∀ δ : Δ,
      ‖(pm δ.1.1 σ τ)⁻¹ ^ k‖ * (siegelNormalizer τ * siegelNormalizer σ) ^ k ≤ u δ) : IsHolomorphicOnSiegel (poincareSeries Δ k σ) := fun c hc => by
  have c1 : hyPolar c ∈ siegelProof g := by
    rw [symmetrize_eq hc]
    exact hc
  have n1 : Continuous fun x : Fin g → Fin g → ℂ => siegelNormalizer (hyPolar x) * siegelNormalizer σ := (continuous_volumeFactor.comp' continuous_symmetrize).fun_mul continuous_const
  have hDenomPos := mul_pos (normalizer_pos c1).1 (normalizer_pos hσ).1
  have hRatioTendsto : Tendsto (fun x => ‖kernelDet (hyPolar x) σ‖ / (siegelNormalizer (hyPolar x) * siegelNormalizer σ)) (𝓝 c) (𝓝 (‖kernelDet (hyPolar c) σ‖ / (siegelNormalizer (hyPolar c) * siegelNormalizer σ))) :=
    (((continuous_kernel σ).comp' continuous_symmetrize).norm.tendsto c).div (n1.tendsto c) hDenomPos.ne'
  obtain ⟨u, hu, h1⟩ := h (‖kernelDet (hyPolar c) σ‖ / (siegelNormalizer (hyPolar c) * siegelNormalizer σ) + 1)
  have d := differentiableAt_tsum_of_bound (fun (δ : Δ) x => (pm δ.1.1 σ (hyPolar x))⁻¹ ^ k) (hu.div_const ((siegelNormalizer (hyPolar c) * siegelNormalizer σ / 2) ^ k)) (c := c) (by
    filter_upwards [eventually_symmetrize_mem c1, hRatioTendsto.eventually_le_const (lt_add_one _),
      (n1.tendsto c).eventually_const_le (half_lt_self hDenomPos)] with x x1 scaled_C_zero_add_beta_le_C_zero_aux hInvProj δ
    refine ⟨((differentiable_pm_symmetrize δ.1.1 σ x).fun_inv (h0 δ _ x1)).fun_pow k, (le_div_iff₀ (pow_pos (half_pos hDenomPos) k)).2 ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hDenomPos).le hInvProj k) (norm_nonneg _)).trans (h1 _ x1 scaled_C_zero_add_beta_le_C_zero_aux δ))
  have e : ∀ x, of x ∈ siegelProof g → poincareSeries Δ k σ (of x) = ∑' δ : Δ, (pm δ.1.1 σ (hyPolar x))⁻¹ ^ k := fun x hx =>
    tsum_congr fun δ => by rw [symmetrize_eq hx, pm_eq_kernel_mul_den δ.1 σ hx]
  exact d.differentiableWithinAt.congr e (e c hc)
theorem eventually_isModularForm_poincare (hP : ImDetTransformLaw g) (Δ : Subgroup (SubFamily g)) (y : siegelProof g) : ∀ᶠ k in atTop, IsSiegelModularForm Δ k (poincareSeries Δ k y.1) := by
  have K := nsmul_eq_zero_of_mem_kernel hP Δ
  obtain ⟨m, hm⟩ := K.twistedKillingForm y
  obtain ⟨m', hm'⟩ := K.boundedStepPoints y
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop m'] with k k1_2 k2
  refine ⟨holomorphic_poincareSeries y.2 (fun δ τ t => ?_) fun R => (hm R).imp fun u h => ⟨h.1, fun τ t b δ => ?_⟩,
    fun γ u τ t => K.extendedGroupLaw k y ⟨τ, t⟩ ⟨γ, u⟩, (hm' k k2).imp fun C h τ t => h ⟨τ, t⟩⟩
  · rw [pm_eq_kernel_mul_den δ.1 y.1 t]
    exact mul_ne_zero (K.hNonzero ⟨_, arithmeticAction_mem_of_terms δ.1 t⟩ y) (K.automorphyFactor_ne_zero δ ⟨τ, t⟩)
  · rw [pm_eq_kernel_mul_den δ.1 y.1 t]
    exact h.2 k k1_2 ⟨τ, t⟩ b δ

theorem sector_and_auxiliary_inputs (hP : ImDetTransformLaw g) (Δ : Subgroup (SubFamily g)) {y : CoordinateFamily g} (hy : y ∈ siegelProof g) {T : Set (CoordinateFamily g)} (hT : T.Finite) :
    (∀ t ∈ T, t ∈ siegelProof g ∧ ∀ δ ∈ Δ, act2 δ.1 y ≠ t) → ∃ k f, IsSiegelModularForm Δ k f ∧ f y ≠ 0 ∧ ∀ t ∈ T, f t = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, _, .const 1, one_ne_zero, nofun⟩
  | @insert t T _ _ ih =>
    intro h
    obtain ⟨⟨t1, t2⟩, h⟩ := Set.forall_mem_insert.1 h
    obtain ⟨k, f, f1, f2, hFSpec⟩ := ih h
    obtain ⟨e, e0, he⟩ := (nsmul_eq_zero_of_mem_kernel hP Δ).sector_and_auxiliary_inputs ⟨y, hy⟩ ⟨t, t1⟩ fun δ x => t2 δ.1 δ.2 (congrArg Subtype.val x)
    obtain ⟨m, m1, hScaledMLarge, hMSpec⟩ := (he.and ((tendsto_id.const_mul_atTop' e0).eventually
      ((eventually_isModularForm_poincare hP Δ ⟨y, hy⟩).and (eventually_isModularForm_poincare hP Δ ⟨t, t1⟩)))).exists
    exact ⟨_, _, (((IsSiegelModularForm.const (poincareSeries Δ (e * m) t t)).mul hScaledMLarge).sub2 ((IsSiegelModularForm.const (poincareSeries Δ (e * m) y t)).mul hMSpec)).mul f1,
      mul_ne_zero m1 f2, Set.forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_eq_zero.2 (mul_comm _ _)) _,
        fun x hx => mul_eq_zero_of_right _ (hFSpec x hx)⟩⟩

end Siegel4.HasPermutationExpansion
