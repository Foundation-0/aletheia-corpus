/- Reading edition
Builds the lifted congruence subgroup, lifts Jacobi forms to functions on the larger
Siegel space via exp(2πi m·corner), checks modularity, and shows zero loci of Jacobi
polynomials are closed.
-/

import P.MixedShimura.R.RescalingAndLevelLowering
import P.MixedShimura.J.JacobiPointsAndSpecialSetModel

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem topLeftBlock_one : castBlock (1 : MatrixFamily (g + r) ℤ) = 1 :=
  Matrix.submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
def hat (H : FiniteCoords) (Γ : Subgroup (SubFamily g)) (r : ℕ) : Subgroup (SubFamily (g + r)) where
  carrier := {γ | FixesLowVectors γ ∧ ∃ γ₀ ∈ Γ, γ₀.1 = castBlock γ.1}
  one_mem' := ⟨FixesLowVectors.one2, 1, Γ.one_mem, topLeftBlock_one.symm⟩
  mul_mem' := by
    rintro γ δ ⟨a, γ₀, x, e⟩ ⟨b, δ₀, y, e'⟩
    exact ⟨FixesLowVectors.mul a b, _, Γ.mul_mem x y, by rw [H.topBlock_mul b a, ← e, ← e']; rfl⟩
  inv_mem' := by
    rintro γ ⟨a, γ₀, x, e⟩
    obtain ⟨δ₀, b, c, d⟩ := H.exists_scaled_trace_projection (FixesLowVectors.inv2 a)
    have : δ₀ * γ₀ = 1 := Subtype.ext (by
      rw [show (δ₀ * γ₀).1 = δ₀.1 * γ₀.1 from rfl, e, ← H.base_block_eq_of_lift d, ← H.topBlock_mul a (FixesLowVectors.inv2 a), inv_mul_cancel]
      exact topLeftBlock_one)
    exact ⟨FixesLowVectors.inv2 a, δ₀, by rw [eq_inv_of_mul_eq_one_left this]; exact Γ.inv_mem x, (H.base_block_eq_of_lift d).symm⟩
theorem mem_hat_of_congruent (H : FiniteCoords) {Γ : Subgroup (SubFamily g)} {N : ℕ} (hN : ∀ γ : SubFamily g, CongruentMod N γ.1 1 → γ ∈ Γ) {γ : SubFamily (g + r)}
    (p : FixesLowVectors γ) (h : CongruentMod N (castBlock γ.1) 1) : γ ∈ hat H Γ r := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection p
  exact ⟨p, γ₀, hN _ (by rwa [← H.base_block_eq_of_lift d]), (H.base_block_eq_of_lift d).symm⟩
theorem hat_of_principal_level (H : FiniteCoords) {Γ : Subgroup (SubFamily g)} {N : ℕ} (hPos13 : 0 < N) (hN : ∀ γ : SubFamily g, CongruentMod N γ.1 1 → γ ∈ Γ) :
    IsLowCongruenceSubgroup (hat H Γ r) :=
  ⟨fun _ h => h.1, N, hPos13, fun γ p h => mem_hat_of_congruent H hN p fun i j => by rw [← topLeftBlock_one (r := r)]; exact h _ _⟩
theorem closure_le_hat_of_dvd (H : FiniteCoords) (blockSumEmbedding : ThetaFamilyStructure g (n + 1) M 𝒯) {Γ : Subgroup (SubFamily g)} {N : ℕ}
    (hN : ∀ γ : SubFamily g, CongruentMod N γ.1 1 → γ ∈ Γ) (hNDvdM : N ∣ M) : degree_closure_realization g (n + 1) M ≤ hat H Γ (n + 1) := fun δ h =>
  mem_hat_of_congruent H hN ((blockSumEmbedding.mem δ).1 h).1 (CongruenceAndGaloisLifting.matrix_congr_of_dvd (hNDvdM.mul_left 2)
    ((blockSumEmbedding.hLiftCongr δ h).1.resolve_right fun a => n.succ_ne_zero a.1))

def jacobiColumn (T : CoordinateFamily (g + (n + 1))) : Fin g → ℂ := fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)
theorem offDiagCol_pointToModel (τ : CoordinateFamily g) (V : IsPowerProductForm g (n + 1) ℝ) (s : CoordinateFamily (n + 1)) : jacobiColumn (point2 τ V s) = remaining_condition τ fun i => V i 0 := by
  funext i
  simp only [jacobiColumn, point2, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
  rfl
theorem corner_pointToModel (τ : CoordinateFamily g) (V : IsPowerProductForm g (n + 1) ℝ) (s : CoordinateFamily (n + 1)) :
    point2 τ V s (Fin.natAdd g 0) (Fin.natAdd g 0) = s 0 0 - jacobiPhase τ fun i => V i 0 := by
  have a : ((local_rules V.toRows₂)ᵀ * (periodGraphQuotient τ * local_rules V)) 0 0 = jacobiPhase τ fun i => V i 0 := rfl
  have b : ((periodGraphQuotient τ * local_rules V)ᵀ * local_rules V.toRows₂) 0 0 = jacobiPhase τ fun i => V i 0 := dotProduct_comm _ _
  simp only [point2, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, a, b, smul_eq_mul]
  ring
theorem exp_two_pi_i_add2 (a b : ℂ) : hIdem4 (a + b) = hIdem4 a * hIdem4 b := CongruenceAndGaloisLifting.ex_add a b
def fourierJacobiLift (m : ℕ) (f : CoordinateFamily g → (Fin g → ℂ) → ℂ) (T : CoordinateFamily (g + (n + 1))) : ℂ :=
  f (tau2 T) (jacobiColumn T) * hIdem4 (m * T (Fin.natAdd g 0) (Fin.natAdd g 0))
theorem liftedForm_pointToModel (H : FiniteCoords) (f : CoordinateFamily g → (Fin g → ℂ) → ℂ) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (V : IsPowerProductForm g (n + 1) ℝ)
    {s : CoordinateFamily (n + 1)} (hs : s.IsSymm) : fourierJacobiLift m f (point2 τ V s) = twistedJacobiFunction m f τ (fun i => V i 0) * hIdem4 (m * s 0 0) := by
  rw [fourierJacobiLift, H.tau_point_to_model hτ V hs, offDiagCol_pointToModel, corner_pointToModel, twistedJacobiFunction, mul_assoc, ← exp_two_pi_i_add2]
  congr 2; ring
theorem character_corner_eq_exp (m : ℕ) (S : CoordinateFamily (n + 1)) : traceCharacter ((m : ℚ) • single 0 0 1) S = hIdem4 (m * S 0 0) := by
  have : ((m : ℚ) • single 0 0 1 : ReducedFourVertexData (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = single 0 0 (m : ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [traceCharacter, this, trace_single_mul, smul_eq_mul]
theorem hTopLeft {R : Type} [Field R] (p q : IsPowerProductForm g (n + 1) R) :
    (qᵀ * J (Fin g) R * p) 0 0 = (fun i => q i 0) ⬝ᵥ J (Fin g) R *ᵥ fun i => p i 0 := by
  rw [Matrix.mul_assoc]; rfl
theorem liftedForm_action_of_decomp (H : FiniteCoords) {Γ : Subgroup (SubFamily g)} {f : CoordinateFamily g → (Fin g → ℂ) → ℂ} (h : IsRealJacobiLaw Γ k m (twistedJacobiFunction m f))
    {γ : SubFamily (g + (n + 1))} {γ₀ b κ} (d : IsBlockLift γ γ₀ b κ) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (V : IsPowerProductForm g (n + 1) ℝ)
    {s : CoordinateFamily (n + 1)} (hs : s.IsSymm) : fourierJacobiLift m f (act2 γ.1 (point2 τ V s)) =
      twistedJacobiFunction m f (act2 γ₀.1 τ) (toR (intToRat γ₀.1) *ᵥ fun i => V i 0) * hIdem4 (m * s 0 0) := by
  have a := CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ
  have hFirstColumnEq : (fun i => realMatrix (hBoxCompat b) i 0) = fun i => ((b i 0 : ℤ) : ℝ) := by funext i; simp [realMatrix, hBoxCompat]
  have e1 : (fun i => (toR (intToRat γ₀.1) * V + realMatrix (hBoxCompat b)) i 0) =
      (toR (intToRat γ₀.1) *ᵥ fun i => V i 0) + fun i => ((b i 0 : ℤ) : ℝ) := by rw [← hFirstColumnEq]; rfl
  obtain ⟨x, hx⟩ : ∃ x : ℤ, κ 0 0 = x := by
    have := d.central_correction_eq_entry 0 0
    have z : ∀ y : SymplecticIndex g → ℚ, y ⬝ᵥ J (Fin g) ℚ *ᵥ y = 0 := fun y => by
      simp [J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, mul_comm]
    rw [Matrix.sub_apply, Matrix.smul_apply, hTopLeft, z, smul_zero, sub_zero] at this
    exact ⟨_, this⟩
  have e2 : shift2 (intToRat γ₀.1) (hBoxCompat b) κ V 0 0 =
      x - logDeriv2 (fun i => ((b i 0 : ℤ) : ℝ)) (toR (intToRat γ₀.1) *ᵥ fun i => V i 0) := by
    rw [shift2, scaledBoxBudget, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hTopLeft, hTopLeft, hFirstColumnEq]
    change ((κ 0 0 : ℚ) : ℝ) + (2 : ℝ)⁻¹ * (logDeriv2 (toR (intToRat γ₀.1) *ᵥ fun i => V i 0) _ -
      logDeriv2 _ (toR (intToRat γ₀.1) *ᵥ fun i => V i 0)) = _
    rw [hx, symplecticPairing_antisymm (fun i => ((b i 0 : ℤ) : ℝ)), Rat.cast_intCast]; ring
  rw [H.action_on_grid_components hτ V hs d, liftedForm_pointToModel H f a _ (hs.add (complexify_isSymm (H.shift_isSymm _ _ d.hyPolar V))), e1, h.2.1 _ a _ fun i => b i 0,
    Matrix.add_apply, local_rules, Matrix.map_apply, e2, mul_comm (hIdem4 _), mul_assoc, ← exp_two_pi_i_add2, ← mul_one (hIdem4 (m * s 0 0)),
    ← show hIdem4 ((m * x : ℤ) : ℂ) = 1 from CongruenceAndGaloisLifting.ex_eq_of_integer_shift _, ← exp_two_pi_i_add2, logDeriv2]
  congr 2; push_cast; ring
theorem liftedForm_modular_of_jacobi (H : FiniteCoords) (hRegimeBound : JacobiRealModelStatement) {Γ : Subgroup (SubFamily g)} {f : CoordinateFamily g → (Fin g → ℂ) → ℂ} (h : IsJacobiForm Γ k m f) :
    IsFourierJacobiForm (hat H Γ (n + 1)) k ((m : ℚ) • single 0 0 1) (fourierJacobiLift m f) := by
  have j := (((hRegimeBound g).2 Γ k m f).1 h).2
  refine ⟨(h.holo.comp (f := fun T : Fin (g + (n + 1)) → Fin (g + (n + 1)) → ℂ =>
    (fun i j => T (Fin.castAdd _ i) (Fin.castAdd _ j), fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)))
    (by fun_prop) fun T t => t.2).mul (by simp only [hIdem4, Matrix.of_apply]; fun_prop), ?_, fun T t S s => ?_,
    fun γ p c c0 => ?_⟩
  · rintro γ ⟨p, γ₁, x, e⟩ T t
    obtain ⟨γ₀, b, κ, d⟩ := H.exists_scaled_trace_projection p
    obtain rfl : γ₁ = γ₀ := Subtype.ext (e.trans (H.base_block_eq_of_lift d))
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [liftedForm_action_of_decomp H j d hτ V hs, j.1 _ x τ hτ, H.det_den_eq_det_den_base d, H.tau_point_to_model hτ V hs, liftedForm_pointToModel H f hτ V hs, mul_assoc]
  · obtain ⟨τ, hτ, V, s', hs, rfl⟩ := H.rep t
    change _ = traceCharacter _ S * _
    rw [← H.point_to_model_add_corner hτ V hs, liftedForm_pointToModel H f hτ V hs, liftedForm_pointToModel H f hτ V (hs.add s), character_corner_eq_exp, Matrix.add_apply, mul_add, exp_two_pi_i_add2]
    ring
  · obtain ⟨γ₀, b, κ, d⟩ := H.exists_scaled_trace_projection p
    obtain ⟨C, hC⟩ := j.2.2 γ₀ c c0
    refine ⟨C, fun T t hTCondition => ?_⟩
    have p1 : ((tau2 T).map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      convert hTCondition.submatrix (Fin.castAdd (n + 1)) using 1
      ext i j; simp [tau2, Matrix.one_apply]
    have p2 := ((H.base_ad_cube_mul_vec g _).1 T t).2.2.1.1 ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef hTCondition⟩
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [H.tau_point_to_model hτ V hs] at p1
    rw [H.subspaceBlock_pointToModel hτ V hs] at p2
    have hImEntryPos : 0 < (s 0 0).im := p2.diag_pos (i := 0)
    have hExpNormLeOne : ‖hIdem4 (m * s 0 0)‖ ≤ 1 := by
      have : (2 * Real.pi * I * (m * s 0 0)).re = -(2 * Real.pi * (m * (s 0 0).im)) := by simp
      rw [hIdem4, Complex.norm_exp, this, Real.exp_le_one_iff, neg_nonpos]
      positivity
    rw [liftedForm_action_of_decomp H j d hτ V hs, H.det_den_eq_det_den_base d, H.tau_point_to_model hτ V hs, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hExpNormLeOne).trans (hC τ hτ p1 _)

def diagEntry (j : Fin n) : UpperIndex (n + 1) := some ⟨(j.succ, j.succ), le_rfl⟩
theorem diagSlot_vector_eq_single {K : Type} [DivisionRing K] (j : Fin n) : (fun i => (pairIndicator (diagEntry j) i : K)) = Pi.single j.succ 1 := by
  funext i
  simp only [pairIndicator, diagEntry, Option.elim, or_self, Pi.single_apply]
  split_ifs <;> simp
theorem character_diagSlot (j : Fin n) (S : CoordinateFamily (n + 1)) : traceCharacter (segmentProfile (diagEntry j)) S = ex (S j.succ j.succ / 2) := by
  rw [tailWitt_segmentProfile, diagSlot_vector_eq_single]; simp
theorem character_none_eq_one (S : CoordinateFamily r) : traceCharacter (segmentProfile none) S = 1 := by
  rw [show segmentProfile none = (0 : ReducedFourVertexData r ℚ) by ext i j; simp [segmentProfile, pairIndicator], tailWitt_zero_left]
theorem smul_single_isSymm (t : ℂ) : (t • single 0 0 1 : CoordinateFamily (n + 1)).IsSymm :=
  Matrix.IsSymm.smul (by rw [Matrix.IsSymm, transpose_single]) t
theorem exists_lift_decomposition (hRegimeBound : JacobiRealModelStatement) {p : SiegelFiberTorusPoint g n} (h : p ∈ univ2 g n) : ∃ v, p.2.1 = remaining_condition p.1 v ∧
    signMatrix p = point2 p.1 (firstColumnMatrix n v) (size2 p.2.2 + jacobiPhase p.1 v • single 0 0 1) ∧ (size2 p.2.2 + jacobiPhase p.1 v • single 0 0 1).IsSymm := by
  obtain ⟨τ, z, y⟩ := p
  obtain ⟨v, rfl⟩ := ((hRegimeBound g).1 τ h.1).1 z
  exact ⟨v, rfl, embedPoint_eq_pointToModel τ v y, (isSymm_diagonal _).add (smul_single_isSymm _)⟩
theorem lift_mem_and_topBlock (H : FiniteCoords) (hRegimeBound : JacobiRealModelStatement) {p : SiegelFiberTorusPoint g n} (h : p ∈ univ2 g n) : signMatrix p ∈ siegelBlockMatrices g (n + 1) ∧ tau2 (signMatrix p) = p.1 := by
  obtain ⟨v, -, e, s⟩ := exists_lift_decomposition hRegimeBound h
  rw [e]; exact ⟨H.mem_hom_iff_intertwines h.1 _ s, H.tau_point_to_model h.1 _ s⟩
theorem coord_lift_diagSlot (H : FiniteCoords) (b1 : hBOne) (hRegimeBound : JacobiRealModelStatement) {p : SiegelFiberTorusPoint g n} (h : p ∈ univ2 g n) (x : LayeredIndex g M) (j : Fin n) :
    co M (signMatrix p) (diagEntry j, x) = thetaConstantAtLevel M p.1 x * p.2.2 j := by
  obtain ⟨v, -, e, s⟩ := exists_lift_decomposition hRegimeBound h
  have t0 := H.mem_hom_iff_intertwines h.1 (0 : IsPowerProductForm g (n + 1) ℝ) isSymm_zero
  have hEvalEq := (co_eq_theta_mul_trace_character (M := M) b1 t0 (none, x)).symm.trans (coord_none_eq_thetaNull b1 t0 x)
  rw [character_none_eq_one, mul_one, H.lowerUnit_pointToModel h.1 _ isSymm_zero, H.tau_point_to_model h.1 _ isSymm_zero, Matrix.zero_mulVec] at hEvalEq
  have z : firstColumnMatrix n v *ᵥ Pi.single j.succ 1 = 0 := by funext i; simp [firstColumnMatrix]
  have w : (size2 p.2.2 + jacobiPhase p.1 v • single 0 0 1 : CoordinateFamily (n + 1)) j.succ j.succ = log (p.2.2 j) / (Real.pi * I) := by
    simp [size2, (Fin.succ_ne_zero j).symm]
  rw [e, co_eq_theta_mul_trace_character b1 (H.mem_hom_iff_intertwines h.1 _ s), H.tau_point_to_model h.1 _ s, H.lowerUnit_pointToModel h.1 _ s, H.subspaceBlock_pointToModel h.1 _ s, diagSlot_vector_eq_single, z, character_diagSlot, w, hEvalEq]
  congr 1
  rw [ex]
  refine Eq.trans (congrArg exp ?_) (exp_log (h.2 j))
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
theorem liftedForm_lift_eq (H : FiniteCoords) (hRegimeBound : JacobiRealModelStatement) (f : CoordinateFamily g → (Fin g → ℂ) → ℂ) {p : SiegelFiberTorusPoint g n} (h : p ∈ univ2 g n) :
    fourierJacobiLift m f (signMatrix p) = f p.1 p.2.1 := by
  obtain ⟨v, a, e, s⟩ := exists_lift_decomposition hRegimeBound h
  have w : (size2 p.2.2 + jacobiPhase p.1 v • single 0 0 1 : CoordinateFamily (n + 1)) 0 0 = jacobiPhase p.1 v := by simp [size2]
  rw [e, liftedForm_pointToModel H f h.1 _ s, w, a]
  change twistedJacobiFunction m f p.1 v * _ = _
  rw [twistedJacobiFunction, mul_assoc, ← exp_two_pi_i_add2, neg_add_cancel]; simp [hIdem4]
theorem exists_eq_smul_single_of_mem {S : CoordinateFamily (n + 1)} (h : S ∈ baseChangeSubmodule ℂ (hENondegenerate2 n)) : ∃ t : ℂ, S = t • single 0 0 1 := by
  refine (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := Submodule.span ℂ {single 0 0 1})).2 ?_ h)).imp
    fun _ => Eq.symm
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hA
  refine Submodule.mem_span_singleton.2 ⟨q, Matrix.ext fun i j => ?_⟩
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem zeroLocus_jacobiPoly_closed (H : FiniteCoords) (st : ModularAndThetaFormPowerComparison) (hGridInvariance : MumfordTateAlgebraStatement) (b1 : hBOne) (hSpecial3 : ClosedZeroLocusOfGrowthBound) (quadratic_limit_of_bounded_defect : MonomialCoordinateCompatibility) (hRegimeBound : JacobiRealModelStatement) (G : Good g M c 𝒯)
    (blockSumEmbedding : ThetaFamilyStructure g (n + 1) M 𝒯) (D : AsympMonotone g (n + 1) M (hENondegenerate2 n)) {Γ : Subgroup (SubFamily g)} {N : ℕ} (hPos13 : 0 < N)
    (hN : ∀ γ : SubFamily g, CongruentMod N γ.1 1 → γ ∈ Γ) (hNDvdM : N ∣ M) {Φ : SiegelFiberTorusPoint g n → ℂ} (h : Φ ∈ jacobiPolynomialFunctions Γ n) :
    F.Closed2 (univ2 g n) (F.coordForm fun p => D.θ (signMatrix p)) {p ∈ univ2 g n | Φ p = 0} := by
  obtain ⟨k, m, s, f, hf, rfl⟩ := h
  obtain ⟨A, hA⟩ : ∃ A, ∀ α ∈ s, ∀ j, α j ≤ A := ⟨∑ α ∈ s, ∑ j, α j, fun α a j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun α : Fin n → ℕ => ∑ j, α j) (fun _ _ => Nat.zero_le _) a)⟩
  obtain ⟨e, e0, hEWitness⟩ := wt H st G.grading_rep (θ := co (r := n + 1) M) fun T t x => coord_none_eq_thetaNull b1 t x
  refine closed_of_separating_functions (fun _ h => h.1) fun p hp hPCondition => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 G.grading_rep).2.2.2.1 p.1 hp.1)
  obtain ⟨Ψ, hPsiSumEq, w⟩ : ∃ Ψ : CoordinateFamily (g + (n + 1)) → ℂ, (∀ T, Ψ T = ∑ α ∈ s, fourierJacobiLift m (f α) T *
      ∏ j, co M T (diagEntry j, x) ^ α j * co M T (none, x) ^ (A - α j)) ∧ Ψ ∈ uniformAuxiliaryCoordinateData g M (2 * k + n * A) Set.univ := by
    refine ⟨∑ α ∈ s, fourierJacobiLift m (f α) * ∏ j, (fun T => co M T (diagEntry j, x)) ^ α j * (fun T => co M T (none, x)) ^ (A - α j),
      fun T => by simp, Submodule.sum_mem _ fun α a => ?_⟩
    have := (hasThetaTransport_of_fourierJacobi H G (hat_of_principal_level H hPos13 hN) (liftedForm_modular_of_jacobi H hRegimeBound (hf α a))).mul (IsBoundedFourierJacobiFunction.abelianProd Finset.univ fun j =>
      ((hasThetaTransport_coord H b1 G blockSumEmbedding (diagEntry j, x)).pow (α j)).mul ((hasThetaTransport_coord H b1 G blockSumEmbedding (none, x)).pow (A - α j)))
    rw [show ∑ j, (α j * 1 + (A - α j) * 1) = n * A by simp [hA α a]] at this
    exact this.scheme_bound_of_auxiliary_inputs trivial
  have sc : ∀ (t : ℂ) (α : Fin n → ℕ), α ∈ s → ∀ (y : Fin n → ℂ) (u : ℂ),
      ∏ j, (t * y j) ^ α j * (t * u) ^ (A - α j) = t ^ (n * A) * ∏ j, y j ^ α j * u ^ (A - α j) := fun t α a y u => by
    rw [mul_comm n, pow_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (hA α a j)]
  have c1 := zero_set_closed_of_homogeneous b1 hSpecial3 G blockSumEmbedding (pow_mem_jacobiSpan respectsWeights_univ (d := 0) w e) fun T t T' t' u hu => by
    obtain ⟨y, hy⟩ := (blockSumEmbedding.off T' t').2 none
    obtain ⟨δ, a, rfl⟩ := blockSumEmbedding.sep T t T' t' ⟨u, fun z => hy (by rw [hu, z, zero_smul]; rfl), hu⟩
    have hTransform14 : Ψ (act2 δ.1 T) = (den δ.1 T).det ^ k * u ^ (n * A) * Ψ T := by
      rw [hPsiSumEq, hPsiSumEq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α b => ?_
      simp only [hu, Pi.smul_apply, smul_eq_mul]
      rw [sc u α b, (liftedForm_modular_of_jacobi H hRegimeBound (hf α b)).inv δ (closure_le_hat_of_dvd H blockSumEmbedding hN hNDvdM a) T t]; ring
    rw [Pi.pow_apply, Pi.pow_apply, hTransform14, mul_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul,
      ← hEWitness δ ((blockSumEmbedding.mem δ).1 a).1 ((blockSumEmbedding.mem δ).1 a).2 T t u hu]
    ring
  have q := ((quadratic_limit_of_bounded_defect g _ M c 𝒯 G _ D).2.1 ⊤).2.1 {T ∈ siegelBlockMatrices g (n + 1) | (Ψ ^ e) T = 0}
  rw [Subfield.coe_top] at q
  have c2 := dropUnit (σ := signMatrix) (fun p h => (lift_mem_and_topBlock H hRegimeBound h).1) (q.2 ⟨c1, fun T t => by
    rw [(((hGridInvariance g _).2.2 T t.1).2.2.2.2.2 _ D.symm).2.2.2]
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨u, rfl⟩ := exists_eq_smul_single_of_mem hS
    have hTransform14 : Ψ (T + idempotent_combination_mul g (u • single 0 0 1)) =
        traceCharacter (r := n + 1) ((m : ℚ) • single 0 0 1) (u • single 0 0 1) * Ψ T := by
      have a : ∀ j, co M (T + idempotent_combination_mul g (u • single 0 0 1)) (diagEntry j, x) = co M T (diagEntry j, x) := fun j => by
        rw [(hasThetaTransport_coord H b1 G blockSumEmbedding (diagEntry j, x)).idx T t.1 _ (smul_single_isSymm u), character_diagSlot]
        simp [ex, (Fin.succ_ne_zero j).symm]
      have b : co M (T + idempotent_combination_mul g (u • single 0 0 1)) (none, x) = co M T (none, x) := by
        rw [(hasThetaTransport_coord H b1 G blockSumEmbedding (none, x)).idx T t.1 _ (smul_single_isSymm u), character_none_eq_one, one_mul]
      rw [hPsiSumEq, hPsiSumEq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α y => ?_
      simp only [a, b]
      rw [(liftedForm_modular_of_jacobi H hRegimeBound (hf α y)).index T t.1 _ (smul_single_isSymm u), mul_assoc]; rfl
    refine ⟨(H.symmetric_corner_translation t.1 (smul_single_isSymm u)).1, ?_⟩
    rw [Pi.pow_apply, hTransform14, mul_pow]
    exact mul_eq_zero_of_right _ t.2⟩)
  have ev : ∀ p ∈ univ2 g n, Ψ (signMatrix p) = thetaConstantAtLevel M p.1 x ^ (n * A) * ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j :=
    fun p h => by
      rw [hPsiSumEq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α a => ?_
      have := sc (thetaConstantAtLevel M p.1 x) α a p.2.2 1
      simp only [mul_one, one_pow] at this
      simp only [coord_lift_diagSlot H b1 hRegimeBound h, coord_none_eq_thetaNull b1 (lift_mem_and_topBlock H hRegimeBound h).1, (lift_mem_and_topBlock H hRegimeBound h).2]
      rw [this, liftedForm_lift_eq H hRegimeBound _ h]; ring
  obtain ⟨φ, a, b, d⟩ := exists_separator_of_closed c2 hp fun z => hPCondition ⟨hp, by
    have := z.2.2
    rw [Pi.pow_apply, ev p hp] at this
    exact (mul_eq_zero.1 (pow_eq_zero_iff e0.ne' |>.1 this)).resolve_left (pow_ne_zero _ hx)⟩
  refine ⟨φ, a, fun t ht => b t ⟨ht.1, (lift_mem_and_topBlock H hRegimeBound ht.1).1, ?_⟩, d⟩
  have z : ∑ α ∈ s, f α t.1 t.2.1 * ∏ j, t.2.2 j ^ α j = 0 := ht.2
  rw [Pi.pow_apply, ev t ht.1, z, mul_zero, zero_pow e0.ne']

end MixedShimura2.ProjectiveTransfer
