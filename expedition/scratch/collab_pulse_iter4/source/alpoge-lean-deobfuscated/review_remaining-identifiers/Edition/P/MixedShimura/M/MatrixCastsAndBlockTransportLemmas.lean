/- Reading edition
Collects cast lemmas from rational, integer and real matrices to complex ones, relates
symplectic actions to coordinate formulas, and derives uniqueness and pullback properties
of Galois theta transports.
-/

import P.MixedShimura.B.BlockReindexingOfThetaTransports
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.G
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints (complexEquality L tripleNormLimit AffineThetaData integralSymplecticBlock hInitialBound3 ValuationFieldModels extendedForm BlockMatrix matrixCentralizer realPeriodCoords hMem8 intToComplex3 integerLattice4 congr_iff_limMatrix_eq congruent_iff_map_eq theta_datum compatibleLift_iff_transport IsAsymptoticallyDivisible HasBoundedDenominator4 topRightBlock bottomRightBlock standard_J_symplecticForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : CoordinateFamily (g + r)} {u : ℕ → MatrixFamily (g + r) ℤ}

def ratMatrixToComplex {a b : Type} (X : Matrix a b ℚ) : Matrix a b ℂ := X.map (Rat.castHom ℂ)
theorem realCast_ratMatrix_eq {a b : Type} (X : Matrix a b ℚ) : local_rules (realMatrix X) = ratMatrixToComplex X := by ext; simp [local_rules, realMatrix, ratMatrixToComplex]
theorem ratCast_intCast_eq {a b : Type} (X : Matrix a b ℤ) : ratMatrixToComplex (X.map Int.cast) = intToComplex3 X := by ext; simp [intToComplex3, ratMatrixToComplex]
theorem rat_matrix_to_complex_mul {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) : ratMatrixToComplex (X * Y) = ratMatrixToComplex X * ratMatrixToComplex Y := Matrix.map_mul
theorem real_matrix_to_complex_mul {a b c : Type} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) : local_rules (X * Y) = local_rules X * local_rules Y :=
  Matrix.map_mul (f := ofRealHom)
theorem ratCast_smul3 {a b : Type} (q : ℚ) (X : Matrix a b ℚ) : ratMatrixToComplex (q • X) = (q : ℂ) • ratMatrixToComplex X := by ext; simp [ratMatrixToComplex]
theorem ratCast_add2 {a b : Type} (X Y : Matrix a b ℚ) : ratMatrixToComplex (X + Y) = ratMatrixToComplex X + ratMatrixToComplex Y := by ext; simp [ratMatrixToComplex]
theorem rat_matrix_to_complex_sub {a b : Type} (X Y : Matrix a b ℚ) : ratMatrixToComplex (X - Y) = ratMatrixToComplex X - ratMatrixToComplex Y := by ext; simp [ratMatrixToComplex]
theorem rat_matrix_to_complex_injective {a b : Type} {X Y : Matrix a b ℚ} (h : ratMatrixToComplex X = ratMatrixToComplex Y) : X = Y := by
  ext i j; exact (Rat.castHom ℂ).injective (congrFun (congrFun h i) j)
theorem ofReal_matrix_injective {a b : Type} {X Y : Matrix a b ℝ} (h : local_rules X = local_rules Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem ratCast_J_eq : ratMatrixToComplex (J (Fin g) ℚ) = hMem8 (J (Fin g) ℤ) := by rw [← GaloisActionOnDomainPoints.intToRat_J]; exact ratCast_intCast_eq _
theorem realCast_J_eq : local_rules (J (Fin g) ℝ) = hMem8 (J (Fin g) ℤ) := by rw [← GaloisActionOnDomainPoints.realCast_J]; exact GaloisActionOnDomainPoints.ofReal_realMatrix _
theorem isLinearApproach_const {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : HasBoundedDenominator4 fun _ => ratMatrixToComplex X := by
  obtain ⟨N, hN, m, h⟩ := GaloisActionOnDomainPoints.isRational_ratCast fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem exists_rat_of_linearApproach_const {a b : Type} {X : Matrix a b ℂ} (h : HasBoundedDenominator4 fun _ => X) : ∃ Y, X = ratMatrixToComplex Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h 0
  exact ⟨(D : ℚ)⁻¹ • Z.map Int.cast, by
    rw [ratCast_smul3, ratCast_intCast_eq, ← e, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem blockRestrict_ratCast_lift (γ : MatrixFamily g ℚ) (b : IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ) : reindexedSubmatrix (ratMatrixToComplex (jacobiBlockMatrix γ b c)) = ValuationFieldModels (J (Fin g) ℤ) (ratMatrixToComplex γ) (ratMatrixToComplex b) (ratMatrixToComplex c) := by
  have : reindexedSubmatrix (jacobiBlockMatrix γ b c) = hInitialBound3 γ b (-(bᵀ * J (Fin g) ℚ * γ)) 1 (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b)) := by
    rw [jacobiBlockMatrix, matrixBlock, blockRestrict_reindex, hInitialBound3, one_smul]
  refine (congrArg ratMatrixToComplex this).trans ((GaloisActionOnDomainPoints.blockMatrix_map _ _ _ _ _ _).trans ?_)
  rw [ValuationFieldModels, map_one, ← ratCast_J_eq]
  congr 1 <;> (ext; simp [ratMatrixToComplex, mul_apply])
theorem symplectic_block_action_coordinates (routing_lower_bound : GramDeterminantBounds) (hHeightBound41 : MixedCoordinateStatement) (hT : T ∈ siegelBlockMatrices g r) {γ : MatrixFamily g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : IsPowerProductForm g r ℚ)
    {c : ReducedFourVertexData r ℚ} (hc : c.IsSymm) : rationalSymplecticAction (jacobiBlockMatrix γ b c) T ∈ siegelBlockMatrices g r ∧ tau2 (rationalSymplecticAction (jacobiBlockMatrix γ b c) T) = rationalSymplecticAction γ (tau2 T) ∧
      local_rules (lowerUnit (rationalSymplecticAction (jacobiBlockMatrix γ b c) T)) = ratMatrixToComplex γ * local_rules (lowerUnit T) + ratMatrixToComplex b ∧ hSignSq (rationalSymplecticAction (jacobiBlockMatrix γ b c) T) = hSignSq T + (ratMatrixToComplex c + (2 : ℂ)⁻¹ •
        ((ratMatrixToComplex γ * local_rules (lowerUnit T))ᵀ * hMem8 (J (Fin g) ℤ) * ratMatrixToComplex b - (ratMatrixToComplex b)ᵀ * hMem8 (J (Fin g) ℤ) * (ratMatrixToComplex γ * local_rules (lowerUnit T)))) := by
  obtain ⟨a1, a2, -⟩ := (hHeightBound41 g r).1 T hT
  have e := ((hHeightBound41 g r).2.1 (tau2 T) hT.2 (lowerUnit T) _ a2).2.2.2.2 γ hγ b c hc
  rw [a1] at e
  have hSumSymm : (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T)).IsSymm := (hc.map _).add (IsSymm.smul (by
    generalize toR γ * lowerUnit T = q
    simp [IsSymm, scaledBoxBudget, J_transpose, Matrix.mul_assoc, sub_eq_add_neg, add_comm]) _)
  obtain ⟨c1, c2, hBound56, slotLabels, -⟩ := (hHeightBound41 g r).2.1 _ (GaloisActionOnDomainPoints.periodComplexStructure_action routing_lower_bound hγ hT.2).1 (toR γ * lowerUnit T + realMatrix b) _ (a2.add (hSumSymm.map ofReal))
  have x : ratMatrixToComplex γ * local_rules (lowerUnit T) = local_rules (toR γ * lowerUnit T) := by rw [real_matrix_to_complex_mul, ← realCast_ratMatrix_eq]; rfl
  rw [e, x]
  refine ⟨c1, c2, (congrArg local_rules hBound56).trans ?_, slotLabels.trans (congrArg _ ?_)⟩
  · ext; simp [local_rules, realMatrix, ratMatrixToComplex]
  · rw [← realCast_J_eq]
    generalize toR γ * lowerUnit T = q
    ext; simp [local_rules, realMatrix, ratMatrixToComplex, scaledBoxBudget, mul_apply]
theorem eq_of_coords_eq3 (hHeightBound41 : MixedCoordinateStatement) (hT : T ∈ siegelBlockMatrices g r) (hT' : T' ∈ siegelBlockMatrices g r) (a : tau2 T = tau2 T') (b : local_rules (lowerUnit T) = local_rules (lowerUnit T'))
    (c : hSignSq T = hSignSq T') : T = T' := by
  rw [← ((hHeightBound41 g r).1 T hT).1, a, ofReal_matrix_injective b, c, ((hHeightBound41 g r).1 T' hT').1]
theorem sharedIntervalData_of_bounded {G : ℕ} {u u' : ℕ → MatrixFamily G ℤ} (c : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u N) (u N'))
    (c' : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u' N) (u' N')) {α β : MatrixFamily G ℚ}
    (h : IsAsymptoticallyDivisible fun K => hMem8 (u' K) * ratMatrixToComplex α - ratMatrixToComplex β * hMem8 (u K)) : IsRationallyIntertwined u u' α β := by
  obtain ⟨D, A, hD, hA⟩ := GaloisActionOnDomainPoints.exists_integral_matrix_multiple α
  obtain ⟨E, B, hE, hB⟩ := GaloisActionOnDomainPoints.exists_integral_matrix_multiple β
  refine ⟨E * D, (E : ℤ) • A, (D : ℤ) • B, by positivity, by rw [GaloisActionOnDomainPoints.intToRat_smul, hA, smul_smul]; norm_cast,
    by rw [GaloisActionOnDomainPoints.intToRat_smul, hB, smul_smul, mul_comm]; norm_cast, fun N hN => ?_⟩
  obtain ⟨K, hK, h⟩ := h N hN
  have p : 0 < K * N := by positivity
  obtain ⟨Z, e⟩ := h (K * N) p (Dvd.intro _ rfl)
  have a : intToComplex3 A = (D : ℂ) • ratMatrixToComplex α := by rw [← ratCast_intCast_eq]; exact (congrArg ratMatrixToComplex hA).trans (ratCast_smul3 _ _)
  have b : intToComplex3 B = (E : ℂ) • ratMatrixToComplex β := by rw [← ratCast_intCast_eq]; exact (congrArg ratMatrixToComplex hB).trans (ratCast_smul3 _ _)
  have := congr_iff_limMatrix_eq.1 (GaloisActionOnDomainPoints.matrixModEq_of_cast_sub_eq_smul (A := u' (K * N) * (E : ℤ) • A) (B := (D : ℤ) • B * u (K * N)) (N := N)
    (Z := (E * D : ℤ) • Z) (by
      simp only [GaloisActionOnDomainPoints.intToComplex_mul, GaloisActionOnDomainPoints.castMatrix_zsmul2, a, b, smul_comm (N : ℂ), ← e, mul_smul_comm, smul_mul_assoc]
      change _ • _ • (hMem8 _ * _) - _ • _ • (_ * hMem8 _) = _
      push_cast; module))
  rw [map_mul, map_mul, ← congr_iff_limMatrix_eq.1 (c N _ p (Dvd.intro_left _ rfl)), ← congr_iff_limMatrix_eq.1 (c' N _ p (Dvd.intro_left _ rfl)),
    ← map_mul, ← map_mul] at this
  exact congr_iff_limMatrix_eq.2 this
theorem blockRestrict_mul_sub_mul (A B C D : MatrixFamily (g + r) ℂ) : reindexedSubmatrix (A * B - C * D) = reindexedSubmatrix A * reindexedSubmatrix B - reindexedSubmatrix C * reindexedSubmatrix D := by
  rw [← blockRestrict_mul, ← blockRestrict_mul]; rfl
theorem rel_conj_transpose {a b : Type} [Fintype a] {N : ℕ} {X Y : Matrix a a ℤ} (h : GaloisActionOnDomainPoints.MatrixModEq N X Y) (D : Matrix a b ℤ) :
    GaloisActionOnDomainPoints.MatrixModEq N (Dᵀ * X * D) (Dᵀ * Y * D) := congruent_iff_map_eq.2 (by simp only [Matrix.map_mul]; rw [congruent_iff_map_eq.1 h])
theorem block_of_blockRestrict {X : ℕ → MatrixFamily (g + r) ℂ} (h : IsAsymptoticallyDivisible fun K => reindexedSubmatrix (X K)) : IsAsymptoticallyDivisible X :=
  (h.scaleChain (fun i _ => (e3 g r).symm i) fun _ j => (e3 g r).symm j).congr fun K _ => by ext; simp [reindexedSubmatrix]
theorem symplectic_scaled_integral {α : MatrixFamily g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {D : ℕ} (hD : 0 < D) {A : MatrixFamily g ℤ}
    (hA : intToRat A = (D : ℚ) • α) : Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ ∧ ratMatrixToComplex α = (D : ℂ)⁻¹ • hMem8 A :=
  ⟨GaloisActionOnDomainPoints.intToRat_injective (by
    rw [GaloisActionOnDomainPoints.rat_matrix_mul, GaloisActionOnDomainPoints.rat_matrix_mul, GaloisActionOnDomainPoints.ratCast_transpose, GaloisActionOnDomainPoints.intToRat_smul, GaloisActionOnDomainPoints.intToRat_J, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast), by
    rw [show hMem8 A = (D : ℂ) • ratMatrixToComplex α from (ratCast_intCast_eq A).symm.trans ((congrArg ratMatrixToComplex hA).trans (ratCast_smul3 _ _)),
      inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem transport_unique_of_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hRouting4 : JacobiGroupLiftStatement) (hHeightBound41 : MixedCoordinateStatement) (hF : RelativeScaledBasisBound) (b1 : hBOne) : GaloisTransportUnique := by
  intro g r σ T T' T'' u u'' α hα m m''
  obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((hRouting4 g r).1 ℚ).1 α).1 hα
  obtain ⟨a1, a2, a3, hRel16⟩ := symplectic_block_action_coordinates routing_lower_bound hHeightBound41 m.src hγ b hc
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hBlockSpec⟩, e⟩ := GaloisActionOnDomainPoints.galois_symplectic_action_transport l1 routing_lower_bound g σ _ _ _ _ _ γ hγ m.pure (a2 ▸ m''.pure)
  obtain ⟨b', hb'⟩ : ∃ b', local_rules (lowerUnit T'') = ratMatrixToComplex β * local_rules (lowerUnit T') + b' := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨c', hc'⟩ : ∃ c', hSignSq T'' = hSignSq T' + (c' + (2 : ℂ)⁻¹ • ((ratMatrixToComplex β * local_rules (lowerUnit T'))ᵀ * hMem8 (J (Fin g) ℤ) * b' -
    b'ᵀ * hMem8 (J (Fin g) ℤ) * (ratMatrixToComplex β * local_rules (lowerUnit T')))) := ⟨hSignSq T'' - hSignSq T' - _, by rw [sub_add_cancel, add_sub_cancel]⟩
  have sc : c'.IsSymm := by
    have hO : (hMem8 (J (Fin g) ℤ))ᵀ = -hMem8 (J (Fin g) ℤ) := by rw [← GaloisActionOnDomainPoints.intToComplex_transpose, J_transpose, map_neg]
    rw [← add_assoc, ← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at hc'
    rw [← hc']
    refine (((hHeightBound41 g r).1 _ m''.tgt).2.1.sub (IsSymm.smul ?_ _)).sub ((hHeightBound41 g r).1 _ m.tgt).2.1
    generalize ratMatrixToComplex β * local_rules (lowerUnit T') = q
    simp [IsSymm, hO, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  obtain ⟨p1, p2, hPairSpec⟩ := GaloisActionOnDomainPoints.intertwine_affine_blocks (theta_datum l1 m.pure.src) (theta_datum l1 m''.pure.src) (theta_datum l1 m.pure.tgt) (theta_datum l1 m''.pure.tgt)
    (theta_property_of_scaled_basis_bound hF m''.pure.src) (theta_property_of_scaled_basis_bound hF m''.pure.tgt) (matches_on_torsion_of_matrix_compatibility b1 m) (matches_on_torsion_of_matrix_compatibility b1 m'') hD (symplectic_scaled_integral hγ hD hA).1
    (by rw [a2, ← GaloisActionOnDomainPoints.toR_intCast_eq_real, hA, GaloisActionOnDomainPoints.toR_smul, smul_mul_assoc, mul_smul_comm, (GaloisActionOnDomainPoints.periodComplexStructure_action routing_lower_bound hγ m.pure.src).2])
    (symplectic_scaled_integral hβ hD hB).1 (by simp only [← upperBlock_eq_toBlocks11]; exact hBlockSpec) (symplectic_scaled_integral hγ hD hA).2 (symplectic_scaled_integral hβ hD hB).2 (realCast_im_zero _) (realCast_im_zero _)
    (realCast_im_zero _) (isLinearApproach_const b) (isLinearApproach_const c) (hc.map _) sc a3 hRel16 hb' hc'
  obtain ⟨b', rfl⟩ := exists_rat_of_linearApproach_const p1
  obtain ⟨c', rfl⟩ := exists_rat_of_linearApproach_const p2
  have sc' : c'.IsSymm := rat_matrix_to_complex_injective sc
  obtain ⟨d1, d2, d3, hDecompSpec⟩ := symplectic_block_action_coordinates routing_lower_bound hHeightBound41 m.tgt hβ b' sc'
  exact ⟨_, (((hRouting4 g r).1 ℚ).1 _).2 ⟨β, hβ, b', c', sc', rfl⟩, sharedIntervalData_of_bounded m.action_entry_compatible m''.action_entry_compatible (block_of_blockRestrict (hPairSpec.congr fun K _ =>
      (blockRestrict_mul_sub_mul _ _ _ _).trans (by rw [blockRestrict_ratCast_lift, blockRestrict_ratCast_lift]; rfl))),
    eq_of_coords_eq3 hHeightBound41 m''.tgt d1 (e.trans d2.symm) (hb'.trans d3.symm) (hc'.trans hDecompSpec.symm)⟩
theorem transport_refl_of_symplectic (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hRouting4 : JacobiGroupLiftStatement) (hHeightBound41 : MixedCoordinateStatement) (b1 : hBOne) (γ : SubFamily (g + r)) (hγ : FixesLowVectors γ) (h4 : CongruentMod 4 (castBlock γ.1) 1)
    (hT : T ∈ siegelBlockMatrices g r) : GaloisThetaTransport2 (RingEquiv.refl ℂ) T (act2 γ.1 T) fun _ => γ.1 := by
  obtain ⟨gammaFactor, γ₀, -, -, e0, -⟩ := (hRouting4 g r).2.2.1 γ hγ
  obtain ⟨δ, hδ, b, c, hc, e⟩ := (((hRouting4 g r).1 ℚ).1 _).1 gammaFactor
  obtain rfl : intToRat γ₀.1 = δ := by rw [← (((hRouting4 g r).1 ℚ).2.2 δ hδ b c).1, ← e, e0]; rfl
  obtain ⟨a1, a2, a3, hRel16⟩ := symplectic_block_action_coordinates routing_lower_bound hHeightBound41 hT hδ b hc
  rw [← e, ← (routing_lower_bound _).1] at a1 a2 a3 hRel16
  obtain ⟨κ, hκ, h⟩ := GaloisActionOnDomainPoints.theta_transform_exists_scalar l1 routing_lower_bound γ₀ (τ := tau2 T) hT.2 (GaloisActionOnDomainPoints.ratIndicator_invariant_of_level_two l1 (N := 2) (Or.inl (e0 ▸ h4)))
  have q0 : ratMatrixToComplex (intToRat γ₀.1) = hMem8 γ₀.1 := ratCast_intCast_eq _
  have e1 : hMem8 (reindexedSubmatrix γ.1) = ValuationFieldModels (J (Fin g) ℤ) (hMem8 γ₀.1) (ratMatrixToComplex b) (ratMatrixToComplex c) := by
    rw [← q0, ← blockRestrict_ratCast_lift, ← e]; exact congrArg reindexedSubmatrix (ratCast_intCast_eq γ.1).symm
  refine transport_of_matchesOnTorsion l1 b1 hT a1 ⟨GaloisActionOnDomainPoints.transport_refl_of_theta_eq ?_ ⟨κ, hκ, fun y => ?_⟩, fun _ j => funext fun a => ?_⟩
  · have := congrArg reindexedSubmatrix (SymplecticGroup.mem_iff'.1 γ.2)
    rwa [blockRestrict_mul, blockRestrict_mul, blockRestrict_J] at this
  · rw [a2, a3, hRel16, e1, q0, ValuationFieldModels, GaloisActionOnDomainPoints.extendedTheta_affine_change standard_J_symplecticForm (by
      rw [← GaloisActionOnDomainPoints.intToComplex_transpose, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 γ₀.2]), ← (routing_lower_bound _).1, tripleNormLimit, tripleNormLimit, GaloisActionOnDomainPoints.translate_apply,
      GaloisActionOnDomainPoints.translate_apply, h]
    ring
  · refine Int.cast_injective (α := ℂ) ((congrFun (congrFun e1 _) a).trans ((congrFun (GaloisActionOnDomainPoints.blockMatrix_lastRowsFixed _ _ _ _ _ j) a).trans ?_))
    simp [Pi.single_apply]
theorem exists_pullback_transport (l1 : coefficientNorm2) (hHeightBound41 : MixedCoordinateStatement) (b1 : hBOne) (m : GaloisThetaTransport2 σ T T' u) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℤ) :
    ∃ u', GaloisThetaTransport2 σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, castBlock (u' N) = castBlock (u N) ∧ (u' N).submatrix (e3 g r' ∘ .inl) (e3 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (e3 g r ∘ .inl) (e3 g r ∘ .inr ∘ .inr) * D := by
  have X := matches_on_torsion_of_matrix_compatibility b1 m
  obtain ⟨κ, V⟩ := X.am.val
  obtain ⟨-, h, l⟩ := X.integralMatrixAction (theta_datum l1 m.pure.tgt) V
  have p : ∀ T ∈ siegelBlockMatrices g r, _ := fun T hT => (hHeightBound41 g r').2.1 (tau2 T) hT.2 (lowerUnit T * realMatrix (D.map Int.cast))
    ((local_rules (realMatrix (D.map Int.cast)))ᵀ * hSignSq T * local_rules (realMatrix (D.map Int.cast))) (by
      simp [IsSymm, ((hHeightBound41 g r).1 T hT).2.1.eq, Matrix.mul_assoc])
  obtain ⟨a1, a2, a3, hRel16, -⟩ := p T m.src
  obtain ⟨c1, c2, hBound56, slotLabels, -⟩ := p T' m.tgt
  obtain ⟨k, M⟩ := GaloisActionOnDomainPoints.exists_extended_transport h (theta_datum l1 m.pure.tgt) V.1 (fun N N' a b => by
      have x : GaloisActionOnDomainPoints.MatrixModEq N (topRightBlock (reindexedSubmatrix (u N))) (topRightBlock (reindexedSubmatrix (u N'))) := fun i j => X.am.action_entry_compatible N N' a b _ _
      have y : GaloisActionOnDomainPoints.MatrixModEq N (bottomRightBlock (reindexedSubmatrix (u N))) (bottomRightBlock (reindexedSubmatrix (u N'))) := fun i j => X.am.action_entry_compatible N N' a b _ _
      simp only [congruent_iff_map_eq, Matrix.map_mul, congruent_iff_map_eq.1 x, congruent_iff_map_eq.1 y, and_self])
    (fun N hN => by
      obtain ⟨-, -, -, -, x⟩ := X.block_form_decomposition standard_J_symplecticForm hN
      have := rel_conj_transpose x D
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, transpose_mul, transpose_transpose,
        Matrix.mul_assoc] using this) (l.pull D)
  refine ⟨_, transport_of_reindexed l1 b1 a1 c1 (by rw [CompatibilityData, a2, a3, hRel16, c2, hBound56, slotLabels, real_matrix_to_complex_mul, real_matrix_to_complex_mul, realCast_ratMatrix_eq, ratCast_intCast_eq]; exact M),
    fun N => ⟨by rw [upperBlock_eq_toBlocks11, upperBlock_eq_toBlocks11, blockRestrict_reindex]; rfl, ?_⟩⟩
  exact (congrArg topRightBlock (blockRestrict_reindex _)).trans rfl

end MixedShimura2.G
