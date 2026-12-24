/- Reading edition
Constructs factorizations and inverses for integer matrices, diagonal degree scalings, and
products of linear node factors. Combines them to show the torsion term vanishes for
multiplication by these products on generated subspaces.
-/

module

public import P.Zeta.C.CyclicBinomialJetConstraints
public import P.Zeta.P.ProjectorLeftInverseExistence
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities
public import P.Auxiliary.S.ScaledLeftInversesOfShiftMatrices
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.S.SubmoduleSystemMembershipBasics
public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.I.IntegerMatrixCastsAndSubspaceDegrees

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.TorsionVanishing

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

section SupportingResults

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]

theorem exists_factor_of_ker_le (K : Matrix m n ℚ) (T : Matrix p n ℚ)
    (h : ∀ x, K *ᵥ x = 0 → T *ᵥ x = 0) : ∃ H : Matrix p m ℚ, T = H * K := by
  have hle : LinearMap.ker (Matrix.toLin' K) ≤ LinearMap.ker (Matrix.toLin' T) := fun x hx => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    exact h x hx
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    ((LinearMap.ker (Matrix.toLin' K)).liftQ (Matrix.toLin' T) hle ∘ₗ
      (Matrix.toLin' K).quotKerEquivRange.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' ψ, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have hx := LinearMap.congr_fun hψ ⟨Matrix.toLin' K x, LinearMap.mem_range_self _ x⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at hx
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, hx, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply]

end SupportingResults

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem eval_ne_zero2 (v : Fin k) : F.nodePolyExceptEval v ≠ 0 := by
  unfold UniformNodeData.nodePolyExceptEval UniformNodeData.nodePolyExcept2
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (F.inj h).symm

theorem exists_left_inverse_adjointProjector : ∃ L : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (k * (2 * F.radius8))) ℚ,
    L * intMatrixCast ℚ F.nodeInterpolationMatrix = 1 := by
  choose Q hQ using fun v => ZetaTheory.Probabilistic.InterpolationInjectivity.exists_left_inverse_projector F v
  refine ⟨Matrix.of fun row r => ((F.nodePolyExceptEval row.2 : ℚ) ^ (2 * (2 * F.radius8)))⁻¹ * (Q row.2 row.1 r : ℚ), ?_⟩
  ext ⟨i, v⟩ ⟨j, w⟩
  have hd : ((F.nodePolyExceptEval v : ℚ) ^ (2 * (2 * F.radius8))) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr (eval_ne_zero2 F v))
  have h : ∑ r, (Q v i r : ℚ) * (F.nodeInterpolationMatrix r (j, w) : ℚ) =
      (F.nodePolyExceptEval v : ℚ) ^ (2 * (2 * F.radius8)) * (if (j, w) = (i, v) then 1 else 0) := by
    have e1 : ∑ r, (Q v i r : ℚ) * (F.nodeInterpolationMatrix r (j, w) : ℚ) = (((Q v * F.nodeInterpolationMatrix) i (j, w) : ℤ) : ℚ) := by
      rw [Matrix.mul_apply]
      push_cast
      rfl
    rw [e1, hQ v]
    simp only [Matrix.smul_apply, selectionMatrix, smul_eq_mul]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [intMatrixCast, Matrix.map_apply, Matrix.of_apply]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  by_cases hPairEq5 : (j, w) = (i, v)
  · rw [if_pos hPairEq5, if_pos hPairEq5.symm]
  · rw [if_neg hPairEq5, if_neg fun h' => hPairEq5 h'.symm]

def degreeScaling (a : ℕ) : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (2 * F.radius8) × Fin k) ℚ :=
  diagonal fun rowIndex => (a : ℚ) ^ ((2 * F.radius8 - rowIndex.1 : ℕ) : ℤ)

theorem extendedDegree_mul_scaling {a : ℕ} (ha : 1 ≤ a) : F.extendedDegree a * degreeScaling F a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [UniformNodeData.extendedDegree, degreeScaling, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext rowIndex
  rw [← zpow_add₀ ha', neg_add_cancel, zpow_zero]

theorem scaling_mul_extendedDegree {a : ℕ} (ha : 1 ≤ a) : degreeScaling F a * F.extendedDegree a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [UniformNodeData.extendedDegree, degreeScaling, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext rowIndex
  rw [← zpow_add₀ ha', add_neg_cancel, zpow_zero]

theorem map_diagonal_le (w : Fin (2 * F.radius8) × Fin k → ℚ) :
    (F.S.map (diagonal w) : A.M.Sub (Fin (2 * F.radius8) × Fin k)) ≤ F.S := by
  rw [SubmoduleModel.Sub.le_iff_mem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.mp hy
  rw [UniformNodeData.S, SubmoduleModel.Sub.mem_pi2] at hx ⊢
  intro v
  have hxv := hx v
  unfold jetStepSpace at hxv ⊢
  rw [LocalModels.mem_sigmaTensor_iff] at hxv ⊢
  intro j
  have e : (fun _ : Unit => act2 A.M.W (diagonal w) x (j, v)) = w (j, v) • (fun _ : Unit => x (j, v)) := by
    funext _
    simp [arithmeticAction_apply, diagonal_apply]
  exact e ▸ Submodule.smul_mem _ _ (hxv j)

theorem map_extendedDegree_eq {a : ℕ} (ha : 1 ≤ a) : (F.S.map (F.extendedDegree a) : A.M.Sub (Fin (2 * F.radius8) × Fin k)) = F.S := by
  refine le_antisymm (map_diagonal_le F _) ?_
  calc F.S = (F.S.map (degreeScaling F a)).map (F.extendedDegree a) := by
        rw [SubmoduleModel.Sub.map_map2, extendedDegree_mul_scaling F ha, SubmoduleModel.Sub.map_one2]
    _ ≤ F.S.map (F.extendedDegree a) := SubmoduleModel.Sub.map_mono2 _ (map_diagonal_le F _)

theorem exists_two_sided_inverse {a : ℕ} (ha : 1 ≤ a) :
    ∃ coeffMatrix7 : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (k * (2 * F.radius8))) ℚ,
      coeffMatrix7 * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = 1 ∧ (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) * coeffMatrix7 = 1 := by
  obtain ⟨L, hL⟩ := exists_left_inverse_adjointProjector F
  have h1 : (degreeScaling F a * L) * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, scaling_mul_extendedDegree F ha]
  refine ⟨degreeScaling F a * L, h1, ?_⟩
  exact (Matrix.mul_eq_one_comm_of_equiv
    ((finCongr (Nat.mul_comm k (2 * F.radius8))).trans finProdFinEquiv.symm).symm).mp h1

theorem generated_node_submodule : A.Generated F.S := by
  unfold UniformNodeData.S
  exact generated_stack fun v => by unfold jetStepSpace; exact generated_sigma_tensor2 fun i => (F.E.fin v).2 _

def linearFactor4 (a : ℕ) (c : Fin k) (m : ℕ) : ℤ[X] :=
  C (a : ℤ) * Polynomial.X - C ((a : ℤ) * F.node (F.cyclicNodeIndex c m) + 1)

theorem linearFactor_eq (a : ℕ) (c : Fin k) (m : ℕ) :
    linearFactor4 F a c m = C (a : ℤ) * Polynomial.X + C (-((a : ℤ) * F.node (F.cyclicNodeIndex c m) + 1)) := by
  rw [linearFactor4, C_neg, sub_eq_add_neg]

theorem node_factor_eq_linear (a : ℕ) (c : Fin k) (m : ℕ) :
    F.shiftedNodeLinearPoly a c m = C (a : ℚ) * Polynomial.X + C (-((a : ℚ) * F.node (F.cyclicNodeIndex c m) + 1)) := by
  rw [UniformNodeData.shiftedNodeLinearPoly, C_neg, sub_eq_add_neg]

theorem cast_multMatrix_prod_linearFactor (a : ℕ) (c : Fin k) (n e e' : ℕ) :
    intMatrixCast ℚ (multMatrix (∏ m ∈ Finset.range n, linearFactor4 F a c m) e e') =
      multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) e e' := by
  rw [show intMatrixCast ℚ (multMatrix (∏ m ∈ Finset.range n, linearFactor4 F a c m) e e') =
      (multMatrix (∏ m ∈ Finset.range n, linearFactor4 F a c m) e e').map (Int.castRingHom ℚ) from rfl,
    map_multMatrix, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [linearFactor4, UniformNodeData.shiftedNodeLinearPoly]

theorem multMatrix_mul_multMatrix2 (p' p : ℤ[X]) {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    multMatrix p' e' e'' * multMatrix p e e' = multMatrix (p' * p) e e'' := by
  apply MatrixAndDegreeTheory.intMatrixCast_injective
  rw [MatrixAndDegreeTheory.intMatrixCast_mul]
  change (multMatrix p' e' e'').map (Int.castRingHom ℚ) * (multMatrix p e e').map (Int.castRingHom ℚ) =
    (multMatrix (p' * p) e e'').map (Int.castRingHom ℚ)
  rw [map_multMatrix, map_multMatrix, map_multMatrix, Polynomial.map_mul]
  have := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ) (p := p)
  exact Truncation.mulMatrix_mul_mulMatrix _ (by omega) e''

theorem exists_left_inverse_multMatrix_prod {a : ℕ} (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n → ∃ s : Matrix (Fin e) (Fin e') ℤ,
      s * multMatrix (∏ m ∈ Finset.range n, linearFactor4 F a c m) e e' = 1 := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    refine ⟨1, ?_⟩
    rw [Matrix.one_mul, Finset.prod_range_zero]
    ext i j
    simp [multMatrix, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff]
  | succ n ih =>
    intro e e' he
    obtain ⟨s, hs⟩ := ih (e + 1) e' (by omega)
    have hcop : IsCoprime (a : ℤ) (-((a : ℤ) * F.node (F.cyclicNodeIndex c n) + 1)) :=
      IsCoprime.neg_right ⟨-F.node (F.cyclicNodeIndex c n), 1, by ring⟩
    obtain ⟨s', hs'⟩ := exists_leftInverse_shiftMatrix hcop e
    refine ⟨s' * s, ?_⟩
    have hIndexWeightEq : (linearFactor4 F a c n).natDegree + e ≤ e + 1 := by
      rw [linearFactor_eq]
      have := natDegree_linear_le (a := (a : ℤ)) (b := -((a : ℤ) * F.node (F.cyclicNodeIndex c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← multMatrix_mul_multMatrix2 _ _ hIndexWeightEq e', ← Matrix.mul_assoc,
      Matrix.mul_assoc s', hs, Matrix.mul_one, linearFactor_eq, ← shiftMatrix_eq_multMatrix, hs']

theorem isAdapted_scaled_node {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) {s : ℚ} (hs : s ≠ 0) :
    F.E.IsAdapted (s * ((a : ℚ) * F.node w + 1), s * a) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp only [Prod.snd_zero] at h2
    exact mul_ne_zero hs (by exact_mod_cast (show a ≠ 0 by omega)) h2
  · have hg : F.E.g v = intMatrixCast ℚ (shear6 (F.node v)) := by rw [F.E.cast, F.mappedLift_eq]
    have hTopLeftEqOne : intMatrixCast ℚ (shear6 (F.node v)) 0 0 = 1 := by simp [shear6, intMatrixCast]
    have hTopRightEqNegNode : intMatrixCast ℚ (shear6 (F.node v)) 0 1 = -(F.node v : ℚ) := by simp [shear6, intMatrixCast]
    intro h
    simp only [LocalModels.Data2.ratio_scalar_descends, hg, hTopLeftEqOne, hTopRightEqNegNode] at h
    apply (Int.cast_ne_zero (α := ℚ)).mpr (hu w v)
    apply mul_left_cancel₀ hs
    push_cast [UniformNodeData.u]
    linear_combination h

theorem comap_product_sections_eq {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n →
      (F.E.sectionSubmodule e').comap2 (multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) e e') = F.E.sectionSubmodule e := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    rw [Finset.prod_range_zero, Truncation.mulMatrix_one, SubmoduleModel.Sub.comap_one]
  | succ n ih =>
    intro e e' he
    have hIndexWeightEq : (F.shiftedNodeLinearPoly a c n).natDegree + e ≤ e + 1 := by
      rw [node_factor_eq_linear]
      have := natDegree_linear_le (a := (a : ℚ)) (b := -((a : ℚ) * F.node (F.cyclicNodeIndex c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← Truncation.mulMatrix_mul_mulMatrix _ hIndexWeightEq e', ← SubmoduleModel.Sub.comap_comap2,
      ih (e + 1) e' (by omega), node_factor_eq_linear, ← shiftMatrix_eq_multMatrix]
    have h : F.E.IsAdapted (-((a : ℚ) * F.node (F.cyclicNodeIndex c n) + 1), -(a : ℚ)) := by
      simpa [neg_one_mul] using isAdapted_scaled_node F ha hu (F.cyclicNodeIndex c n) (s := -1) (by norm_num)
    exact F.E.sections_comap_linear h e

variable (d : DegreeTheory A)

theorem tor_smul_of_ne_zero {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} (hS : A.Generated S)
    (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    tor d S (q • t) = tor d S t + FiniteRankModel.size2 (M := A.M) (S.map t : A.M.Sub κ) * Real.log |(q : ℝ)| := by
  unfold tor
  rw [d.rationalVolume_smul hS t hq, SubmoduleModel.Sub.map_smul_of_isUnit (IsUnit.mk0 q hq),
    SubmoduleModel.Sub.comap_smul_of_isUnit (IsUnit.mk0 q hq)]
  ring

theorem tor_bot {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    tor d (⊥ : A.M.Sub ι) t = 0 := by
  unfold tor
  rw [d.rationalVolume_eq_zero_of_map_bot generated_bot (SubmoduleModel.Sub.map_bot2 t), bot_inf_eq, SubmoduleModel.Sub.map_bot2, d.deg_bot, d.deg_bot]
  ring

theorem tor_multMatrix_prod_eq_zero {a : ℕ} (c : Fin k) (n e e' : ℕ) (he : e' = e + n) {X : A.M.Sub (Fin e)}
    (hX : A.Generated X) : tor d X (multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) e e') = 0 := by
  obtain ⟨s, hs⟩ := exists_left_inverse_multMatrix_prod F (a := a) c n e e' he
  rw [← cast_multMatrix_prod_linearFactor, tor_intMatrixCast_eq_tau d hX]
  refine (tau_eq_zero_of_left_inverse hX _ s ?_).1
  rw [hs, sub_self, MatrixAndDegreeTheory.intMatrixCast_zero, SubmoduleModel.Sub.comap_zero2]
  exact le_top

end ZetaTheory.Probabilistic.TorsionVanishing
