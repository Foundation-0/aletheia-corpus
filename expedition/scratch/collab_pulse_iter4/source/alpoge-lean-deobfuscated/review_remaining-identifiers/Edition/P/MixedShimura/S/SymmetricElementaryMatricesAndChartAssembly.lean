/- Reading edition
Defines the symmetric elementary matrix with ones at positions (a,n) and (n,a), proves its
symmetry, and assembles a chart-level implication from arithmetic and Lie-theoretic
inputs.
-/

import P.MixedShimura.S.SymmetrizationOfUpperTriangular
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def invariantSubring {G : ℕ} (a n : Fin G) : CoordinateFamily G := single a n 1 + single n a 1
theorem symmetricUnit_isSymm {G : ℕ} (a n : Fin G) : (invariantSubring a n).IsSymm := by
  rw [invariantSubring, IsSymm, transpose_add, transpose_single, transpose_single, add_comm]

theorem level2 {M L : ℕ} (hL : 0 < L) (h : M ∣ L) : ∃ ι : LayeredIndex g M → LayeredIndex g L, ∀ (T : CoordinateFamily (g + r)) o c,
    co M T (o, c) = co L T (o, ι c) := by
  obtain ⟨q, rfl⟩ := h
  have hq : 0 < q := Nat.pos_of_mul_pos_left hL
  have e : ∀ a : ℕ, ((a * q : ℕ) : ℚ) / (M * q : ℕ) = (a : ℚ) / M := fun a => by
    push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hq.ne')
  exact ⟨fun c i => ⟨c i * q, Nat.mul_lt_mul_of_pos_right (c i).2 hq⟩, fun T o c => by simp only [co, e]⟩

theorem exists_induced_action_of_fixes_low_vectors (hHeight23 : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) {γ : SubFamily (g + r)} (hγ : FixesLowVectors γ) : ∃ γ₀ : SubFamily g, γ₀.1 = castBlock γ.1 ∧
    ∀ T ∈ siegelBlockMatrices g r, tau2 (act2 γ.1 T) = act2 γ₀.1 (tau2 T) ∧ act2 γ₀.1 (tau2 T) ∈ siegelProof g ∧ (den γ.1 T).det ≠ 0 ∧
      (den γ₀.1 (tau2 T)).det ≠ 0 ∧ (∀ i a, den γ.1 T (Fin.natAdd g i) a = (1 : CoordinateFamily (g + r)) (Fin.natAdd g i) a) ∧
      ∀ a b, den γ.1 T (Fin.castAdd r a) (Fin.castAdd r b) = den γ₀.1 (tau2 T) a b := by
  obtain ⟨hGammaRat, γ₀, -, -, hGammaRel, -⟩ := (rho_inv_mul_rho g r).2.2.1 γ hγ
  obtain ⟨hRatCharacterization, -, hRatSpec⟩ := (rho_inv_mul_rho g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (hRatCharacterization _).1 hGammaRat
  have h5 : γ' = intToRat γ₀.1 := by rw [← (hRatSpec γ' h1 b c).1, ← h3, hGammaRel]; rfl
  subst h5
  have row : ∀ i x, γ.1 (.inr (Fin.natAdd g i)) x = (1 : MatrixFamily (g + r) ℤ) (.inr (Fin.natAdd g i)) x := fun i x => by
    obtain ⟨x, rfl⟩ := (e3 g r).surjective x
    have h4 := congrFun (congrFun h3 (e3 g r (.inr (.inr i)))) (e3 g r x)
    change γ.1 (e3 g r (.inr (.inr i))) _ = (1 : MatrixFamily (g + r) ℤ) (e3 g r (.inr (.inr i))) _
    apply Int.cast_injective (α := ℚ)
    refine h4.trans ?_
    simp only [jacobiBlockMatrix, matrixBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rcases x with x | x | x <;> simp [Matrix.one_apply]
  have col : ∀ a j, γ.1 (.inr a) (.inl (Fin.natAdd g j)) = 0 := fun a j => by
    simpa [low] using congrFun (hγ j) (.inr a)
  refine ⟨γ₀, hGammaRel, fun T hm => ?_⟩
  have hτ : tau2 T ∈ siegelProof g := hm.2
  have d := (((hHeight23 g).2.1 γ₀).2 _ hτ).1
  refine ⟨?_, ?_, by rwa [(base_ad_cube_mul_vec g r).2.2.1 γ hγ, ← hGammaRel], d, fun i a => ?_, fun a b => ?_⟩
  · obtain ⟨a1, a2, -⟩ := (base_ad_cube_mul_vec g r).1 T hm
    rw [(hHeight23 g).1]
    conv_lhs => rw [(hHeight23 _).1, h3, ← a1, ((base_ad_cube_mul_vec g r).2.1 _ hτ _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [tau2, point2]
  · rw [(hHeight23 g).1]
    exact (((hHeight23 g).2.2.2 _ h1).2 _ hτ).1
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, row, Matrix.one_apply]
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, col, hGammaRel, castBlock, tau2]

theorem chart_level_assembly : GradientMatrixImplication := by
  intro hHeight23 rho_inv_mul_rho base_ad_cube_mul_vec hSum hKeyAux hScaledBound hActivityWeight hEntrywise hLevelProperties g r M L c 𝒯 good hM h2 hL c₀ y k
  have B := hActivityWeight g r L c 𝒯 good
  obtain ⟨op, -, 𝓗, hH, -, -, hOperatorSpec, -⟩ := hEntrywise g r
  obtain ⟨ι, hι⟩ := level2 (g := g) (r := r) good.grading_rep.1 ((dvd_pow_self M two_ne_zero).trans hL)
  have nu : ∀ T ∈ siegelBlockMatrices g r, co M T (none, c₀) = thetaConstantAtLevel M (tau2 T) c₀ :=
    fun T hT => (((hScaledBound g r).1 T hT).2.2.2 M (none, c₀)).2
  have hLocalFormula : ∀ v ∈ HasEqualityFactorization g r, thetaConstantAtLevel M (tau2 (sym v)) c₀ ≠ 0 → ∀ κ,
      DifferentiableAt ℂ (fun x => F.embed2 (co M) (none, c₀) (sym x) κ) v := fun v hWitness h0 κ =>
    (AnalyticAt.div (g := fun v => co M (sym v) (none, c₀)) (((hH _).1 (hOperatorSpec M κ)).1 v hWitness)
      (((hH _).1 (hOperatorSpec M (none, c₀))).1 v hWitness) ((nu _ hWitness).trans_ne h0)).differentiableAt
  have st : ∀ γ ∈ degree_closure_realization g r L, ∀ v ∈ HasEqualityFactorization g r, sym (act5 γ v) = act2 γ.1 (sym v) ∧ act5 γ v ∈ HasEqualityFactorization g r ∧
      ∃ s : ℂ, s ≠ 0 ∧ co L (act2 γ.1 (sym v)) = s • co L (sym v) ∧
        ∀ κ, co M (sym (act5 γ v)) κ = s * co M (sym v) κ := fun γ hγ v hWitness => by
    obtain ⟨p1, p2⟩ := (B.mem γ).1 hγ
    obtain ⟨γ₀, -, h⟩ := exists_induced_action_of_fixes_low_vectors hHeight23 rho_inv_mul_rho base_ad_cube_mul_vec p1
    obtain ⟨a1, a2, a3, -⟩ := h _ hWitness
    have e := ((hSum _ v).2 γ a3).2.1
    obtain ⟨s, s0, s1⟩ := p2 _ hWitness
    refine ⟨e, ⟨sym_is_symm _, ?_⟩, s, s0, s1, fun κ => ?_⟩
    · change tau2 _ ∈ _
      rwa [e, a1]
    · rw [e, ← Prod.mk.eta (p := κ), hι, hι, s1]; rfl
  refine ⟨fun γ hγ => ?_, fun v hWitness h0 hk hw => ?_, ?_⟩
  · obtain ⟨γ₀, q, h⟩ := exists_induced_action_of_fixes_low_vectors hHeight23 rho_inv_mul_rho base_ad_cube_mul_vec ((B.mem γ).1 hγ).1
    obtain ⟨ε, e1, e2, e3⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ CongruentMod (2 * M ^ 2) γ₀.1 (ε • 1) ∧ (0 < r → ε = 1) := by
      have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ (2 * L : ℕ) := Int.natCast_dvd_natCast.2 (mul_dvd_mul_left 2 hL)
      rcases (B.hLiftCongr γ hγ).1 with h1 | ⟨h0, h1⟩
      · exact ⟨1, .inl rfl, fun i j => d.trans (by rw [q, one_smul]; exact h1 i j), fun _ => rfl⟩
      · exact ⟨-1, .inr rfl, fun i j => d.trans (by rw [q, neg_one_smul]; exact h1 i j), fun h => absurd h0 h.ne'⟩
    refine ⟨ε, by rcases e1 with rfl | rfl <;> simp, fun v hWitness h0 => ?_⟩
    obtain ⟨a1, -, a3, hConj11, hShiftEq11, hVSpec⟩ := h _ hWitness
    obtain ⟨s1, s2, s, s0, -, hEq60⟩ := st γ hγ v hWitness
    have n0 : thetaConstantAtLevel M (tau2 (sym (act5 γ v))) c₀ ≠ 0 := by
      rw [← nu _ s2, hEq60, nu _ hWitness]; exact mul_ne_zero s0 h0
    ext a b
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    induction b using Fin.addCases with
    | left b =>
      induction a using Fin.addCases with
      | left a =>
        have t1 : sym (upperTriangularCoords (tau2 (sym v))) = tau2 (sym v) := sym_upper_triangular_coords hWitness.2.1
        have t2 := congrFun ((hLevelProperties g M hM h2).2 γ₀ ε e1 e2 (upperTriangularCoords (tau2 (sym v))) (by
          change sym _ ∈ siegelProof g
          rw [t1]; exact hWitness.2) c₀ (y b)) a
        rw [((hSum _ _).2 γ₀ (by rwa [t1])).2.1, t1, ← a1, ← s1] at t2
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at t2
        simp only [mappedPoly, of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero, hVSpec, ← mul_div_assoc, ← Finset.sum_div]
        rw [div_eq_div_iff n0 h0]
        linear_combination t2
      | right a =>
        simp only [hShiftEq11]
        rw [← Matrix.mul_apply, Matrix.one_mul]
        simp only [mappedPoly, of_apply, Fin.addCases_left, Fin.addCases_right, mul_zero]
    | right i =>
      simp only [mappedPoly, of_apply, Fin.addCases_right, e3 i.pos, Int.cast_one, one_mul]
      generalize ((some ⟨(i, i), le_rfl⟩, k i) : PreservesUpper g r M) = κ
      have t1 : (fun x => F.embed2 (co M) (none, c₀) (sym x) κ) =ᶠ[𝓝 v]
          (fun x => F.embed2 (co M) (none, c₀) (sym x) κ) ∘ act5 γ :=
        (op.eventually_mem hWitness).mono fun x hx => by
          obtain ⟨-, -, s, s0, -, hEq60⟩ := st γ hγ x hx
          simp only [Function.comp_apply, F.embed2, hEq60, mul_div_mul_left _ _ s0]
      have t2 : ∑ x, den γ.1 (sym v) a x • upperTriangularCoords (invariantSubring x (Fin.natAdd g i)) =
          upperTriangularCoords ((den γ.1 (sym v))ᵀ * invariantSubring a (Fin.natAdd g i) * den γ.1 (sym v)) := by
        generalize den γ.1 (sym v) = j at hShiftEq11
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, upperTriangularCoords, invariantSubring, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
          vecMulVec_apply]
        simp [hShiftEq11, Pi.single_apply, Matrix.one_apply, eq_comm]
      have hKeyAtV := hKeyAux _ γ v (upperTriangularCoords ((den γ.1 (sym v))ᵀ * invariantSubring a (Fin.natAdd g i) * den γ.1 (sym v))) a3
      have u := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 a3)
      have u' : IsUnit (den γ.1 (sym v))ᵀ := by rwa [Matrix.isUnit_transpose]
      rw [sym_upper_triangular_coords (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (symmetricUnit_isSymm _ _).eq,
        Matrix.mul_assoc]), u.mul_left_inj, u'.mul_right_inj] at hKeyAtV
      have hFDerivEq := congrArg (fderiv ℂ (fun x => F.embed2 (co M) (none, c₀) (sym x) κ) v) t2
      simp only [map_sum, map_smul, smul_eq_mul] at hFDerivEq
      refine Eq.trans ?_ hFDerivEq.symm
      rw [t1.fderiv_eq, fderiv_comp v (hLocalFormula _ s2 n0 κ) ((hSum _ v).2 γ a3).1.differentiableAt,
        ContinuousLinearMap.comp_apply, ← upper_triangular_coords_sym (fderiv ℂ (act5 γ) v _), hKeyAtV]
      rfl
  · have t1 : ∀ i' i : Fin r, mappedPoly M c₀ y k v (Fin.natAdd g i') (Fin.natAdd g i) =
        F.embed2 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I * (invariantSubring i' i i i / 2)) := by
      intro i' i
      have e : ∀ t : ℂ, F.embed2 (co M) (none, c₀) (sym (v + t • upperTriangularCoords (invariantSubring (Fin.natAdd g i') (Fin.natAdd g i))))
          (some ⟨(i, i), le_rfl⟩, k i) = F.embed2 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) *
            exp (2 * Real.pi * I * (invariantSubring i' i i i / 2) * t) := fun t => by
        obtain ⟨-, a2, -, hConj11⟩ := (base_ad_cube_mul_vec g r).1 _ hWitness
        have hShiftEq11 : t • invariantSubring (Fin.natAdd g i') (Fin.natAdd g i) = idempotent_combination_mul g (t • invariantSubring i' i) := by
          have ne : ∀ (j : Fin r) (p : Fin g), Fin.natAdd g j ≠ Fin.castAdd r p := fun j p e =>
            Sum.inr_ne_inl (finSumFinEquiv.injective (a₁ := .inr j) (a₂ := .inl p) e)
          ext p q
          induction p using Fin.addCases <;> induction q using Fin.addCases <;>
            simp [idempotent_combination_mul, invariantSubring, Matrix.single_apply, ne, mul_add]
        obtain ⟨c1, c2, hCoordLeft, hCoordRight, -⟩ := (base_ad_cube_mul_vec g r).2.1 (tau2 (sym v)) hWitness.2 (lowerUnit (sym v)) _ (a2.add ((symmetricUnit_isSymm i' i).smul t))
        have hDiagonalSingle : (fun j => (pairIndicator (some ⟨(i, i), le_rfl⟩) j : ℂ)) = Pi.single i 1 := funext fun j => by
          simp [pairIndicator, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        rw [sym_add_smul3, sym_upper_triangular_coords (symmetricUnit_isSymm _ _), hShiftEq11, hConj11, F.embed2, F.embed2, nu _ c1, nu _ hWitness, (((hScaledBound g r).1 _ c1).2.2.2 M _).1,
          (((hScaledBound g r).1 _ hWitness).2.2.2 M _).1, c2, hCoordLeft, hCoordRight, hDiagonalSingle, ex, ex, div_mul_eq_mul_div _ (thetaConstantAtLevel M _ _), mul_assoc (eval2 _ _ _ _),
          ← exp_add]
        congr 3
        simp
        ring
      have d1 := (hLocalFormula v hWitness h0 (some ⟨(i, i), le_rfl⟩, k i)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        (((hasDerivAt_id (0 : ℂ)).smul_const (upperTriangularCoords (invariantSubring (Fin.natAdd g i') (Fin.natAdd g i)))).const_add v) (by simp)
      have d2 := ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * I * (invariantSubring i' i i i / 2))).cexp).const_mul
        (F.embed2 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i))).congr_of_eventuallyEq (.of_forall e)
      have d3 := d1.unique d2
      simp only [one_smul, id, mul_zero, exp_zero, mul_one, one_mul] at d3
      simp only [mappedPoly, of_apply, Fin.addCases_right]
      exact d3
    have t2 : (mappedPoly M c₀ y k v).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks
        ((thetaConstantAtLevel M (tau2 (sym v)) c₀)⁻¹ • of fun j a => thetaGradient (tau2 (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j)
        ((mappedPoly M c₀ y k v).submatrix (Fin.castAdd r) (Fin.natAdd g)) 0
        (diagonal fun i => F.embed2 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I)) := by
      ext (a | a) (b | b)
      · simp [mappedPoly, div_eq_inv_mul]
      · rfl
      · simp [mappedPoly]
      · refine (t1 a b).trans ?_
        by_cases e : a = b
        · simp [e, invariantSubring]
        · simp [e, invariantSubring]
    rw [← det_submatrix_equiv_self finSumFinEquiv, t2, det_fromBlocks_zero₂₁, det_smul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hw) (Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (div_ne_zero (hk i) (by rwa [nu _ hWitness])) two_pi_I_ne_zero)
  · obtain ⟨e, e0, he⟩ := B.mono
    have n0 : 0 < e * Fintype.card (Equiv.Perm (LayeredIndex g L)) := Nat.mul_pos e0 Fintype.card_pos
    refine ⟨_, n0, fun γ hγ v hWitness => ?_⟩
    obtain ⟨π, ζ, hPi, -, hLocalScalar⟩ := he γ ((B.mem γ).1 hγ).1
    obtain ⟨s₀, hScalar, hScalarSpec⟩ := hLocalScalar _ hWitness
    obtain ⟨-, s2, s, -, s1, hEq60⟩ := st γ hγ v hWitness
    have it : ∀ (j : ℕ) c, (s ^ e) ^ j * co L (sym v) (none, ((show Equiv.Perm (LayeredIndex g L) from π none) ^ j) c) ^ e =
        (s₀ ^ e) ^ j * co L (sym v) (none, c) ^ e := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro c
        have h1 := congrArg (· ^ e) (hScalarSpec (none, c))
        simp only [s1, Pi.smul_apply, smul_eq_mul, mul_pow, hPi, mul_one] at h1
        rw [pow_succ' (s ^ e), pow_succ (show Equiv.Perm (LayeredIndex g L) from π none), Equiv.Perm.mul_apply, mul_assoc, ih,
          mul_left_comm, h1, pow_succ, mul_assoc]
    have h1 := it (Fintype.card (Equiv.Perm (LayeredIndex g L))) (ι c₀)
    rw [pow_card_eq_one, Equiv.Perm.one_apply, ← hι] at h1
    rw [← nu _ s2, ← nu _ hWitness, hEq60, mul_pow]
    by_cases h0 : co M (sym v) (none, c₀) = 0
    · rw [h0, zero_pow (by omega), mul_zero, mul_zero]
    rw [pow_mul' s, pow_mul s, mul_right_cancel₀ (pow_ne_zero e h0) h1, pow_mul (det _), ← hScalar, pow_mul' s₀,
      pow_right_comm]

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
