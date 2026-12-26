/- Reading edition
Shows that lifting a symmetric matrix together with a packed vector gives a low-fixing
symplectic element, and computes its conjugation action on block Lie elements and on
period matrices.
-/

import P.MixedShimura.B.BlockDiagonalScalarExtension

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open ThetaMatrixArithmetic (logDeriv2 normSq2 augmentedCoords ArithmeticCompatibleForms Std IntLatticeEnd)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem span_bot_eq_partner (m1 : LieBlockAlgebraStatement) (T : CoordinateFamily (g + r)) : specialHull ⊥ T = MixedShimura2.partner T := sup_eq_left.2 fun A hA => by
  obtain ⟨_, rfl, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
  have := ((m1 g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simp only [one_smul, add_zero, mul_zero, add_eq_left] at this
  exact this ▸ zero_mem _

theorem lift_isLowFixingSymplectic (rho_inv_mul_rho : JacobiGroupLiftStatement) (v : MixedShimura2.IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (h : s.IsSymm) : IsLowFixingSymplectic (jacobiBlockMatrix 1 v s) :=
  (((rho_inv_mul_rho g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, h, rfl⟩

theorem conj_lift_block_formula (rho_inv_mul_rho : JacobiGroupLiftStatement) (v : MixedShimura2.IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (h : s.IsSymm) (t : ℚ) {a} (w S) (ha : IsInfinitesimallySymplectic a) :
    jacobiBlockMatrix 1 v s * toSubmodule2 t a w S * (jacobiBlockMatrix 1 v s)⁻¹ = toSubmodule2 t a (w - a * v + t • v) (S + scaledBoxBudget v w - (2 : ℚ)⁻¹ • scaledBoxBudget v (a * v) + (2 * t) • s) := by
  rw [(((rho_inv_mul_rho g r).1 ℚ).2.2 1 (one_mem _) v s).2.2 t a w S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (lift_isLowFixingSymplectic rho_inv_mul_rho v h).1)]
  simp

theorem translate_components (base_ad_cube_mul_vec : MixedCoordinateStatement) (routing_lower_bound : GramDeterminantBounds) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) (v : MixedShimura2.IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (hs : s.IsSymm)
    (hT : rationalSymplecticAction (jacobiBlockMatrix 1 v s) T ∈ siegelBlockMatrices g r) : tau2 (rationalSymplecticAction (jacobiBlockMatrix 1 v s) T) = tau2 T ∧ lowerUnit (rationalSymplecticAction (jacobiBlockMatrix 1 v s) T) = lowerUnit T + realMatrix v ∧
      hSignSq (rationalSymplecticAction (jacobiBlockMatrix 1 v s) T) = shiftedCentralBlock T v + local_rules (realMatrix s) := by
  obtain ⟨a1, a2, -⟩ := (base_ad_cube_mul_vec g r).1 T h
  have e := ((base_ad_cube_mul_vec g r).2.1 (tau2 T) h.2 (lowerUnit T) _ a2).2.2.2.2 1 (one_mem _) v s hs
  rw [show point2 _ (lowerUnit T) (hSignSq T) = T from a1, ((routing_lower_bound g).2.2.1 _).1, show toR (1 : MatrixFamily g ℚ) = 1 from map_one ThetaMatrixArithmetic.ratMatrixToRealHom,
    Matrix.one_mul, show hSignSq T + local_rules _ = shiftedCentralBlock T v + local_rules (realMatrix s) by
      rw [shiftedCentralBlock, add_assoc, add_comm (realMatrix s)]
      exact congrArg _ (Matrix.map_add _ ofReal_add _ _)] at e
  have := (base_ad_cube_mul_vec g r).2.1 (tau2 T) h.2 (lowerUnit T + realMatrix v) (shiftedCentralBlock T v + local_rules (realMatrix s)) ((a2.add (IsSymm.map (IsSymm.smul (by
    simp [IsSymm, scaledBoxBudget, Matrix.mul_assoc, sub_eq_neg_add, add_comm]) _) _)).add ((hs.map _).map _))
  rw [e]
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem relationSpaceConjugacy_of_ext (x : Ext) : RelationSpaceConjugacy := by
  obtain ⟨f, -, -, ⟨m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hExtra, hMPart, hMExtra, hLast⟩, -⟩ := x
  intro g r T hT v₀ U s₀ L mU hUL
  have hGridStable : ∀ T ∈ siegelBlockMatrices g r, ∀ v s, s.IsSymm → rationalSymplecticAction (jacobiBlockMatrix 1 v s) T ∈ siegelBlockMatrices g r ∧
      HasBoundedDuplicationModel (jacobiBlockMatrix 1 v s) (MixedShimura2.partner T) (MixedShimura2.partner (rationalSymplecticAction (jacobiBlockMatrix 1 v s) T)) := fun T h v s hs =>
    ⟨((hExtra g r T h).2.2.2 _ (lift_isLowFixingSymplectic rho_inv_mul_rho v hs)).1, by simpa only [span_bot_eq_partner m1] using (hMExtra g r _ (lift_isLowFixingSymplectic rho_inv_mul_rho v hs)).2.2.1 ⊥ T h⟩
  obtain ⟨h0, c0⟩ := hGridStable T hT v₀ s₀ hUL.1
  obtain ⟨e1, e2, hEStep⟩ := translate_components base_ad_cube_mul_vec f.hL2 hT v₀ hUL.1 h0
  generalize rationalSymplecticAction (jacobiBlockMatrix 1 v₀ s₀) T = T₀ at h0 c0 e1 e2 hEStep
  have am := ((f.existsSubspace g).2.2.2.2 (tau2 T) hT.2).1
  have hPartner : IsSplitGadget (Siegel2.partner (tau2 T)) U L := ⟨am.2.1, hUL.2.1, mU.1, hUL.2.2.1⟩
  refine le_antisymm (((hMPart g r).2.2 T₀ h0).2.1 _ ((((hLast g r T₀ h0).2.1 _ _ _ hPartner).1.2
    ⟨e1 ▸ am, e2 ▸ mU.2.1, hEStep ▸ hUL.2.2.2.1⟩).2.2)) ?_ ▸ c0
  obtain ⟨v₁, s₁, hWMem, hw⟩ := (hLast g r T₀ h0).1
  obtain ⟨h1, c1⟩ := hGridStable T₀ h0 v₁ s₁ hWMem
  obtain ⟨d1, d2, d3⟩ := translate_components base_ad_cube_mul_vec f.hL2 h0 v₁ hWMem h1
  generalize rationalSymplecticAction (jacobiBlockMatrix 1 v₁ s₁) T₀ = T₁ at h1 c1 d1 d2 d3 hw
  have a1 := ((hMPart g r).2.2 T₁ h1).1
  obtain ⟨t1, -, hTOneSpec, -⟩ := (hLast g r T₁ h1).2.2.1 _ a1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace hTOneSpec := hTOneSpec hw
  rw [(hLast g r T₁ h1).2.2.2 hw, d1, e1] at t1 hTOneSpec
  generalize weight_polynomial_matrix_bound (MixedShimura2.partner T₁) = U₁ at t1 hTOneSpec
  generalize two_pow_mono (MixedShimura2.partner T₁) = L₁ at t1 hTOneSpec
  rw [hTOneSpec] at a1 c1
  obtain ⟨-, hFirstPart, hSecondPart⟩ := ((hLast g r T₁ h1).2.1 _ _ _ t1).1.1 a1
  rw [d2, e2] at hFirstPart
  have hULeUOne : U ≤ U₁ := le_of_stable_contains f (τ := tau2 T) hT.2 mU t1.2.2.1 (v₁ := v₀ + v₁) (by
    rwa [show realMatrix (v₀ + v₁) = realMatrix v₀ + realMatrix v₁ from Matrix.map_add _ Rat.cast_add _ _, ← add_assoc])
  have u0 := Submodule.span_mono (Set.image_mono hULeUOne) mU.2.1
  have u1 : v₁ ∈ U₁ := mem_of_map_mem_span2 (K := ℝ) ((Submodule.add_mem_iff_right _ u0).1 hFirstPart)
  rw [d3, shiftedCentralBlock, add_right_comm, Submodule.add_mem_iff_left _ (complexify_mem_span2 (Submodule.smul_mem _ _
    (scaledBox_mem_span (t1.2.2.2 _ u1) (e2 ▸ u0)))), hEStep] at hSecondPart
  have lL : L ≤ L₁ := le_of_symm_stable_contains hUL t1.2.1 (fun w hw w' hw' => t1.2.2.2 _ (hULeUOne hw) _ (hULeUOne hw')) (s₁ := s₀ + s₁) (by
    rwa [show local_rules (realMatrix (s₀ + s₁)) = local_rules (realMatrix s₀) + local_rules (realMatrix s₁) from Matrix.map_add _ (Rat.cast_add (α := ℂ)) _ _, ← add_assoc])
  have hSOneMem : s₁ ∈ L₁ := mem_of_map_mem_span2 (K := ℂ) ((Submodule.add_mem_iff_right _
    (Submodule.span_mono (Set.image_mono lL) hUL.2.2.2.1)).1 hSecondPart)
  intro A hA
  obtain ⟨c, -, a, ha, w, hw, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ hPartner).1 A).1 hA
  rw [c1, conj_lift_block_formula rho_inv_mul_rho _ hWMem _ _ _ (hPartner.1 a ha)]
  exact (((m1 g r).2.2.2 _ _ _ _ t1).1 _).2 ⟨c, by simp, a, ha, _, add_mem (sub_mem (hULeUOne hw) (t1.2.2.1 a ha _ u1))
    (U₁.smul_mem _ u1), _, add_mem (sub_mem (add_mem (lL hS) (t1.2.2.2 _ u1 _ (hULeUOne hw)))
      (L₁.smul_mem _ (t1.2.2.2 _ u1 _ (t1.2.2.1 a ha _ u1)))) (L₁.smul_mem _ hSOneMem), rfl⟩

end MixedShimura2.MixedArithmeticBounds
