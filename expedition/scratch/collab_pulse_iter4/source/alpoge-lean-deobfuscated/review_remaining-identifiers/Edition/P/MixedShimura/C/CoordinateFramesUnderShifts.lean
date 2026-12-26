/- Reading edition
Proves basic Heisenberg form and parabolic conjugation lemmas, shows coordinate frames
persist under cocycle shifts, and combines these to prove existence of minimal Lie data
for admissible families.
-/

import Mathlib
import P.MixedShimura.M.MinimalLieDataForMixedFamilies
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus
import P.Siegel.F.FrameChartAndUniformizationAssembly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem heisenbergForm_sub_self {g r : ℕ} {R : Type} [Field R] (x y : IsPowerProductForm g r R) : scaledBoxBudget x (y - x) = scaledBoxBudget x y := by
  simp only [scaledBoxBudget, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem complexify_mem_baseChange {m n : Type} {L : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℝ} (h : x ∈ baseChangeSubmodule ℝ L) : local_rules x ∈ baseChangeSubmodule ℂ L := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, ha, by ext i j; simp [local_rules]⟩
  | zero => exact (show local_rules (0 : Matrix m n ℝ) = 0 by ext i j; simp [local_rules]) ▸ Submodule.zero_mem _
  | add y z _ _ hy hz => exact (show local_rules y + local_rules z = local_rules (y + z) by ext i j; simp [local_rules]) ▸ Submodule.add_mem _ hy hz
  | smul t y _ hy => exact (show (t : ℂ) • local_rules y = local_rules (t • y) by ext i j; simp [local_rules]) ▸ Submodule.smul_mem _ _ hy

theorem ratMatrix_mul_inv_eq_one {G : ℕ} (γ : SubFamily G) : intToRat γ.1 * intToRat γ⁻¹.1 = 1 := by
  have : (γ.1 * γ⁻¹.1).map (Int.castRingHom ℚ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at this
  exact this
theorem inv_coe {G : ℕ} (γ : SubFamily G) : (intToRat γ.1)⁻¹ = intToRat γ⁻¹.1 := Matrix.inv_eq_right_inv (ratMatrix_mul_inv_eq_one γ)

theorem parabolic_conj_of_inverse {g r : ℕ} {β β' Y : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic β) (h' : IsLowFixingSymplectic β') (hb : β * β' = 1) (hY : IsParabolicInfinitesimal Y) :
    IsParabolicInfinitesimal (β * Y * β') := by
  obtain ⟨h1, c, h2⟩ := hY
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h'.2, h2, mulVec_smul, h.2]⟩
  have hSymplecticEq := SymplecticGroup.mem_iff'.1 h.1
  have e1 : βᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * β' := by
    conv_rhs => rw [← hSymplecticEq, Matrix.mul_assoc, hb, Matrix.mul_one]
  have e2 : J (Fin (g + r)) ℚ * β = β'ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← hSymplecticEq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hb, transpose_one, Matrix.one_mul]
  unfold IsInfinitesimallySymplectic at h1 ⊢
  calc _ = β'ᵀ * Yᵀ * (βᵀ * J _ ℚ) + J _ ℚ * β * Y * β' := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = β'ᵀ * (Yᵀ * J _ ℚ + J _ ℚ * Y) * β' := by
        rw [e1, e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair (g + r) d e)}
  {Γ : Subgroup (SubFamily (g + r))}
def WeightControlled (X : MixedPeriodModel h S Γ g r) (x : Point3 (g + r)) : CoordinateFamily (g + r) := point2 (sym (X.pr x)) (X.v x) (local_rules (X.s₁ x) + I • local_rules (X.s₂ x))
def IsEquivariantMatrixForm (X : MixedPeriodModel h S Γ g r) (v : IsPowerProductForm g r ℚ) (s : ReducedFourVertexData r ℚ) : Prop := s.IsSymm ∧
  (∀ p ∈ S, sym p.2.1 = rationalSymplecticAction (jacobiBlockMatrix 1 v s) (WeightControlled X p.2.1)) ∧
    ∀ γ : Γ, intToRat γ.1.1 * jacobiBlockMatrix 1 v s = jacobiBlockMatrix 1 v s * jacobiBlockMatrix (repMatrix ℚ (X.π γ)) (X.b γ) (X.c γ)
theorem period_block_symm (X : MixedPeriodModel h S Γ g r) {p : ParameterFiberPair (g + r) d e} (hp : p ∈ S) :
    (local_rules (X.s₁ p.2.1) + I • local_rules (X.s₂ p.2.1)).IsSymm :=
  ((X.ran p hp).2.2.2.1.map _).add (((X.ran p hp).2.2.2.2.map _).smul I)
theorem mem_of_lift (jacobi_lift_statement_holds : JacobiGroupLiftStatement) (v : IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (hs : s.IsSymm) : IsLowFixingSymplectic (jacobiBlockMatrix 1 v s) :=
  (((jacobi_lift_statement_holds g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩

theorem coordinate_frame_of_shift (routing_lower_bound : GramDeterminantBounds) (hRoutingAux : LieBlockAlgebraStatement) (jacobi_lift_statement_holds : JacobiGroupLiftStatement) (hPackedAux : MixedCoordinateStatement) (complex_structure_equivariance2 : ComplexStructureEquivariance) {X Y : MixedPeriodModel h S Γ g r} {v v₀ : IsPowerProductForm g r ℚ}
    {s : ReducedFourVertexData r ℚ} (hT : PeriodModelShift X Y v₀) (hF : IsEquivariantMatrixForm X v s) : ∃ v' s', IsEquivariantMatrixForm Y v' s' := by
  have hmul := ((jacobi_lift_statement_holds g r).1 ℚ).2.2
  have e0 := (hmul 1 (one_mem _) v s).2.1 1 v₀ 0
  rw [Matrix.mul_one] at e0
  have hpr : Y.pr = X.pr := congrArg PeriodicAnalyticData.pr hT.1
  have hπ : Y.π = X.π := congrArg PeriodicAnalyticData.π hT.1
  refine ⟨v + (1 : MatrixFamily g ℚ) * v₀, s + 0 + (2 : ℚ)⁻¹ • scaledBoxBudget v ((1 : MatrixFamily g ℚ) * v₀),
    (hF.1.add isSymm_zero).add (((hRoutingAux g r).1 ℚ 0 0 0 0 0 v ((1 : MatrixFamily g ℚ) * v₀) 0 0).2.2.2.1.smul _),
    fun p hp => ?_, fun γ => ?_⟩
  · obtain ⟨hm, -, -, -, hact⟩ := (hPackedAux g r).2.1 _ (Y.hAnalytic2 p hp).2 (Y.v p.2.1) _ (period_block_symm Y hp)
    rw [← e0, WeightControlled, ((complex_structure_equivariance2 g r _ hm).2.2.2 _ (mem_of_lift jacobi_lift_statement_holds v₀ isSymm_zero)).2.2 _ (mem_of_lift jacobi_lift_statement_holds v hF.1),
      hact 1 (one_mem _) v₀ 0 isSymm_zero, hF.2.1 p hp, WeightControlled, ((routing_lower_bound g).2.2.1 _).1, hpr,
      show toR (1 : MatrixFamily g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul,
      (hT.2.1 _).1, (hT.2.1 _).2.1, (hT.2.1 _).2.2, sub_add_cancel, heisenbergForm_sub_self]
    congr 2
    ext i j
    simp [local_rules, realMatrix]
    ring
  · rw [← e0, ← Matrix.mul_assoc, hF.2.2, Matrix.mul_assoc, Matrix.mul_assoc,
      (hmul (repMatrix ℚ (X.π γ)) ((routing_lower_bound g).2.1 (X.π γ)).1 _ _).2.1, (hmul 1 (one_mem _) _ _).2.1 (repMatrix ℚ (Y.π γ)), hπ, (hT.2.2 γ).1,
      (hT.2.2 γ).2]
    simp only [Matrix.one_mul, Matrix.mul_one, heisenbergForm_sub_self]
    congr 2 <;> abel
end

theorem minimal_lie_data_proof : MinimalLieDataFromInputs := by
  intro routing_lower_bound hConstruction hRoutingAux jacobi_lift_statement_holds hPackedAux complex_structure_equivariance2 hAuxInput unipotent_decomposition_of_inputs hMonAux mon hConv hConnectedFamilyArithmetic hFamilyAux coeff_X_mul_pderiv_map hWidthBound hGeodesicBound span g r d e _ _ h S Γ hM
  obtain ⟨X, hX1, hX2⟩ := coeff_X_mul_pderiv_map g r d e h S Γ hM
  obtain ⟨v₀, Y, B, y, hT, hW⟩ := hWidthBound _ g r d e h S Γ hM.cast_val_of_dvd hM.conn X
  obtain ⟨𝔫, hMonWitness⟩ := mon _ d e h S Γ hM.cast_val_of_dvd hM.conn g Y.toPeriodicAnalyticData
  obtain ⟨v₁, Z, L, hT', hConstructionAux, -⟩ := hGeodesicBound _ g r d e h S Γ hM.cast_val_of_dvd hM.conn Y B y hW 𝔫 hMonWitness
  have hSymPrEqTau : ∀ p ∈ S, sym (X.pr p.2.1) = tau2 (sym p.2.1) := fun p hp => by
    rw [(hX1 _).1]; exact sym_unsym_of_transpose_eq (hM.mem p hp).2.1
  have hF0 : IsEquivariantMatrixForm X 0 0 := by
    refine ⟨isSymm_zero, fun p hp => ?_, fun γ => ?_⟩
    · rw [((jacobi_lift_statement_holds g r).1 ℚ).2.1, ((routing_lower_bound _).2.2.1 _).1, WeightControlled, hSymPrEqTau p hp, (hX1 _).2.1, (hX1 _).2.2.1, (hX1 _).2.2.2]
      conv_lhs => rw [← ((hPackedAux g r).1 _ (hM.mem p hp)).1]
      congr 1
      ext i j
      simp [local_rules, mul_comm I]
    · rw [((jacobi_lift_statement_holds g r).1 ℚ).2.1, Matrix.mul_one, Matrix.one_mul]
      exact (hX2 γ).2
  obtain ⟨_, _, hRoutingResult⟩ := coordinate_frame_of_shift routing_lower_bound hRoutingAux jacobi_lift_statement_holds hPackedAux complex_structure_equivariance2 hT hF0
  obtain ⟨v, s, hs, hRoutingBound, hRoutingAux2⟩ := coordinate_frame_of_shift routing_lower_bound hRoutingAux jacobi_lift_statement_holds hPackedAux complex_structure_equivariance2 hT' hRoutingResult
  have hper : Z.toPeriodicAnalyticData = X.toPeriodicAnalyticData := hT'.1.trans hT.1
  have hτ : ∀ p ∈ S, tau2 (sym p.2.1) = sym (Z.pr p.2.1) := fun p hp => by
    rw [show Z.pr = X.pr from congrArg PeriodicAnalyticData.pr hper, hSymPrEqTau p hp]
  have hα := mem_of_lift jacobi_lift_statement_holds v hs
  set α := jacobiBlockMatrix 1 v s with hAlphaBound2
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα.1
  obtain ⟨𝔩, hLiftWitness⟩ := (hConstruction _ α hα.1).1 (mk false 𝔫 B L)
  obtain ⟨routeWitness, e0, e1, e2⟩ := (hRoutingAux g r).2.2.2 false 𝔫 B L hConstructionAux.degree_blockSum_ge
  have hn := hConstructionAux.mon
  have hSymPrCondition : ∀ p ∈ S, Siegel2.TorsionMatrixCompatibility 𝔫 (sym (Z.pr p.2.1)) := fun p hp => ⟨(Z.hAnalytic2 p hp).2, hn.sp, fun A hA =>
    hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩
  have hSymPrMem : ∀ p ∈ S, ∀ q ∈ S, sym (Z.pr q.2.1) ∈ Siegel2.lieLocus 𝔫 (sym (Z.pr p.2.1)) := fun p hp q hq =>
    ⟨(Z.hAnalytic2 q hq).2, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  have hc : ∀ p ∈ S, WeightControlled Z p.2.1 ∈ siegelBlockMatrices g r ∧ tau2 (WeightControlled Z p.2.1) = sym (Z.pr p.2.1) ∧ lowerUnit (WeightControlled Z p.2.1) = Z.v p.2.1 ∧
      hSignSq (WeightControlled Z p.2.1) = local_rules (Z.s₁ p.2.1) + I • local_rules (Z.s₂ p.2.1) := fun p hp => by
    obtain ⟨a, b, c, d, -⟩ := (hPackedAux g r).2.1 _ (Z.hAnalytic2 p hp).2 (Z.v p.2.1) _ (period_block_symm Z hp)
    exact ⟨a, b, c, d⟩
  have hProjectedCondition : ∀ p ∈ S, MixedShimura2.TorsionMatrixCompatibility (mk false 𝔫 B L) (WeightControlled Z p.2.1) := fun p hp => by
    rw [((unipotent_decomposition_of_inputs g r _ (hc p hp).1).2.1 𝔫 B L hConstructionAux.degree_blockSum_ge).2, (hc p hp).2.1, (hc p hp).2.2.1]
    exact ⟨hSymPrCondition p hp, hConstructionAux.left_combined_of_linear_input p hp⟩
  have hww : lowerRightBlock2 g r ∈ (mk false 𝔫 B L).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro A hA
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, rfl⟩ := (routeWitness A).1 hA
    rw [hc0 rfl, Ring.lie_def, lowerRightBlock2, ((hRoutingAux g r).1 ℚ 1 0 0 0 a 0 x 0 T).2.2.2.2 (by simp [IsInfinitesimallySymplectic]) (hConstructionAux.degree_blockSum_ge.1 a ha), routeWitness]
    refine ⟨0, fun _ => rfl, _, ?_, _, ?_, _, ?_, rfl⟩
    · simp
    · simpa using hx
    · simpa [scaledBoxBudget] using L.smul_mem 2 hT
  have hws : ∀ p ∈ S, ∀ q ∈ S, WeightControlled Z q.2.1 ∈ MixedShimura2.lieLocus (mk false 𝔫 B L) (WeightControlled Z p.2.1) := fun p hp q hq => by
    rw [(((unipotent_decomposition_of_inputs g r _ (hc p hp).1).2.2.1 _ (hProjectedCondition p hp).2.1 hww).2.2.2 (hProjectedCondition p hp)).2.1, e0, e1, e2]
    obtain ⟨a1, a2, a3, hQFinalCondition⟩ := hc q hq
    obtain ⟨-, hPSecondCondition, hPThirdCondition, hPFinalCondition⟩ := hc p hp
    obtain ⟨d1, d2, d3⟩ := hConstructionAux.biquadratic_eval_difference_bounds q hq p hp
    refine ⟨a1, by rw [a2, hPSecondCondition]; exact hSymPrMem p hp q hq, by rw [a3, hPThirdCondition]; exact d1, ?_⟩
    rw [hQFinalCondition, hPFinalCondition]
    convert Submodule.add_mem _ (complexify_mem_baseChange d2) (Submodule.smul_mem _ I (complexify_mem_baseChange d3)) using 1
    ext i j
    simp [local_rules]
    ring
  obtain ⟨hFamilyCondition, hFamilyBound⟩ := hFamilyAux _ d e h S Γ hM.cast_val_of_dvd hM.conn g Z.toPeriodicAnalyticData 𝔫 hn
  refine ⟨𝔩, 𝔫, ?_, fun A hA => ?_, ⟨v, s, B, L, hs, hConstructionAux.degree_blockSum_ge, hLiftWitness⟩, hFamilyCondition, fun γ hγ => ⟨hM.hFixes γ hγ, ?_, fun A => ?_⟩,
    fun 𝔪 hm => hn.least 𝔪 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hPointCondition, -, hLower, -⟩ := ((hAuxInput g r α hα).2.2.2 _ _ hLiftWitness).2.2 _ (hc p hp).1
    rw [← hRoutingBound p hp] at hPointCondition hLower
    refine ⟨hPointCondition (hProjectedCondition p hp), ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hLower ▸ ⟨_, hws p hp q hq, (hRoutingBound q hq).symm⟩
    · rw [hτ p hp]
      exact ⟨hSymPrCondition p hp, fun 𝔪 hm => hConv _ d e h S Γ hM.cast_val_of_dvd hM.conn g Z.toPeriodicAnalyticData 𝔫 hn p hp 𝔪
        (by rw [lower_left_trace_eq_pp] at hm; exact hm)⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [hτ p hp, hτ q hq]
      exact hSymPrMem p hp q hq
  · have h1 : α * α⁻¹ = 1 := mul_nonsing_inv _ hu
    have h2 : α⁻¹ * α = 1 := nonsing_inv_mul _ hu
    have hk : ∀ Y : MatrixFamily (g + r) ℚ, α * (α⁻¹ * Y * α) * α⁻¹ = Y := fun Y => by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, hDecomposition⟩ := (routeWitness _).1 ((hLiftWitness (α⁻¹ * A * α)).2 (by rwa [hk]))
    rw [hc0 rfl] at hDecomposition
    obtain ⟨s', t, hst⟩ := span g r Γ Z.π Z.b Z.c B L hConstructionAux.productCompatibility_holds a (hConstructionAux.degree_blockSum_ge.1 a ha)
      ((hConnectedFamilyArithmetic _ d e h S Γ hM.cast_val_of_dvd hM.conn g Z.toPeriodicAnalyticData).2 𝔫 hn a ha) x hx T hT
    refine ⟨s'.card, fun j => t (s'.equivFin.symm j), fun j => (s'.equivFin.symm j).1.1,
      fun j => (s'.equivFin.symm j).1.2, fun Y hY => ?_⟩
    have h3 := congrArg (fun W => α * W * α⁻¹) (hst _ (parabolic_conj_of_inverse (hAuxInput g r α hα).1 hα h2 hY))
    have h4 : ∀ γ : Γ, jacobiBlockMatrix (repMatrix ℚ (Z.π γ)) (Z.b γ) (Z.c γ) = α⁻¹ * intToRat γ.1.1 * α := fun γ => by
      rw [Matrix.mul_assoc, hRoutingAux2, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have h5 : ∀ P Q : MatrixFamily (g + r) ℚ, α⁻¹ * P * α * (α⁻¹ * Q * α) = α⁻¹ * (P * Q) * α := fun P Q => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc α, h1, Matrix.one_mul]
    have hConjugateInv : ∀ γ : Γ, (α⁻¹ * intToRat γ.1.1 * α)⁻¹ = α⁻¹ * intToRat γ.1⁻¹.1 * α := fun γ =>
      Matrix.inv_eq_right_inv (by rw [h5, ratMatrix_mul_inv_eq_one, Matrix.mul_one, h2])
    simp only [← hDecomposition, h4, hConjugateInv, h5, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, hk] at h3
    rw [h3, ← Finset.sum_coe_sort, ← s'.equivFin.symm.sum_comp]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hM.cast_val_of_dvd.exists_stabilize_of_monotone _ hγ p hp, ((hMonAux _ _).2 _ ((hM.cast_val_of_dvd.mem p hp).2 _ hγ)).2.1⟩
  · have h1 : castBlock γ.1 = (Z.π ⟨γ, hγ⟩).1 := by
      rw [show Z.π = X.π from congrArg PeriodicAnalyticData.π hper]; exact (hX2 ⟨γ, hγ⟩).1.symm
    rw [h1, inv_coe]
    refine ⟨hFamilyBound ⟨γ, hγ⟩ A, fun hA => ?_⟩
    have h2 := hFamilyBound (⟨γ, hγ⟩ : Γ)⁻¹ _ hA
    have h3 := ratMatrix_mul_inv_eq_one (Z.π ⟨γ, hγ⟩)⁻¹
    rw [inv_inv] at h3
    rw [map_inv, conjAction3, inv_inv] at h2
    change intToRat _ * _ * intToRat _ ∈ 𝔫 at h2
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one] at h2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have := hm _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
    rwa [hτ p hp, hτ q hq] at this

end MixedShimura2.AnalyticUniformization
