/- Reading edition
Packages the structural hypotheses into one bundle and derives decomposition of low-fixing
symplectic elements, coordinates of model points, cocycle and determinant identities, and
holomorphy of the group action.
-/

import P.MixedShimura.P.ProjectiveClosedSetTransfer

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure FiniteCoords : Prop where
  routing_lower_bound : GramDeterminantBounds
  a2 : SecondAuxIndex
  m1 : LieBlockAlgebraStatement
  rho_inv_mul_rho : JacobiGroupLiftStatement
  base_ad_cube_mul_vec : MixedCoordinateStatement
  hPullData : ComplexStructureEquivariance

theorem arithmetic_action_of_mem {G : ℕ} (γ : MatrixFamily G ℤ) (T : CoordinateFamily G) : act2 γ T = rationalSymplecticAction (intToRat γ) T := by
  have : (intToRat γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by ext i j; simp [intToRat]
  rw [rationalSymplecticAction, this]; rfl
theorem block_lift_translation_entry {R : Type} [Field R] (γ : MatrixFamily g R) (b : IsPowerProductForm g r R) (c : ReducedFourVertexData r R) (i : SymplecticIndex g) (j : Fin r) :
    jacobiBlockMatrix γ b c (e3 g r (.inl i)) (e3 g r (.inr (.inr j))) = b i j := by simp [jacobiBlockMatrix, matrixBlock]
theorem block_lift_central_entry {R : Type} [Field R] (γ : MatrixFamily g R) (b : IsPowerProductForm g r R) (c : ReducedFourVertexData r R) (i j : Fin r) :
    jacobiBlockMatrix γ b c (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j))) = (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) i j := by
  simp [jacobiBlockMatrix, matrixBlock]
theorem FixesLowVectors.mul {γ δ : SubFamily (g + r)} (a : FixesLowVectors γ) (b : FixesLowVectors δ) : FixesLowVectors (γ * δ) := fun j => by
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, ← Matrix.mulVec_mulVec, b j, a j]
theorem FixesLowVectors.inv2 {γ : SubFamily (g + r)} (a : FixesLowVectors γ) : FixesLowVectors γ⁻¹ := fun j => by
  conv_lhs => rw [← a j, Matrix.mulVec_mulVec, CongruenceAndGaloisLifting.symplectic_inv_mul_val, Matrix.one_mulVec]
theorem FixesLowVectors.one2 : FixesLowVectors (1 : SubFamily (g + r)) := fun _ => Matrix.one_mulVec _
def hBoxCompat {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℚ := A.map Int.cast
structure IsBlockLift (γ : SubFamily (g + r)) (γ₀ : SubFamily g) (b : IsPowerProductForm g r ℤ) (c : ReducedFourVertexData r ℚ) : Prop where
  gammaValid : FixesLowVectors γ
  hyPolar : c.IsSymm
  eq : intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) (hBoxCompat b) c
def shift2 (γ₀ : MatrixFamily g ℚ) (b : IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ) (v : IsPowerProductForm g r ℝ) : ReducedFourVertexData r ℝ := realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ₀ * v)
theorem complexify_isSymm {S : ReducedFourVertexData r ℝ} (h : S.IsSymm) : (local_rules S).IsSymm := h.map _
theorem complexify_im {m n : Type} (S : Matrix m n ℝ) : (local_rules S).map im = 0 := by ext i j; simp [local_rules]
theorem IsBlockLift.hb {γ : SubFamily (g + r)} {γ₀ b c} (d : IsBlockLift γ γ₀ b c) (i j) :
    b i j = γ.1 (e3 g r (.inl i)) (e3 g r (.inr (.inr j))) :=
  Int.cast_injective (α := ℚ) ((block_lift_translation_entry _ (hBoxCompat b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm)
theorem IsBlockLift.central_correction_eq_entry {γ : SubFamily (g + r)} {γ₀ b c} (d : IsBlockLift γ γ₀ b c) (i j) :
    (c - (2 : ℚ)⁻¹ • ((hBoxCompat b)ᵀ * J (Fin g) ℚ * hBoxCompat b)) i j = γ.1 (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j))) :=
  (block_lift_central_entry _ (hBoxCompat b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm

namespace FiniteCoords
variable (H : FiniteCoords)
include H
theorem rat_mem_symplecticGroup (γ : SubFamily g) : intToRat γ.1 ∈ symplecticGroup (Fin g) ℚ := ((H.routing_lower_bound g).2.1 γ).1
theorem base_block_eq_of_lift {γ : SubFamily (g + r)} {γ₀ b c} (d : IsBlockLift γ γ₀ b c) : castBlock γ.1 = γ₀.1 :=
  CongruenceAndGaloisLifting.intToRat_injective ((congrArg castBlock d.eq).trans (((H.rho_inv_mul_rho g r).1 ℚ).2.2 _ (H.rat_mem_symplecticGroup γ₀) _ _).1)
theorem exists_scaled_trace_projection {γ : SubFamily (g + r)} (h : FixesLowVectors γ) : ∃ γ₀ b c, IsBlockLift γ γ₀ b c := by
  obtain ⟨witness, γ₀, b, c, -, e⟩ := (H.rho_inv_mul_rho g r).2.2.1 γ h
  obtain ⟨γ', -, b', c', hyPolar, e'⟩ := (((H.rho_inv_mul_rho g r).1 ℚ).1 _).1 witness
  have k := e.symm.trans e'
  have hbMap : b.map (Int.cast : ℤ → ℚ) = b' := by
    ext i j; exact (block_lift_translation_entry _ _ _ i j).symm.trans ((congrFun (congrFun k _) _).trans (block_lift_translation_entry _ _ _ i j))
  have hcMap : (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c' := sub_left_injective (b := (2 : ℚ)⁻¹ • (b'ᵀ * J (Fin g) ℚ * b')) (by
    ext i j; simp only []; rw [← block_lift_central_entry γ' b' c', ← k, block_lift_central_entry, hbMap])
  exact ⟨γ₀, b, c', h, hyPolar, hcMap ▸ e⟩
theorem exists_block_lift_of_integral_correction (γ₀ : SubFamily g) (b : IsPowerProductForm g r ℤ) {c : ReducedFourVertexData r ℚ} (hyPolar : c.IsSymm)
    (h : ∀ i j, ∃ n : ℤ, (c - (2 : ℚ)⁻¹ • ((hBoxCompat b)ᵀ * J (Fin g) ℚ * hBoxCompat b)) i j = n) : ∃ γ, IsBlockLift γ γ₀ b c := by
  obtain ⟨γ, p, c', e, hEq⟩ := (H.rho_inv_mul_rho g r).2.2.2 γ₀ b (-realMatrix c) (Matrix.IsSymm.neg (hyPolar.map _))
  refine ⟨γ, p, hyPolar, e.trans (congrArg _ (Matrix.ext fun i j => ?_))⟩
  obtain ⟨n, hn⟩ := h i j
  have a : (c' - (2 : ℚ)⁻¹ • ((hBoxCompat b)ᵀ * J (Fin g) ℚ * hBoxCompat b)) i j = ((γ.1 _ _ : ℤ) : ℚ) :=
    (block_lift_central_entry _ (hBoxCompat b) c' i j).symm.trans (congrFun (congrFun e _) _).symm
  generalize γ.1 _ _ = n' at a
  rw [Matrix.sub_apply] at a hn
  have e1 : c' i j = c i j + ((n' - n : ℤ) : ℚ) := by push_cast; linarith
  have := hEq i j
  simp only [realMatrix, Matrix.neg_apply, Matrix.map_apply, e1, Rat.cast_add, neg_add_cancel_left, Rat.cast_intCast] at this
  have z : n' - n = 0 := Int.abs_lt_one_iff.1 (by
    have : |((n' - n : ℤ) : ℝ)| < 1 := this.trans_lt (by norm_num)
    exact_mod_cast this)
  rw [e1, z, Int.cast_zero, add_zero]
theorem shift_isSymm (γ₀ : MatrixFamily g ℚ) (b : IsPowerProductForm g r ℚ) {c : ReducedFourVertexData r ℚ} (hyPolar : c.IsSymm) (v : IsPowerProductForm g r ℝ) : (shift2 γ₀ b c v).IsSymm :=
  Matrix.IsSymm.add (hyPolar.map _) ((((H.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1).smul _)
theorem rep {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : ∃ τ ∈ siegelProof g, ∃ (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r), s.IsSymm ∧ T = point2 τ v s :=
  ⟨_, h.2, _, _, ((H.base_ad_cube_mul_vec g r).1 T h).2.1, ((H.base_ad_cube_mul_vec g r).1 T h).1.symm⟩
section
variable {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : IsPowerProductForm g r ℝ) {s : CoordinateFamily r} (hs : s.IsSymm)
include hτ hs
theorem mem_hom_iff_intertwines : point2 τ v s ∈ siegelBlockMatrices g r := ((H.base_ad_cube_mul_vec g r).2.1 τ hτ v s hs).1
theorem tau_point_to_model : tau2 (point2 τ v s) = τ := ((H.base_ad_cube_mul_vec g r).2.1 τ hτ v s hs).2.1
theorem lowerUnit_pointToModel : lowerUnit (point2 τ v s) = v := ((H.base_ad_cube_mul_vec g r).2.1 τ hτ v s hs).2.2.1
theorem subspaceBlock_pointToModel : hSignSq (point2 τ v s) = s := ((H.base_ad_cube_mul_vec g r).2.1 τ hτ v s hs).2.2.2.1
theorem point_to_model_add_corner (S : CoordinateFamily r) : point2 τ v (s + S) = point2 τ v s + idempotent_combination_mul g S := by
  rw [((H.base_ad_cube_mul_vec g r).1 _ (H.mem_hom_iff_intertwines hτ v hs)).2.2.2 S, H.tau_point_to_model hτ v hs, H.lowerUnit_pointToModel hτ v hs, H.subspaceBlock_pointToModel hτ v hs]
theorem action_on_grid_components {γ : SubFamily (g + r)} {γ₀ b c} (d : IsBlockLift γ γ₀ b c) : act2 γ.1 (point2 τ v s) =
    point2 (act2 γ₀.1 τ) (toR (intToRat γ₀.1) * v + realMatrix (hBoxCompat b)) (s + local_rules (shift2 (intToRat γ₀.1) (hBoxCompat b) c v)) := by
  rw [arithmetic_action_of_mem, arithmetic_action_of_mem, d.eq]; exact ((H.base_ad_cube_mul_vec g r).2.1 τ hτ v s hs).2.2.2.2 _ (H.rat_mem_symplecticGroup γ₀) _ _ d.hyPolar
end
variable {γ δ : SubFamily (g + r)} {T : CoordinateFamily (g + r)}
theorem arithmetic_action_mem (h : FixesLowVectors γ) (hT : T ∈ siegelBlockMatrices g r) : act2 γ.1 T ∈ siegelBlockMatrices g r := by
  rw [arithmetic_action_of_mem]; exact ((H.hPullData g r T hT).2.2.2 _ ((H.rho_inv_mul_rho g r).2.2.1 γ h).1).1
theorem action_mul_apply3 (h : FixesLowVectors γ) (h' : FixesLowVectors δ) (hT : T ∈ siegelBlockMatrices g r) : act2 (δ * γ).1 T = act2 δ.1 (act2 γ.1 T) := by
  simp only [arithmetic_action_of_mem]
  rw [show intToRat (δ * γ).1 = intToRat δ.1 * intToRat γ.1 from CongruenceAndGaloisLifting.rat_matrix_mul _ _]
  exact ((H.hPullData g r T hT).2.2.2 _ ((H.rho_inv_mul_rho g r).2.2.1 γ h).1).2.2 _ ((H.rho_inv_mul_rho g r).2.2.1 δ h').1
theorem tau_arithmetic_action {γ₀ b c} (d : IsBlockLift γ γ₀ b c) (hT : T ∈ siegelBlockMatrices g r) : tau2 (act2 γ.1 T) = act2 γ₀.1 (tau2 T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.action_on_grid_components hτ v hs d, H.tau_point_to_model hτ v hs,
    H.tau_point_to_model (CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ) _ (hs.add (complexify_isSymm (H.shift_isSymm _ _ d.hyPolar v)))]
theorem det_den_eq_det_den_base {γ₀ b c} (d : IsBlockLift γ γ₀ b c) (T : CoordinateFamily (g + r)) : (den γ.1 T).det = (den γ₀.1 (tau2 T)).det := by
  rw [(H.base_ad_cube_mul_vec g r).2.2.1 γ d.gammaValid, H.base_block_eq_of_lift d]
theorem det_den_ne_zero (h : FixesLowVectors γ) (hT : T ∈ siegelBlockMatrices g r) : (den γ.1 T).det ≠ 0 := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection h
  rw [H.det_den_eq_det_den_base d]; exact (((H.routing_lower_bound g).2.1 γ₀).2 _ hT.2).1
theorem topBlock_mul (h : FixesLowVectors γ) (h' : FixesLowVectors δ) : castBlock (δ * γ).1 = castBlock δ.1 * castBlock γ.1 := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection h
  obtain ⟨δ₀, b', c', d'⟩ := H.exists_scaled_trace_projection h'
  refine CongruenceAndGaloisLifting.intToRat_injective ?_
  change castBlock (intToRat (δ.1 * γ.1)) = _
  rw [H.base_block_eq_of_lift d, H.base_block_eq_of_lift d', CongruenceAndGaloisLifting.rat_matrix_mul, CongruenceAndGaloisLifting.rat_matrix_mul, d.eq, d'.eq, (((H.rho_inv_mul_rho g r).1 ℚ).2.2 _ (H.rat_mem_symplecticGroup δ₀) _ _).2.1]
  exact (((H.rho_inv_mul_rho g r).1 ℚ).2.2 _ (mul_mem (H.rat_mem_symplecticGroup δ₀) (H.rat_mem_symplecticGroup γ₀)) _ _).1
theorem den_det_mul (h : FixesLowVectors γ) (h' : FixesLowVectors δ) (hT : T ∈ siegelBlockMatrices g r) :
    (den (δ * γ).1 T).det = (den δ.1 (act2 γ.1 T)).det * (den γ.1 T).det := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection h
  obtain ⟨δ₀, b', c', d'⟩ := H.exists_scaled_trace_projection h'
  rw [(H.base_ad_cube_mul_vec g r).2.2.1 _ (FixesLowVectors.mul h' h), H.topBlock_mul h h', H.base_block_eq_of_lift d, H.base_block_eq_of_lift d', H.det_den_eq_det_den_base d, H.det_den_eq_det_den_base d',
    H.tau_arithmetic_action d hT, ← Matrix.det_mul]
  exact congrArg _ ((((H.routing_lower_bound g).2.1 γ₀).2 _ hT.2).2 δ₀)
theorem theta_norm_transform {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (l : GradingRep g M 𝒯) (h : FixesLowVectors γ) (hT : T ∈ siegelBlockMatrices g r) (k : ℕ) :
    ‖thetaConstantAtLevel M (tau2 (act2 γ.1 T))‖ ^ (2 * k) = ‖(den γ.1 T).det‖ ^ k * ‖thetaConstantAtLevel M (tau2 T)‖ ^ (2 * k) := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection h
  rw [H.tau_arithmetic_action d hT, H.det_den_eq_det_den_base d, pow_mul, pow_mul, (H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ₀ (tau2 T) hT.2, mul_pow]
theorem im_fiber_arithmetic_action (h : FixesLowVectors γ) (hT : T ∈ siegelBlockMatrices g r) : (hSignSq (act2 γ.1 T)).map im = (hSignSq T).map im := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection h
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.action_on_grid_components hτ v hs d, H.subspaceBlock_pointToModel hτ v hs,
    H.subspaceBlock_pointToModel (CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ) _ (hs.add (complexify_isSymm (H.shift_isSymm _ _ d.hyPolar v)))]
  ext i j; simp [local_rules]
theorem symmetric_corner_translation (hT : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm) : T + idempotent_combination_mul g S ∈ siegelBlockMatrices g r ∧
    tau2 (T + idempotent_combination_mul g S) = tau2 T ∧ hSignSq (T + idempotent_combination_mul g S) = hSignSq T + S ∧
    ∀ γ : SubFamily (g + r), FixesLowVectors γ → act2 γ.1 (T + idempotent_combination_mul g S) = act2 γ.1 T + idempotent_combination_mul g S ∧
      (den γ.1 (T + idempotent_combination_mul g S)).det = (den γ.1 T).det := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.point_to_model_add_corner hτ v hs]
  have e : tau2 (point2 τ v (s + S)) = tau2 (point2 τ v s) := by rw [H.tau_point_to_model hτ v hs, H.tau_point_to_model hτ v (hs.add hS)]
  refine ⟨H.mem_hom_iff_intertwines hτ v (hs.add hS), e, by rw [H.subspaceBlock_pointToModel hτ v hs, H.subspaceBlock_pointToModel hτ v (hs.add hS)], fun γ h => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection h
  rw [H.det_den_eq_det_den_base d, H.det_den_eq_det_den_base d, e, H.action_on_grid_components hτ v hs d, H.action_on_grid_components hτ v (hs.add hS) d, add_right_comm,
    H.point_to_model_add_corner (CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ) _ (hs.add (complexify_isSymm (H.shift_isSymm _ _ d.hyPolar v)))]
  exact ⟨rfl, rfl⟩
end FiniteCoords

theorem exists_finite_congruence_representatives (N : ℕ) (hN : 0 < N) (P : SubFamily (g + r) → Prop) : ∃ G : Set (SubFamily (g + r)), G.Finite ∧
    ∀ γ, P γ → ∃ γ' ∈ G, P γ' ∧ CongruentMod N (γ'⁻¹ * γ).1 1 ∧ CongruentMod N (γ * γ'⁻¹).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have : ∀ x : MatrixFamily (g + r) (ZMod N), ∃ γ' : SubFamily (g + r), ∀ γ, P γ → CongruenceAndGaloisLifting.gatherAt N γ.1 = x → P γ' ∧ CongruenceAndGaloisLifting.gatherAt N γ'.1 = x := fun x => by
    by_cases h : ∃ γ, P γ ∧ CongruenceAndGaloisLifting.gatherAt N γ.1 = x
    · exact h.imp fun _ a _ _ _ => a
    · exact ⟨1, fun γ a b => absurd ⟨γ, a, b⟩ h⟩
  choose f hf using this
  refine ⟨_, Set.finite_range f, fun γ h => ⟨_, ⟨_, rfl⟩, (hf _ γ h rfl).1, ?_, ?_⟩⟩
  · have := CongruenceAndGaloisLifting.congrMod_mul (CongruenceAndGaloisLifting.matrix_congr_refl N (f (CongruenceAndGaloisLifting.gatherAt N γ.1))⁻¹.1) (CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.2 (hf _ γ h rfl).2.symm)
    rwa [CongruenceAndGaloisLifting.symplectic_inv_mul_val] at this
  · have := CongruenceAndGaloisLifting.congrMod_mul (CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.2 (hf _ γ h rfl).2.symm) (CongruenceAndGaloisLifting.matrix_congr_refl N (f (CongruenceAndGaloisLifting.gatherAt N γ.1))⁻¹.1)
    rwa [CongruenceAndGaloisLifting.symplectic_val_mul_inv] at this

section
variable {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {s : Set E}
theorem differentiable_on_det_of_entries {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s) :
    DifferentiableOn ℂ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  have p : ∀ (σ : n → n) (u : Finset n), DifferentiableOn ℂ (fun x => ∏ i ∈ u, A x (σ i) i) s := fun σ u => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simp only [Finset.prod_insert ha]; exact (h _ _).mul ih
  exact DifferentiableOn.fun_sum fun σ _ => (p σ _).const_mul _
theorem differentiableOn_inv_entry2 {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s)
    (h0 : ∀ x ∈ s, (A x).det ≠ 0) (i j : n) : DifferentiableOn ℂ (fun x => (A x)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((differentiable_on_det_of_entries h).inv h0).mul (differentiable_on_det_of_entries fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  exacts [differentiableOn_const _, h a b]
end
theorem differentiableOn_affine_entry {G : ℕ} (P Q : CoordinateFamily G) (s : Set (Fin G → Fin G → ℂ)) (i j : Fin G) :
    DifferentiableOn ℂ (fun T : Fin G → Fin G → ℂ => (P * Matrix.of T + Q) i j) s := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop
theorem differentiableOn_action {G : ℕ} (γ : MatrixFamily G ℤ) {s : Set (Fin G → Fin G → ℂ)} (h : ∀ T ∈ s, (den γ (Matrix.of T)).det ≠ 0) :
    DifferentiableOn ℂ (fun (T : Fin G → Fin G → ℂ) i j => act2 γ (Matrix.of T) i j) s := by
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
  simp only [act2, Matrix.mul_apply (N := (den γ _)⁻¹)]
  exact DifferentiableOn.fun_sum fun k _ => (differentiableOn_affine_entry _ _ s i k).mul (differentiableOn_inv_entry2 (differentiableOn_affine_entry _ _ s) h k j)

end MixedShimura2.ProjectiveTransfer
