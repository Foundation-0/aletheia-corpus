/- Reading edition
Develops real symplectic matrix algebra, including inverses, conjugation of
infinitesimally symplectic matrices, and pairing invariance. It also defines real and
imaginary block coordinates and combines these to prove the real-symplectic transfer
statement.
-/

import P.Shimura.H.HermitianDomainModelStatements
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly.shift_invariant_of_le
open Matrix Complex PureShimura2 PureShimura2.L
open Siegel2 (MatrixFamily CoordinateFamily IsInfinitesimallySymplectic hcLe2 siegelProof coefficientNorm2)
open MixedShimura2 (toSubmodule2 scaledBoxBudget jacobiBlockMatrix matrixBlock e3 local_rules low siegelBlockMatrices hSignSq tau2 lowerUnit point2 LieBlockAlgebraStatement JacobiGroupLiftStatement MixedCoordinateStatement ComplexStructureEquivariance IsPowerProductForm ReducedFourVertexData)
variable {n g r : ℕ}

section
variable {γ X : MatrixFamily g ℝ} (h : γ ∈ symplecticGroup (Fin g) ℝ)
include h
theorem mul_inv2 : γ * γ⁻¹ = 1 := mul_nonsing_inv _ (SymplecticGroup.symplectic_det h)
theorem inv_mul3 : γ⁻¹ * γ = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det h)
theorem mul_right_cancel2 {A B : MatrixFamily g ℝ} (e : A * γ = B * γ) : A = B := by rw [← mul_one A, ← mul_inv2 h, ← mul_assoc, e, mul_assoc, mul_inv2 h, mul_one]
theorem transpose_mul_j_eq_j_mul_inv : γᵀ * J (Fin g) ℝ = J (Fin g) ℝ * γ⁻¹ := mul_right_cancel2 h (by rw [SymplecticGroup.mem_iff'.1 h, mul_assoc, inv_mul3 h, mul_one])
theorem j_mul_eq_inv_transpose_mul_j : J (Fin g) ℝ * γ = γ⁻¹ᵀ * J (Fin g) ℝ := by
  conv_rhs => rw [← SymplecticGroup.mem_iff'.1 h, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_inv2 h, transpose_one, one_mul]
theorem symplectic_inv_mem : γ⁻¹ ∈ symplecticGroup (Fin g) ℝ := SymplecticGroup.mem_iff'.2 (by rw [← j_mul_eq_inv_transpose_mul_j h, mul_assoc, mul_inv2 h, mul_one])
theorem infinitesimally_symplectic_conj (x : IsInfinitesimallySymplectic X) : IsInfinitesimallySymplectic (γ * X * γ⁻¹) := by
  rw [IsInfinitesimallySymplectic] at x ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) γ⁻¹ᵀ * x * γ⁻¹ + γ⁻¹ᵀ * Xᵀ * transpose_mul_j_eq_j_mul_inv h + j_mul_eq_inv_transpose_mul_j h * X * γ⁻¹
theorem pairing_symplectic_invariant (p q : IsPowerProductForm g r ℝ) : scaledBoxBudget (γ * p) (γ * q) = scaledBoxBudget p q := by
  have e : ∀ p q : IsPowerProductForm g r ℝ, (γ * p)ᵀ * J (Fin g) ℝ * (γ * q) = pᵀ * J (Fin g) ℝ * q := fun p q => by
    rw [transpose_mul, Matrix.mul_assoc pᵀ, transpose_mul_j_eq_j_mul_inv h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, inv_mul3 h, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [scaledBoxBudget, scaledBoxBudget, e, e]
end
theorem pairing_mul_infinitesimal {X : MatrixFamily g ℝ} (x : IsInfinitesimallySymplectic X) (p q : IsPowerProductForm g r ℝ) : scaledBoxBudget p (X * q) = -(qᵀ * (J (Fin g) ℝ * X) * p) - pᵀ * (J (Fin g) ℝ * X) * q := by
  rw [scaledBoxBudget, transpose_mul, Matrix.mul_assoc qᵀ, eq_neg_of_add_eq_zero_left x]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
theorem pairing_neg_right (p q : IsPowerProductForm g r ℝ) : scaledBoxBudget p (-q) = -scaledBoxBudget p q := by
  simp only [scaledBoxBudget, transpose_neg, Matrix.mul_neg, Matrix.neg_mul]; abel
theorem exists_symplectic_intertwiner_j {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, hcLe2 τ * γ = γ * J (Fin g) ℝ := by
  obtain ⟨P', P, -, i', e, -⟩ := exists_simultaneous_diagonalization4 h.2 (T := 1) (by simp)
  have i := mul_eq_one_comm.1 i'
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have t' := mul_eq_one_comm.1 t
  have x : (τ.map re)ᵀ = τ.map re := h.1.map re
  have y : (τ.map im)⁻¹ = P' * P'ᵀ := inv_eq_left_inv (by rw [e, mul_assoc, ← mul_assoc P'ᵀ, t', one_mul, i'])
  refine ⟨fromBlocks Pᵀ (τ.map re * P') 0 P', SymplecticGroup.mem_iff.2 ?_, ?_⟩
  · simp [J, fromBlocks_transpose, fromBlocks_multiply, mul_assoc, ← mul_assoc Pᵀ, i', t, x]
  · rw [hcLe2, y, e]
    simp [J, fromBlocks_multiply, mul_assoc, add_mul, t', i]

theorem complexify_block (c : ℝ) (a : MatrixFamily g ℝ) (v : IsPowerProductForm g r ℝ) (S : ReducedFourVertexData r ℝ) : local_rules (toSubmodule2 c a v S) = toSubmodule2 (c : ℂ) (local_rules a) (local_rules v) (local_rules S) := by
  have e : ∀ i j, ((J (Fin g) ℝ i j : ℝ) : ℂ) = J (Fin g) ℂ i j := by rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3 g r).surjective j <;>
    simp [local_rules, toSubmodule2, matrixBlock, mul_apply, e, one_apply, apply_ite ofReal]
def imagBlockMatrix (X : MatrixFamily g ℝ) (v : IsPowerProductForm g r ℝ) (B : ReducedFourVertexData r ℝ) : MatrixFamily (g + r) ℝ := toSubmodule2 0 X (-(X * v)) (-((2 : ℝ) • B) - (2 : ℝ)⁻¹ • scaledBoxBudget v (X * v))
def realBlockMatrix (v : IsPowerProductForm g r ℝ) (A : ReducedFourVertexData r ℝ) : MatrixFamily (g + r) ℝ := toSubmodule2 1 0 v ((2 : ℝ) • A)
def xr (μ : Vec2 n ℂ) : Vec2 n ℝ := fun i => -2 * (μ i).im
def residue_partition_sum_mem (μ : Vec2 n ℂ) : Vec2 n ℝ := fun i => 2 * (μ i).re
theorem imagCoordinates_mulVec (a : SquareMatrix n ℝ) (μ : Vec2 n ℂ) : xr (a.map ofReal *ᵥ μ) = a *ᵥ xr μ := by
  ext i; simp [xr, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem realCoordinates_mulVec (a : SquareMatrix n ℝ) (μ : Vec2 n ℂ) : residue_partition_sum_mem (a.map ofReal *ᵥ μ) = a *ᵥ residue_partition_sum_mem μ := by
  ext i; simp [residue_partition_sum_mem, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem zero_mem_symplectic_lie2 : IsInfinitesimallySymplectic (0 : MatrixFamily g ℝ) := by simp [IsInfinitesimallySymplectic]

variable {ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} {T : CoordinateFamily (g + r)} {μ : Vec2 n ℂ} {p : MatrixFamily (g + r) ℝ} {a : SquareMatrix n ℝ}
theorem period_lift_iff_real_coordinates (hLinear10 : LieBlockAlgebraStatement) (hwLe : ComplexStructureEquivariance) : IsSiegelLift ρ T μ ↔ T ∈ siegelBlockMatrices g r ∧ growthRate ρ ℝ (xr μ) = imagBlockMatrix (hcLe2 (tau2 T)) (lowerUnit T) ((hSignSq T).map im) ∧
    growthRate ρ ℝ (residue_partition_sum_mem μ) = realBlockMatrix (lowerUnit T) ((hSignSq T).map re) := and_congr_right fun h => by
  have k : ∀ x : Vec2 n ℝ, growthRate ρ ℂ (permutationTags x) = local_rules (growthRate ρ ℝ x) := fun x => by
    ext; simp [growthRate, local_rules, permutationTags, Fintype.linearCombination_apply, Matrix.sum_apply]
  have e : (2 * I) • μ = permutationTags (xr μ) + I • permutationTags (residue_partition_sum_mem μ) := funext fun i => Complex.ext (by simp [permutationTags, xr, residue_partition_sum_mem]) (by simp [permutationTags, xr, residue_partition_sum_mem])
  have f : MixedShimura2.inducedMap T = local_rules (imagBlockMatrix (hcLe2 (tau2 T)) (lowerUnit T) ((hSignSq T).map im)) + I • local_rules (realBlockMatrix (lowerUnit T) ((hSignSq T).map re)) := by
    rw [(hwLe g r T h).2.2.1, imagBlockMatrix, realBlockMatrix, complexify_block, complexify_block, ((hLinear10 g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    generalize scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T) = K
    generalize hcLe2 (tau2 T) * lowerUnit T = W
    congr 1
    · simp
    all_goals ext i j; refine Complex.ext ?_ ?_ <;> simp [local_rules]
  rw [f, ← map_smul, e, map_add, map_smul, k, k, eq_comm]
  simp [← Matrix.ext_iff, local_rules, Complex.ext_iff, forall_and]

theorem modularAction (l : coefficientNorm2) (hLinear10 : LieBlockAlgebraStatement) (M2 : JacobiGroupLiftStatement) (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance) {γ : MatrixFamily g ℝ} (s : γ ∈ symplecticGroup (Fin g) ℝ) {b : IsPowerProductForm g r ℝ}
    {c : ReducedFourVertexData r ℝ} (cs : c.IsSymm) (A : IsSymplecticIntertwiner ρ ℝ (jacobiBlockMatrix γ b c) a) (h : IsSiegelLift ρ T μ) {τ : CoordinateFamily g} (t : τ ∈ siegelProof g) (e : hcLe2 τ = γ * hcLe2 (tau2 T) * γ⁻¹) :
    IsSiegelLift ρ (point2 τ (γ * lowerUnit T + b) (hSignSq T + local_rules (c + (2 : ℝ)⁻¹ • scaledBoxBudget b (γ * lowerUnit T)))) (a.map ofReal *ᵥ μ) := by
  obtain ⟨m, x, y⟩ := (period_lift_iff_real_coordinates hLinear10 hwLe).1 h
  obtain ⟨m', p1, p2, hParamRelation, -⟩ := (hCubeMul g r).2.1 τ t (γ * lowerUnit T + b) _ (((hCubeMul g r).1 T m).2.1.add
    ((cs.add (((hLinear10 g r).1 ℝ 0 0 0 0 0 b (γ * lowerUnit T) 0 0).2.2.2.1.smul (2 : ℝ)⁻¹)).map ofReal))
  have k := (((M2 g r).1 ℝ).2.2 γ s b c).2.2
  have w : γ * (hcLe2 (tau2 T) * lowerUnit T) = hcLe2 τ * (γ * lowerUnit T) := by
    rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, inv_mul3 s, Matrix.one_mul]
  refine (period_lift_iff_real_coordinates hLinear10 hwLe).2 ⟨m', mul_right_cancel2 A.1 ?_, mul_right_cancel2 A.1 ?_⟩
  · erw [p1, p2, hParamRelation]
    rw [imagCoordinates_mulVec, A.2.2, x, imagBlockMatrix, k _ _ _ _ ((l g).1 (tau2 T) m.2).2.1, imagBlockMatrix, ← e, ← pairing_symplectic_invariant s (lowerUnit T), Matrix.mul_neg, w, pairing_neg_right]
    congr 2
    · rw [Matrix.mul_add]; module
    · rw [show (hSignSq T + (c + (2 : ℝ)⁻¹ • scaledBoxBudget b (γ * lowerUnit T)).map ofReal).map im = (hSignSq T).map im from by ext; simp [-ofReal_add]]
      simp only [pairing_mul_infinitesimal ((l g).1 _ t).2.1]
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
      module
  · erw [p2, hParamRelation]
    rw [realCoordinates_mulVec, A.2.2, y, realBlockMatrix, k _ _ _ _ zero_mem_symplectic_lie2, realBlockMatrix]
    congr 2
    · simp
    · simp
    · rw [show (hSignSq T + (c + (2 : ℝ)⁻¹ • scaledBoxBudget b (γ * lowerUnit T)).map ofReal).map re = (hSignSq T).map re + (c + (2 : ℝ)⁻¹ • scaledBoxBudget b (γ * lowerUnit T)) from by
        ext; simp [-ofReal_add], show scaledBoxBudget b (γ * 0 * γ⁻¹ * b) = 0 by simp [scaledBoxBudget]]
      module

theorem transfer_of_lie_inputs (l : coefficientNorm2) (hLinear10 : LieBlockAlgebraStatement) (M2 : JacobiGroupLiftStatement) (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance)
    (ce : ∀ g (X : MatrixFamily g ℝ), X * X = -1 → (-(J (Fin g) ℝ * X)).PosDef → ∃ τ ∈ siegelProof g, hcLe2 τ = X) (fiberPoint : ScalarExtendedLieEmbedding) (periodPoints2 : DomainPointsHaveHermitianLifts) : AutomorphismOrbitCompatibility := by
  intro n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨inj, hMapProperty, hActionProperty, -, -, g2⟩ := fiberPoint n g r 𝔲 D ρ P ℝ
  have hMuAux := (periodPoints2 n g r 𝔲 D ρ T₀ μ₀ P h₀).2
  have keep : ∀ p a, IsSymplecticIntertwiner ρ ℝ p a → ∀ μ ∈ hermitianDomain2 D μ₀, a.map ofReal *ᵥ μ ∈ hermitianDomain2 D μ₀ := fun p a A μ m => by
    obtain ⟨γ, s, b, c, cs, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
    obtain ⟨T, h⟩ := (hMuAux μ).1 m
    obtain ⟨hTauCondition, -, hTauAux, -⟩ := (l g).1 (tau2 T) h.1.2
    obtain ⟨τ, t, e⟩ := ce g (γ * hcLe2 (tau2 T) * γ⁻¹) (by
      linear_combination (norm := noncomm_ring) γ * hcLe2 (tau2 T) * inv_mul3 s * hcLe2 (tau2 T) * γ⁻¹ + γ * hTauCondition * γ⁻¹ - mul_inv2 s) (by
      have := hTauAux.conjTranspose_mul_mul_same (B := γ⁻¹) (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (inv_mul3 s)))
      rwa [conjTranspose_eq_transpose_of_trivial, Siegel2.extendModuli, mul_neg, neg_mul, ← mul_assoc, ← j_mul_eq_inv_transpose_mul_j s, mul_assoc (J _ _), mul_assoc (J _ _)] at this)
    exact (hMuAux _).2 ⟨_, modularAction l hLinear10 M2 hCubeMul hwLe s cs A h t e⟩
  have hAdImageEq : ∀ T μ, IsSiegelLift ρ T μ → growthRate ρ ℝ (ad D.L ℝ (residue_partition_sum_mem μ) *ᵥ xr μ) = toSubmodule2 0 0 0 ((4 : ℝ) • (hSignSq T).map im) := fun T μ h => by
    obtain ⟨m, x, y⟩ := (period_lift_iff_real_coordinates hLinear10 hwLe).1 h
    rw [hActionProperty, x, y, imagBlockMatrix, realBlockMatrix, ((hLinear10 g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 zero_mem_symplectic_lie2 ((l g).1 (tau2 T) m.2).2.1, pairing_neg_right]
    congr 1
    · simp
    · simp
    · module
  refine ⟨fun p a A => ?_, fun T μ h e => ?_, fun a A T μ T' h h' => ?_⟩
  · have u : IsUnit a := mulVec_injective_iff_isUnit.1 fun x y e => inj (by
      rw [← one_mul (growthRate ρ ℝ x), ← inv_mul3 A.1, mul_assoc, ← A.2.2, show a *ᵥ x = a *ᵥ y from e, A.2.2, ← mul_assoc, inv_mul3 A.1, one_mul])
    have d := (isUnit_iff_isUnit_det a).1 u
    refine ⟨d.ne_zero, fun x => mulVec_injective (funext fun y => inj (mul_right_cancel2 A.1 ?_)), fun x m => inj (mul_right_cancel2 A.1 ?_),
      (Set.image_subset_iff.2 (keep p a A)).antisymm fun μ m => ⟨_, keep p⁻¹ a⁻¹ ⟨symplectic_inv_mem A.1, fun j => ?_, fun x => mul_right_cancel2 A.1 ?_⟩ μ m, ?_⟩⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, A.2.2, hActionProperty, hActionProperty]
      linear_combination (norm := noncomm_ring) growthRate ρ ℝ (a *ᵥ y) * A.2.2 x + A.2.2 y * growthRate ρ ℝ x - growthRate ρ ℝ (a *ᵥ x) * A.2.2 y - A.2.2 x * growthRate ρ ℝ y
    · obtain ⟨S, e⟩ := (g2 x).1 m
      obtain ⟨γ, s, b, c, -, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
      rw [A.2.2, e, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ zero_mem_symplectic_lie2]
      simp [scaledBoxBudget]
    · conv_lhs => rw [← A.2.1 j, mulVec_mulVec, inv_mul3 A.1, one_mulVec]
    · have := A.2.2 (a⁻¹ *ᵥ x)
      rw [mulVec_mulVec, mul_nonsing_inv a d, one_mulVec] at this
      rw [mul_assoc, inv_mul3 A.1, mul_one, mul_assoc, this, ← mul_assoc, inv_mul3 A.1, one_mul]
    · show ofRealHom.mapMatrix a *ᵥ ofRealHom.mapMatrix a⁻¹ *ᵥ μ = μ
      rw [mulVec_mulVec, ← map_mul, mul_nonsing_inv a d, map_one, one_mulVec]
  · obtain ⟨α, s, f⟩ := exists_symplectic_intertwiner_j (τ := tau2 T) h.1.2
    obtain ⟨β, s', f'⟩ := exists_symplectic_intertwiner_j (τ := tau2 T₀) h₀.1.2
    obtain ⟨γ, s, f⟩ : ∃ γ ∈ symplecticGroup (Fin g) ℝ, hcLe2 (tau2 T₀) = γ * hcLe2 (tau2 T) * γ⁻¹ :=
      have k := mul_mem s' (symplectic_inv_mem s)
      ⟨_, k, mul_right_cancel2 k (by
        rw [mul_assoc _ _ (β * α⁻¹), inv_mul3 k, mul_one, ← mul_assoc, f']
        exact mul_right_cancel2 s (by rw [mul_assoc, inv_mul3 s, mul_one, mul_assoc, f, mul_assoc, ← mul_assoc α⁻¹, inv_mul3 s, one_mul]))⟩
    have bs := fun p q : IsPowerProductForm g r ℝ => ((hLinear10 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1
    obtain ⟨b, hTranslateEq⟩ : ∃ b, γ * lowerUnit T + b = lowerUnit T₀ := ⟨_, add_sub_cancel _ _⟩
    obtain ⟨c, cs, hSymmTranslateEq⟩ : ∃ c : ReducedFourVertexData r ℝ, c.IsSymm ∧ hSignSq T + local_rules (c + (2 : ℝ)⁻¹ • scaledBoxBudget b (γ * lowerUnit T)) = hSignSq T₀ :=
      ⟨(hSignSq T₀ - hSignSq T).map re - _, ((((hCubeMul g r).1 _ h₀.1).2.1.sub ((hCubeMul g r).1 _ h.1).2.1).map re).sub ((bs _ _).smul _), by
        rw [sub_add_cancel]
        exact Matrix.ext fun i j => Complex.ext (by simp [local_rules]) (by simpa [local_rules] using congrFun₂ e i j)⟩
    have k : ∀ x, ∃ y, growthRate ρ ℝ y * jacobiBlockMatrix γ b c = jacobiBlockMatrix γ b c * growthRate ρ ℝ x := fun x => by
      obtain ⟨t, X, v, S, a, a', q⟩ := (hMapProperty _).1 ⟨x, rfl⟩
      rw [q, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ a]
      exact ((hMapProperty _).2 ⟨_, _, _, _, infinitesimally_symplectic_conj s a, ((a'.add (bs _ _)).sub ((bs _ _).smul _)).add (cs.smul _), rfl⟩).imp fun _ z => by rw [z]
    choose y hy using fun i => k (Pi.single i 1)
    have q := (((M2 g r).1 ℝ).1 _).2 ⟨γ, s, b, c, cs, rfl⟩
    have A : IsSymplecticIntertwiner ρ ℝ (jacobiBlockMatrix γ b c) (of y)ᵀ := ⟨q.1, q.2, fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      rw [show (of y)ᵀ *ᵥ x = ∑ i, x i • y i from by ext; simp [mulVec, dotProduct, mul_comm]]
      simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hy]⟩
    have := modularAction l hLinear10 M2 hCubeMul hwLe s cs A h h₀.1.2 f
    erw [hTranslateEq, hSymmTranslateEq, ((hCubeMul g r).1 _ h₀.1).1] at this
    exact ⟨_, _, A, (fiberPoint n g r 𝔲 D ρ P ℂ).1 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (this.2.symm.trans h₀.2))⟩
  · have e := hAdImageEq _ _ h'
    rw [imagCoordinates_mulVec, realCoordinates_mulVec, mulVec_mulVec, ← A.2.1, ← mulVec_mulVec, A.2.2.1 _ ((g2 _).2 ⟨_, hAdImageEq _ _ h⟩), hAdImageEq _ _ h] at e
    exact smul_right_injective _ four_ne_zero (((hLinear10 g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.1.1 e).2.2.2.symm

end MixedShimura3.FinalAssembly.shift_invariant_of_le
