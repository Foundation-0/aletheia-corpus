/- Reading edition
Studies adding a symmetric block to the lower-right corner of a mixed period matrix,
proving membership, compatibility with group actions, and polynomial bounds on inverse
imaginary parts after shifting by λ·i.
-/

import P.Siegel.B.BoolIndexedBlockDiagonalMatrices
import P.Siegel.S.SiegelActionBasics
import P.Siegel.S.SymplecticEntryBounds
import P.MixedShimura.A.ArcReductionHypothesesAndStatements
import P.MixedShimura.P.PolynomialEntryBoundCalculus
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)
open MixedShimura2.Special2.MainReduction3 (imaginaryCornerShift hInitialBound3 ShiftedMatrixEquivarianceAndBounds)
variable {g r : ℕ}

def up (lam : ℝ) (T : CoordinateFamily (g + r)) : CoordinateFamily (g + r) := T + idempotent_combination_mul g (((lam : ℂ) * I) • (1 : CoordinateFamily r))
@[simp] theorem corner_apply_castAdd_left (S : CoordinateFamily r) (i : Fin g) (b : Fin (g + r)) : idempotent_combination_mul g S (Fin.castAdd r i) b = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [idempotent_combination_mul]
@[simp] theorem corner_apply_castAdd_right (S : CoordinateFamily r) (i : Fin g) (b : Fin (g + r)) : idempotent_combination_mul g S b (Fin.castAdd r i) = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [idempotent_combination_mul]
@[simp] theorem corner_apply_natAdd (S : CoordinateFamily r) (i j : Fin r) : idempotent_combination_mul g S (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by simp [idempotent_combination_mul]
theorem matrix_ext_of_blocks2 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h1 : ∀ i b, A (Fin.castAdd r i) b = B (Fin.castAdd r i) b) (h2 : ∀ i b, A b (Fin.castAdd r i) = B b (Fin.castAdd r i))
    (h3 : ∀ i j, A (Fin.natAdd g i) (Fin.natAdd g j) = B (Fin.natAdd g i) (Fin.natAdd g j)) : A = B := by
  ext a b
  refine Fin.addCases (fun i => h1 i b) (fun i => ?_) a
  exact Fin.addCases (fun j => h2 j _) (fun j => h3 i j) b
theorem corner_add (S S' : CoordinateFamily r) : idempotent_combination_mul g S + idempotent_combination_mul g S' = idempotent_combination_mul g (S + S') := matrix_ext_of_blocks2 (by simp) (by simp) (by simp)
theorem corner_zero : idempotent_combination_mul g (0 : CoordinateFamily r) = 0 := matrix_ext_of_blocks2 (by simp) (by simp) (by simp)
theorem corner_isSymm {S : CoordinateFamily r} (h : S.IsSymm) : (idempotent_combination_mul g S).IsSymm :=
  matrix_ext_of_blocks2 (by simp) (by simp) fun i j => by simp [h.apply]
theorem isSymm_smul_one (c : ℂ) : (c • (1 : CoordinateFamily r)).IsSymm := isSymm_one.smul c
theorem tau_add_corner (T : CoordinateFamily (g + r)) (S : CoordinateFamily r) : tau2 (T + idempotent_combination_mul g S) = tau2 T := by ext i j; simp [tau2]
theorem add_corner_mem_mixed {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm) : T + idempotent_combination_mul g S ∈ siegelBlockMatrices g r :=
  ⟨h.1.add (corner_isSymm hS), by have := tau_add_corner T S; unfold tau2 at this; rw [this]; exact h.2⟩
theorem submatrix_mem_siegel {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {τ : CoordinateFamily G} (h : τ ∈ siegelProof G) :
    τ.submatrix ι ι ∈ siegelProof G' := ⟨h.1.submatrix ι, h.2.submatrix hι⟩
theorem mem_mixed_of_mem_siegel {T : CoordinateFamily (g + r)} (h : T ∈ siegelProof (g + r)) : T ∈ siegelBlockMatrices g r :=
  ⟨h.1, submatrix_mem_siegel (Fin.castAdd_injective _ _) h⟩
theorem up_mem_mixed {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) (lam : ℝ) : up lam T ∈ siegelBlockMatrices g r := add_corner_mem_mixed h (isSymm_smul_one _)
theorem up_add_neg_imaginary_corner (lam : ℝ) (T : CoordinateFamily (g + r)) : up lam T + idempotent_combination_mul g (-((lam : ℂ) * I) • (1 : CoordinateFamily r)) = T := by
  rw [up, add_assoc, corner_add, neg_smul, add_neg_cancel, corner_zero, add_zero]

theorem action_mem_mixed_and_compat (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) {γ : SubFamily (g + r)} (hγ : FixesLowVectors γ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    act2 γ.1 T ∈ siegelBlockMatrices g r ∧ tau2 (act2 γ.1 T) = act2 (castBlock γ.1) (tau2 T) ∧
      ∀ S : CoordinateFamily r, S.IsSymm → act2 γ.1 (T + idempotent_combination_mul g S) = act2 γ.1 T + idempotent_combination_mul g S := by
  obtain ⟨γ₀, h0, b, c, hc, e⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 _).1 ((rho_inv_mul_rho g r).2.2.1 γ hγ).1
  have e0 : intToRat (castBlock γ.1) = γ₀ := (congrArg castBlock e).trans (((rho_inv_mul_rho g r).1 ℚ).2.2 γ₀ h0 b c).1
  obtain ⟨t1, t2, -, zilber_pink_of_orthogonal_to_both⟩ := (base_ad_cube_mul_vec g r).1 T hT
  have hGammaTauMem : rationalSymplecticAction γ₀ (tau2 T) ∈ siegelProof g := (((routing_lower_bound g).2.2.2 γ₀ h0).2 _ hT.2).1
  have s0 : (local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ₀ * lowerUnit T))).IsSymm := by
    refine IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul ?_ _)) _
    simp only [IsSymm, scaledBoxBudget, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have key : ∀ s : CoordinateFamily r, s.IsSymm → act2 γ.1 (point2 (tau2 T) (lowerUnit T) s) = point2 (rationalSymplecticAction γ₀ (tau2 T)) (toR γ₀ * lowerUnit T + realMatrix b)
      (s + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ₀ * lowerUnit T))) := fun s hs => by
    rw [(routing_lower_bound _).1, e]; exact ((base_ad_cube_mul_vec g r).2.1 _ hT.2 _ s hs).2.2.2.2 γ₀ h0 b c hc
  have hKeyEq := key _ t2
  rw [t1] at hKeyEq
  obtain ⟨u1, hUpperBound, hLowerBound, u4, -⟩ := (base_ad_cube_mul_vec g r).2.1 _ hGammaTauMem (toR γ₀ * lowerUnit T + realMatrix b) _ (t2.add s0)
  rw [← hKeyEq] at u1 hUpperBound hLowerBound u4
  refine ⟨u1, by rw [hUpperBound, (routing_lower_bound g).1, e0], fun S hS => ?_⟩
  rw [zilber_pink_of_orthogonal_to_both, key _ (t2.add hS), ((base_ad_cube_mul_vec g r).1 _ u1).2.2.2, hUpperBound, hLowerBound, u4, add_right_comm]

theorem exists_projected_hom (rho_inv_mul_rho : JacobiGroupLiftStatement) {Γ : Type} [Group Γ] (ρ : Γ →* SubFamily (g + r)) (h : ∀ γ, FixesLowVectors (ρ γ)) :
    ∃ π : Γ →* SubFamily g, ∀ γ, (π γ).1 = castBlock (ρ γ).1 := by
  choose π b c h1 h2 using fun γ => ((rho_inv_mul_rho g r).2.2.1 _ (h γ)).2
  have tm : ∀ {G : ℕ} (A B : MatrixFamily G ℤ), intToRat (A * B) = intToRat A * intToRat B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have sp : ∀ δ : SubFamily g, intToRat δ.1 ∈ symplecticGroup (Fin g) ℚ := fun δ => SymplecticGroup.map_mem δ.2 (Int.castRingHom ℚ)
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_), h1⟩
  have e1 : intToRat (ρ (γ * δ)).1 = intToRat (ρ γ).1 * intToRat (ρ δ).1 := by rw [map_mul]; exact tm _ _
  rw [h2, h2, h2, (((rho_inv_mul_rho g r).1 ℚ).2.2 _ (sp _) _ _).2.1] at e1
  have e2 := congrArg castBlock e1
  rw [(((rho_inv_mul_rho g r).1 ℚ).2.2 _ (sp _) _ _).1, (((rho_inv_mul_rho g r).1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1, ← tm] at e2
  exact e2

theorem up_mem_iff_imaginary_part_pos_def (base_ad_cube_mul_vec : MixedCoordinateStatement) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (lam : ℝ) :
    up lam T ∈ siegelProof (g + r) ↔ ((hSignSq T).map im + lam • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨-, t2, -, zilber_pink_of_orthogonal_to_both⟩ := (base_ad_cube_mul_vec g r).1 T hT
  rw [((base_ad_cube_mul_vec g r).1 _ (up_mem_mixed hT lam)).2.2.1, up, zilber_pink_of_orthogonal_to_both, ((base_ad_cube_mul_vec g r).2.1 (tau2 T) hT.2 _ _ (t2.add (isSymm_smul_one _))).2.2.2.1]
  congr! 1
  ext i j
  by_cases e : i = j <;> simp [e]

theorem sq_le_of_imag_bound (l1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {B : ℝ} (hB : Control B (hcLe2 τ)) (x : Fin g → ℝ) (a : Fin g) :
    x a ^ 2 ≤ B * (x ⬝ᵥ τ.map im *ᵥ x) := by
  have := (coord_sq_le_hodge_form l1 τ h B hB (Sum.elim (τ.map re *ᵥ x) x) (.inr a)).2
  rwa [hodge_form_eq_sum_squares τ h.1, sub_self, zero_dotProduct, zero_add] at this
theorem append_zero_quadratic_form (T : CoordinateFamily (g + r)) (x : Fin g → ℝ) :
    Fin.append x (0 : Fin r → ℝ) ⬝ᵥ T.map im *ᵥ Fin.append x 0 = x ⬝ᵥ (tau2 T).map im *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_add, tau2]
theorem up_succ_quadratic_form (lam : ℝ) (T : CoordinateFamily (g + r)) (x : Fin (g + r) → ℝ) : x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x =
    x ⬝ᵥ (up lam T).map im *ᵥ x + ∑ j, x (Fin.natAdd g j) ^ 2 := by
  have : (up (lam + 1) T).map im = (up lam T).map im + diagonal (Fin.append (0 : Fin g → ℝ) fun _ => 1) := by
    refine matrix_ext_of_blocks2 (fun i b => by simp [up, diagonal_apply]) (fun i b => ?_) fun i j => ?_
    · by_cases e : b = Fin.castAdd r i <;> simp [up, diagonal_apply, e]
    · by_cases e : i = j <;> simp [up, diagonal_apply, e, add_assoc]
  rw [this, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, sq]
def upImagPosSemidef (lam : ℝ) (T : CoordinateFamily (g + r)) : Prop := ∀ x : Fin (g + r) → ℝ, 0 ≤ x ⬝ᵥ (up lam T).map im *ᵥ x
theorem upImagPosSemidef_of_mem {lam : ℝ} {T : CoordinateFamily (g + r)} (h : up lam T ∈ siegelProof (g + r)) : upImagPosSemidef lam T := fun x => by
  simpa using h.2.posSemidef.dotProduct_mulVec_nonneg x
theorem append_castAdd_eq_sub (x : Fin (g + r) → ℝ) : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) =
    x - Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp
theorem up_add_one_mem {lam : ℝ} {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (h : upImagPosSemidef lam T) : up (lam + 1) T ∈ siegelProof (g + r) := by
  have hs := (up_mem_mixed hT (lam + 1)).1
  refine ⟨hs, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (hs.map im)) fun x hx => ?_⟩
  rw [star_trivial]
  by_cases e : ∀ j, x (Fin.natAdd g j) = 0
  · have e1 : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) = x := by
      funext a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [e]
    rw [← e1, append_zero_quadratic_form, up, tau_add_corner]
    have := hT.2.2.dotProduct_mulVec_pos (x := fun i => x (Fin.castAdd r i)) fun e2 => hx (by
      funext a
      exact Fin.addCases (fun i => congrFun e2 i) (fun i => e i) a)
    rwa [star_trivial] at this
  · push Not at e
    obtain ⟨j, hj⟩ := e
    rw [up_succ_quadratic_form]
    exact add_pos_of_nonneg_of_pos (h x)
      (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩)
theorem inverse_imag_bound_of_succ (l1 : coefficientNorm2) {lam B M : ℝ} {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (h : upImagPosSemidef lam T) (h0 : 0 ≤ B) (h1 : 0 ≤ M)
    (hB : Control B (hcLe2 (tau2 T))) (hM : Control M ((up (lam + 1) T).map im)) :
    Control (1 + B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M)))) ((up (lam + 1) T).map im)⁻¹ := by
  have hQ := up_add_one_mem hT h
  refine inv_bound_of_coord_sq_le hQ.2 (by positivity) fun x a => ?_
  have q0 := upImagPosSemidef_of_mem hQ
  have a1 : ∀ j, x (Fin.natAdd g j) ^ 2 ≤ x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x := fun j => by
    rw [up_succ_quadratic_form]
    exact le_add_of_nonneg_of_le (h x)
      (Finset.single_le_sum (f := fun j => x (Fin.natAdd g j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have a2 := quadratic_form_le_of_entry_bounds hM (x := Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) fun b =>
    Fin.addCases (fun i => by simpa using q0 x) (fun j => by simpa using a1 j) b
  have a3 := append_zero_quadratic_form (up (lam + 1) T) fun i => x (Fin.castAdd r i)
  have hQAppend := q0 (x + Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j))
  have hQAtX := q0 x
  rw [append_castAdd_eq_sub, show tau2 (up (lam + 1) T) = tau2 T from tau_add_corner _ _] at a3
  rw [Fintype.card_fin] at a2
  generalize (up (lam + 1) T).map im = Q at a1 a2 a3 hQAppend hQAtX ⊢
  generalize (Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) = y at a2 a3 hQAppend
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a3 hQAppend
  have hScaledQuadNonneg : 0 ≤ B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) := by positivity
  refine Fin.addCases (fun i => ?_) (fun j => by linarith [a1 j]) a
  have a7 := sq_le_of_imag_bound l1 (show tau2 T ∈ siegelProof g from hT.2) hB (fun i => x (Fin.castAdd r i)) i
  have hScaledQuadLe := mul_le_mul_of_nonneg_left (show (fun i => x (Fin.castAdd r i)) ⬝ᵥ (tau2 T).map im *ᵥ (fun i => x (Fin.castAdd r i))
    ≤ (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) by linarith) h0
  linarith

section
variable {ι : Type} {B : ι → ℝ} (hB : ∀ i, 2 ≤ B i)
theorem BoundedEntries.of_entrywise_bound {m n E : Type} [NormedRing E] {F : ι → Matrix m n E} {K : ι → ℝ} (h : NormBoundedByPower B K) (e : ∀ i, Control (K i) (F i)) :
    BoundedEntries B F := fun p q => h.of_le2 fun i => (e i p q).trans (le_abs_self _)
theorem BoundedEntries.map_re {m n : Type} {F : ι → Matrix m n ℂ} (h : BoundedEntries B F) : BoundedEntries B fun i => (F i).map re := h.map abs_re_le_norm
theorem BoundedEntries.map_im {m n : Type} {F : ι → Matrix m n ℂ} (h : BoundedEntries B F) : BoundedEntries B fun i => (F i).map im := h.map abs_im_le_norm
theorem BoundedEntries.local_rules {m n : Type} {F : ι → Matrix m n ℝ} (h : BoundedEntries B F) : BoundedEntries B fun i => local_rules (F i) := h.map fun x => (norm_real x).le
include hB
theorem NormBoundedByPower.base7 : NormBoundedByPower B B := NormBoundedByPower.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i))).le
theorem BoundedEntries.hcLe2 {τ : ι → CoordinateFamily g} (h : BoundedEntries B τ) (h' : BoundedEntries B fun i => ((τ i).map Complex.im)⁻¹) : BoundedEntries B fun i => hcLe2 (τ i) :=
  BoundedEntries.from_blocks (h.map_re.mul hB h') (h.map_im.add hB ((h.map_re.mul hB h').mul hB h.map_re)).neg2 h' (h'.mul hB h.map_re).neg2
theorem BoundedEntries.grid_corner_smul_one {c : ι → ℂ} (h : NormBoundedByPower B c) : BoundedEntries B fun i => idempotent_combination_mul g (c i • (1 : CoordinateFamily r)) :=
  (BoundedEntries.from_blocks (BoundedEntries.const hB 0) (BoundedEntries.const hB 0) (BoundedEntries.const hB 0) fun p q => h.mul (NormBoundedByPower.const hB ((1 : CoordinateFamily r) p q))).sub' _ _
theorem BoundedEntries.exists_point5 {τ : ι → CoordinateFamily g} (h : ∀ i, τ i ∈ siegelProof g ∧ Control (B i) (Siegel2.hcLe2 (τ i))) : BoundedEntries B τ :=
  BoundedEntries.of_entrywise_bound ((NormBoundedByPower.const hB ((g : ℝ) + 1)).mul ((NormBoundedByPower.base7 hB).pow hB 2)) fun i =>
    entryBound_period _ (h i).1 _ (one_le_two.trans (hB i)) (h i).2
end

theorem pow_bound_le_counting_bound (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) : ShiftedMatrixEquivarianceAndBounds := by
  intro g r
  let ι := {x : ℝ × Point3 (g + r) × ℝ // x.2.1 ∈ heightSubmodule (g + r) ∧ 2 ≤ x.2.2 ∧ |x.1| ≤ x.2.2 ∧ Control x.2.2 (imagPartMatrix x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → CoordinateFamily (g + r) := fun i => imaginaryCornerShift i.1.1 i.1.2.1
  have p1 : BoundedEntries B T := (BoundedEntries.exists_point5 hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (BoundedEntries.grid_corner_smul_one hB (NormBoundedByPower.self fun i => by simpa using i.2.2.2.1))
  have p2 : BoundedEntries B fun i => tau2 (T i) := p1.sub' _ _
  have hStep16 : BoundedEntries B fun i => ((tau2 (T i)).map im)⁻¹ := BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i => by
    rw [show tau2 (T i) = tau2 (sym i.1.2.1) from tau_add_corner _ _]
    refine inv_bound_of_coord_sq_le (mem_mixed_of_mem_siegel i.2.1).2.2 (zero_le_two.trans (hB i)) fun x a => ?_
    have := sq_le_of_imag_bound l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [append_zero_quadratic_form, Fin.append_left] at this
  have hLowerBounded : BoundedEntries B fun i => traceOrthogonalCenter (T i) := p1.sub' _ _
  have hUnitBounded : BoundedEntries B fun i => lowerUnit (T i) := by
    rintro (p | p) q
    exacts [(hLowerBounded.map_re.sub2 hB (p2.map_re.mul hB (hStep16.mul hB hLowerBounded.map_im))) p q, (hStep16.mul hB hLowerBounded.map_im).neg2 p q]
  have hBudgetBounded : BoundedEntries B fun i => local_rules (lowerUnit (T i)).toRows₂ := BoundedEntries.local_rules fun p q => hUnitBounded (.inr p) q
  have hSubspaceBounded : BoundedEntries B fun i => hSignSq (T i) := (p1.sub' _ _).add hB (((hBudgetBounded.translateWitt.mul hB hLowerBounded).add hB (hLowerBounded.translateWitt.mul hB hBudgetBounded)).smul hB _)
  obtain ⟨c, hc⟩ := (BoundedEntries.from_blocks (BoundedEntries.from_blocks p1 (BoundedEntries.const hB 0) (BoundedEntries.const hB 0) hSubspaceBounded) (BoundedEntries.const hB 0) (BoundedEntries.const hB 0)
    (BoundedEntries.from_cols2 (p2.hcLe2 hB hStep16).local_rules hUnitBounded.local_rules)).rowSchedule hB
  refine ⟨c, fun lam w hw => ⟨add_corner_mem_mixed (mem_mixed_of_mem_siegel hw) (isSymm_smul_one _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [imaginaryCornerShift, imaginaryCornerShift, sym_action_eq hSum8 γ w hw, (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hγ (mem_mixed_of_mem_siegel hw)).2.2 _ (isSymm_smul_one _)]
  · have := hc ⟨(lam, w, B), hw, h1, h2, h3⟩
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem toSubmodule_blocks_apply {R : Type} [Field R] (c : R) (a : MatrixFamily g R) (v : MixedShimura2.IsPowerProductForm g r R) (S : ReducedFourVertexData r R) :
    (∀ p q, toSubmodule2 c a v S (e3 g r (.inl p)) (e3 g r (.inl q)) = a p q) ∧
    (∀ p q, toSubmodule2 c a v S (e3 g r (.inl p)) (e3 g r (.inr (.inr q))) = v p q) ∧
    ∀ p q, toSubmodule2 c a v S (e3 g r (.inr (.inl p))) (e3 g r (.inr (.inr q))) = S p q := by
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩ <;> simp [toSubmodule2, matrixBlock]

theorem exists_pow_bound_up_succ (l1 : coefficientNorm2) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ siegelBlockMatrices g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    upImagPosSemidef lam T → Control B (inducedMap T) → Control (B ^ c) (hcLe2 (up (lam + 1) T)) := by
  let ι := {x : ℝ × CoordinateFamily (g + r) × ℝ // x.2.1 ∈ siegelBlockMatrices g r ∧ 2 ≤ x.2.2 ∧ |x.1 + 1| ≤ x.2.2 ∧ upImagPosSemidef x.1 x.2.1 ∧ Control x.2.2 (inducedMap x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → CoordinateFamily (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, Control (B i) (toSubmodule2 I (local_rules (hcLe2 (tau2 (T i)))) (I • local_rules (lowerUnit (T i)) - local_rules (hcLe2 (tau2 (T i)) * lowerUnit (T i)))
      ((2 * I) • hSignSq (T i) - (2 : ℂ)⁻¹ • local_rules (scaledBoxBudget (lowerUnit (T i)) (hcLe2 (tau2 (T i)) * lowerUnit (T i))))) := fun i =>
    (hPullData g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have hTauBound : ∀ i, Control (B i) (hcLe2 (tau2 (T i))) := fun i p q => by
    have := hg i (e3 g r (.inl p)) (e3 g r (.inl q))
    rw [(toSubmodule_blocks_apply _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : BoundedEntries B fun i => hcLe2 (tau2 (T i)) := BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) hTauBound
  have p2 : BoundedEntries B fun i => tau2 (T i) := BoundedEntries.exists_point5 hB fun i => ⟨i.2.1.2, hTauBound i⟩
  have hStep16 : BoundedEntries B fun i => lowerUnit (T i) := BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (e3 g r (.inl p)) (e3 g r (.inr (.inr q))))
    rw [(toSubmodule_blocks_apply _ _ _ _).2.1] at this
    simpa [local_rules] using this
  have hLowerBounded : BoundedEntries B fun i => (2 * I) • hSignSq (T i) - (2 : ℂ)⁻¹ • local_rules (scaledBoxBudget (lowerUnit (T i)) (hcLe2 (tau2 (T i)) * lowerUnit (T i))) :=
    BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i p q => by
      have := hg i (e3 g r (.inr (.inl p))) (e3 g r (.inr (.inr q)))
      rwa [(toSubmodule_blocks_apply _ _ _ _).2.2] at this
  have hUnitBounded := p1.mul hB hStep16
  have hBudgetBounded : BoundedEntries B fun i => scaledBoxBudget (lowerUnit (T i)) (hcLe2 (tau2 (T i)) * lowerUnit (T i)) :=
    ((hUnitBounded.translateWitt.mul hB (BoundedEntries.const hB _)).mul hB hStep16).sub2 hB ((hStep16.translateWitt.mul hB (BoundedEntries.const hB _)).mul hB hUnitBounded)
  have hSubspaceBounded : BoundedEntries B fun i => hSignSq (T i) := ((hLowerBounded.add hB (hBudgetBounded.local_rules.smul hB (2 : ℂ)⁻¹)).smul hB (2 * I)⁻¹).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have hTauMulLowerBound : BoundedEntries B fun i => periodGraphQuotient (tau2 (T i)) * local_rules (lowerUnit (T i)) := (BoundedEntries.from_cols2 (BoundedEntries.const hB 1) p2.neg2).mul hB hStep16.local_rules
  have hLowerRowsBound : BoundedEntries B fun i => local_rules (lowerUnit (T i)).toRows₂ := BoundedEntries.local_rules fun p q => hStep16 (.inr p) q
  have hModelBound : BoundedEntries B fun i => point2 (tau2 (T i)) (lowerUnit (T i)) (hSignSq (T i)) :=
    (BoundedEntries.from_blocks p2 hTauMulLowerBound hTauMulLowerBound.translateWitt (hSubspaceBounded.sub2 hB (((hLowerRowsBound.translateWitt.mul hB hTauMulLowerBound).add hB (hTauMulLowerBound.translateWitt.mul hB hLowerRowsBound)).smul hB _))).sub' _ _
  have hUpBound : BoundedEntries B fun i => up (i.1.1 + 1) (T i) := (hModelBound.congr fun i => ((base_ad_cube_mul_vec g r).1 _ i.2.1).1.symm).add hB
    (BoundedEntries.grid_corner_smul_one hB (NormBoundedByPower.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  obtain ⟨c, hc⟩ := hUpBound.map_im.rowSchedule hB
  have hInvImUpBound : BoundedEntries B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := BoundedEntries.of_entrywise_bound
    ((NormBoundedByPower.const hB 1).add hB ((NormBoundedByPower.base7 hB).mul ((NormBoundedByPower.const hB 2).add hB ((NormBoundedByPower.const hB 2).mul ((NormBoundedByPower.const hB _).mul
      ((NormBoundedByPower.const hB _).mul ((NormBoundedByPower.base7 hB).pow hB c))))))) fun i =>
    inverse_imag_bound_of_succ l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i)) (pow_nonneg (zero_le_two.trans (hB i)) c) (hTauBound i) (hc i)
  obtain ⟨c', hc'⟩ := (hUpBound.hcLe2 hB hInvImUpBound).rowSchedule hB
  exact ⟨c', fun T h1 lam B h2 h3 h4 h5 => hc' ⟨(lam, T, B), h1, h2, h3, h4, h5⟩⟩

end MixedShimura2.Special2
