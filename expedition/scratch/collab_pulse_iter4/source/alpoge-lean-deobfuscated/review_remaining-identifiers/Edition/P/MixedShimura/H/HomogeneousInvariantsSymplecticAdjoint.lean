/- Reading edition
Defines homogeneous polynomial functions on matrices, proves closure properties, shows
invariant ones rescale predictably, and introduces the symplectic adjoint x ↦ −J xᵀ J as
an anti-multiplicative unital map.
-/

import P.MixedShimura.A.AnalyticSubalgebrasAndExponentialGrowth
import P.MixedShimura.U.UnipotentConjugationFrames
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

section
variable {G : ℕ} {m n k : Type}
def Hom (e : ℕ) (F : MatrixFamily G ℂ → ℂ) : Prop :=
  ∃ Φ : MvPolynomial (hNLeMul3 G × hNLeMul3 G) ℂ, Φ.IsHomogeneous e ∧ ∀ c : MatrixFamily G ℂ, eval (fun x => c x.1 x.2) Φ = F c
theorem hom_const (a : ℂ) : Hom 0 fun _ : MatrixFamily G ℂ => a :=
  ⟨_, MvPolynomial.isHomogeneous_C _ a, fun _ => MvPolynomial.eval_C _⟩
theorem hom_entry (i j : hNLeMul3 G) : Hom 1 fun c : MatrixFamily G ℂ => c i j :=
  ⟨_, MvPolynomial.isHomogeneous_X _ (i, j), fun _ => MvPolynomial.eval_X _⟩
theorem Hom.mul {e e' : ℕ} {F F' : MatrixFamily G ℂ → ℂ} (h : Hom e F) (h' : Hom e' F') : Hom (e + e') fun c => F c * F' c :=
  let ⟨_, a, b⟩ := h
  let ⟨_, a', b'⟩ := h'
  ⟨_, a.mul a', fun c => by rw [map_mul, b, b']⟩
theorem hom_sum [Fintype m] {e : ℕ} {F : m → MatrixFamily G ℂ → ℂ} (h : ∀ i, Hom e (F i)) : Hom e fun c => ∑ i, F i c := by
  choose Φ a b using h
  exact ⟨_, MvPolynomial.IsHomogeneous.sum Finset.univ Φ e fun i _ => a i, fun c => by simp only [map_sum, b]⟩
def homogMatrixMap (e : ℕ) (F : MatrixFamily G ℂ → Matrix m n ℂ) : Prop := ∀ i j, Hom e fun c => F c i j
theorem homogMatrix_const (a : Matrix m n ℂ) : homogMatrixMap 0 fun _ : MatrixFamily G ℂ => a := fun _ _ => hom_const _
theorem homogMatrixMap.mul [Fintype n] {e e' : ℕ} {F : MatrixFamily G ℂ → Matrix m n ℂ} {F' : MatrixFamily G ℂ → Matrix n k ℂ} (h : homogMatrixMap e F)
    (h' : homogMatrixMap e' F') : homogMatrixMap (e + e') fun c => F c * F' c := fun i j => hom_sum fun l => (h i l).mul (h' l j)
theorem homogMatrixMap.ratio_scalar_descends {e : ℕ} {F : MatrixFamily G ℂ → MatrixFamily g ℂ} (h : homogMatrixMap e F) (p : MatrixFamily g ℂ →ₗ[ℂ] MatrixFamily g ℂ) :
    homogMatrixMap e fun c => p (F c) := fun i j => by
  have h1 := hom_sum fun a : SymplecticIndex g × SymplecticIndex g => (h a.1 a.2).mul (hom_const (p (single a.1 a.2 1) i j))
  convert h1 using 2 with c
  beta_reduce
  rw [apply_eq_sum_single p, Matrix.sum_apply]
  rfl
variable {Γ : Subgroup (SubFamily G)} {𝒵 : Set (MatrixFamily G ℂ × ℂ)}
theorem invariant_homog_scaling (C : IsModularEqualityLocus Γ 𝒵) (e : ℕ) {F : MatrixFamily G ℂ → ℂ} (h : Hom (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * repMatrix ℂ γ) = F z.1) :
    ∀ z ∈ 𝒵, F z.1 = z.2 ^ (2 * e) * F 1 ∧ (z.2 ≠ 0 → F (z.2⁻¹ • z.1) = F 1) := by
  obtain ⟨Φ, a, b⟩ := h
  intro z hz
  have h1 := C e Φ a (fun z hz γ hγ => by rw [b, b, hi z hz γ hγ]) z hz
  rw [b, b] at h1
  refine ⟨h1, fun h0 => ?_⟩
  rw [← b, show eval (fun x => (z.2⁻¹ • z.1) x.1 x.2) Φ = _ from eval_smul_of_is_homogeneous2 a z.2⁻¹ fun x => z.1 x.1 x.2, b, h1,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
theorem invariant_homog_rescaled_eq_one (C : IsModularEqualityLocus Γ 𝒵) (e : ℕ) {F : MatrixFamily G ℂ → Matrix m n ℂ} (h : homogMatrixMap (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * repMatrix ℂ γ) = F z.1) {z : MatrixFamily G ℂ × ℂ} (hz : z ∈ 𝒵) (h0 : z.2 ≠ 0) :
    F (z.2⁻¹ • z.1) = F 1 :=
  Matrix.ext fun i j => (invariant_homog_scaling C e (h i j) (fun z hz γ hγ => by rw [hi z hz γ hγ]) z hz).2 h0
end

theorem topBlock_apply {R : Type} (A : MatrixFamily (g + r) R) (x y : SymplecticIndex g) : castBlock A x y = A (e3 g r (.inl x)) (e3 g r (.inl y)) := by
  rcases x with x | x <;> rcases y with y | y <;> rfl
theorem principal_block_mul_of_off_blocks_zero {c γ : MatrixFamily (g + r) ℂ} (h : ∀ x j, c (e3 g r (.inl x)) (.inl (Fin.natAdd g j)) = 0)
    (h' : ∀ j y, γ (e3 g r (.inr (.inr j))) (e3 g r (.inl y)) = 0) : castBlock (c * γ) = castBlock c * castBlock γ := by
  ext x y
  have h1 : ∀ j, c (e3 g r (.inl x)) (e3 g r (.inr (.inl j))) = 0 := h x
  rw [topBlock_apply, Matrix.mul_apply, Matrix.mul_apply, ← (e3 g r).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type (α₁ := Fin r)]
  simp only [h1, h', zero_mul, mul_zero, Finset.sum_const_zero, add_zero, topBlock_apply]
def symplecticAdjoint (x : MatrixFamily g ℂ) : MatrixFamily g ℂ := -J (Fin g) ℂ * xᵀ * J (Fin g) ℂ
theorem symplecticAdjoint_mul (x y : MatrixFamily g ℂ) : symplecticAdjoint (x * y) = symplecticAdjoint y * symplecticAdjoint x := by
  simp only [symplecticAdjoint, transpose_mul, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (J (Fin g) ℂ) (J (Fin g) ℂ), J_squared, Matrix.one_mul, neg_neg]
theorem symplecticAdjoint_one : symplecticAdjoint (1 : MatrixFamily g ℂ) = 1 := by
  rw [symplecticAdjoint, transpose_one, Matrix.mul_one, Matrix.neg_mul, J_squared, neg_neg]

theorem compatible_symplectic_from_inputs_proof : CompatibleSymplecticFromInputs := by
  intro _ hProjHyp hDecompHyp g r Γ 𝒵 𝔫 τ C hn hΓ z hz h0
  obtain ⟨nd, p, hp⟩ := trace_form_nondegenerate_and_projection hProjHyp hn
  have ne : ∀ (x : SymplecticIndex g) (j : Fin r), e3 g r (.inl x) ≠ .inl (Fin.natAdd g j) := fun x j h =>
    Sum.inl_ne_inr ((e3 g r).injective (a₂ := .inr (.inl j)) h)
  have col : ∀ γ ∈ Γ, ∀ j i, repMatrix ℂ γ i (.inl (Fin.natAdd g j)) = (1 : MatrixFamily (g + r) ℂ) i (.inl (Fin.natAdd g j)) := by
    intro γ hγ j i
    have h1 := congrFun ((hΓ γ hγ).1 j) i
    rw [low, mulVec_single_one, col_apply, Pi.single_apply] at h1
    rw [repMatrix, map_apply, h1, one_apply, apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]
  have row : ∀ γ ∈ Γ, (∀ j y, repMatrix ℂ γ (e3 g r (.inr (.inr j))) (e3 g r (.inl y)) = 0) ∧
      symplecticAdjoint (castBlock (repMatrix ℂ γ)) * castBlock (repMatrix ℂ γ) = 1 := by
    intro γ hγ
    obtain ⟨-, γ₀, b, c, hDecompProp, hDecompSpec⟩ := (hDecompHyp g r).2.2.1 γ (hΓ γ hγ).1
    refine ⟨fun j y => ?_, ?_⟩
    · rw [← toC_intMatrix_eq_cast, hDecompSpec]
      simp [MixedShimura2.toC, jacobiBlockMatrix, matrixBlock]
    · rw [show castBlock (repMatrix ℂ γ) = repMatrix ℂ γ₀ by rw [repMatrix, repMatrix, hDecompProp]; rfl, symplecticAdjoint, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (repMatrix ℂ γ₀)ᵀ, SymplecticGroup.mem_iff'.1 (arithmetic_matrix_mem_symplectic_group ℂ γ₀), Matrix.neg_mul, J_squared, neg_neg]
  have sq := fun j i => invariant_homog_scaling C 1 ((hom_entry i (.inl (Fin.natAdd g j))).mul (hom_entry i (.inl (Fin.natAdd g j))))
    fun z _ γ hγ => by
      have h1 : (z.1 * repMatrix ℂ γ) i (.inl (Fin.natAdd g j)) = z.1 i (.inl (Fin.natAdd g j)) := by
        conv_rhs => rw [← Matrix.mul_one z.1]
        simp only [Matrix.mul_apply, col γ hγ]
      rw [h1]
  have pm : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, castBlock (z.1 * repMatrix ℂ γ) = castBlock z.1 * castBlock (repMatrix ℂ γ) := fun z hz γ hγ =>
    principal_block_mul_of_off_blocks_zero (fun x j => by
      have h1 := (sq j (e3 g r (.inl x)) z hz).1
      rw [one_apply_ne (ne x j), mul_zero, mul_zero] at h1
      exact mul_self_eq_zero.1 h1) (row γ hγ).1
  have hp1 : homogMatrixMap 1 fun c : MatrixFamily (g + r) ℂ => castBlock c := fun i j => hom_entry _ _
  have hInvMapProp : homogMatrixMap 1 fun c : MatrixFamily (g + r) ℂ => symplecticAdjoint (castBlock c) :=
    ((homogMatrix_const _).mul (e' := 1) fun i j => hp1 j i).mul (homogMatrix_const _)
  have hCentralizerProp : ∀ y : MatrixFamily g ℚ, (∀ a ∈ 𝔫, y * a = a * y) →
      castBlock (z.2⁻¹ • z.1) * MixedShimura2.toC y * symplecticAdjoint (castBlock (z.2⁻¹ • z.1)) = MixedShimura2.toC y := fun y hy => by
    have h1 := invariant_homog_rescaled_eq_one C 1 ((hp1.mul (homogMatrix_const (MixedShimura2.toC y))).mul hInvMapProp) (fun z hz γ hγ => by
      rw [pm z hz γ hγ, symplecticAdjoint_mul, Matrix.mul_assoc (castBlock z.1), (hΓ γ hγ).2.1 y hy, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (castBlock (repMatrix ℂ γ)), mul_eq_one_comm.1 (row γ hγ).2, Matrix.mul_one]) hz h0
    rwa [principal_block_one, symplecticAdjoint_one, Matrix.one_mul, Matrix.mul_one] at h1
  have hConjActionProp : ∀ y : MatrixFamily g ℂ, castBlock (z.2⁻¹ • z.1) * p (symplecticAdjoint (castBlock (z.2⁻¹ • z.1)) * y * castBlock (z.2⁻¹ • z.1)) *
      symplecticAdjoint (castBlock (z.2⁻¹ • z.1)) = p y := fun y => by
    have h1 := invariant_homog_rescaled_eq_one C 2 ((hp1.mul (((hInvMapProp.mul (homogMatrix_const y)).mul hp1).ratio_scalar_descends p)).mul hInvMapProp) (fun z hz γ hγ => by
      have hLeftInv := (row γ hγ).2
      have hRightInv := mul_eq_one_comm.1 hLeftInv
      have hMapInvEq : castBlock (repMatrix ℂ γ⁻¹) = symplecticAdjoint (castBlock (repMatrix ℂ γ)) := (left_inv_eq_right_inv hLeftInv (by
        rw [← principal_block_mul_of_off_blocks_zero (fun x j => by rw [col γ hγ, one_apply_ne (ne x j)]) (row _ (Γ.inv_mem hγ)).1, ← cast_mul7,
          mul_inv_cancel, cast_one4, principal_block_one])).symm
      have f1 := (hΓ γ hγ).2.2
      have f2 := (hΓ _ (Γ.inv_mem hγ)).2.2
      rw [hMapInvEq, Matrix.inv_eq_right_inv hLeftInv] at f2
      rw [Matrix.inv_eq_right_inv hRightInv] at f1
      rw [pm z hz γ hγ, symplecticAdjoint_mul]
      generalize symplecticAdjoint (castBlock (repMatrix ℂ γ)) = x' at *
      generalize castBlock (repMatrix ℂ γ) = x at *
      have e : ∀ Y, p (x' * Y * x) = x' * p Y * x := fun Y =>
        sub_eq_zero.1 (nd _ (sub_mem (hp _).1 (f2 _ (hp Y).1)) fun Z hZ => by
          have t1 := (hp (x' * Y * x)).2 Z hZ
          have t2 := (hp Y).2 _ (f1 Z hZ)
          rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm] at t2
          simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc] at t1 t2 ⊢
          linear_combination t2 - t1)
      rw [show x' * symplecticAdjoint (castBlock z.1) * y * (castBlock z.1 * x) = x' * (symplecticAdjoint (castBlock z.1) * y * castBlock z.1) * x by
        simp only [Matrix.mul_assoc], e]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x x', hRightInv, Matrix.one_mul]) hz h0
    rwa [principal_block_one, symplecticAdjoint_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at h1
  have hOneProp := hCentralizerProp 1 fun a _ => by rw [Matrix.one_mul, Matrix.mul_one]
  rw [toC_one, Matrix.mul_one] at hOneProp
  have hMulEqOneComm := mul_eq_one_comm.1 hOneProp
  refine ⟨SymplecticGroup.mem_iff.2 ?_, fun j => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · have h1 : homogMatrixMap 1 fun c : MatrixFamily (g + r) ℂ => c := hom_entry
    have h2 := invariant_homog_rescaled_eq_one C 1 (F := fun c => c * J (Fin (g + r)) ℂ * cᵀ)
      ((h1.mul (homogMatrix_const _)).mul (e' := 1) fun i j => h1 j i) (fun z _ γ _ => by
        conv_rhs => rw [← SymplecticGroup.mem_iff.1 (arithmetic_matrix_mem_symplectic_group ℂ γ)]
        simp only [transpose_mul, Matrix.mul_assoc]) hz h0
    rwa [transpose_one, Matrix.mul_one, Matrix.one_mul] at h2
  · have h1 := fun i => (sq j i z hz).2 h0
    have h2 := h1 (.inl (Fin.natAdd g j))
    rw [one_apply_eq, mul_self_eq_mul_self_iff] at h2
    generalize z.2⁻¹ • z.1 = c at h1 h2
    have h3 : ∀ i, i ≠ .inl (Fin.natAdd g j) → c i (.inl (Fin.natAdd g j)) = 0 := fun i hi => by
      have h4 := h1 i
      rw [one_apply_ne hi, mul_zero] at h4
      exact mul_self_eq_zero.1 h4
    refine h2.imp (fun h => funext fun i => ?_) fun h => funext fun i => ?_ <;>
    · by_cases hi : i = .inl (Fin.natAdd g j)
      · simp [low, hi, h]
      · simp [low, hi, h3 i hi]
  · conv_rhs => rw [← hCentralizerProp y hy, Matrix.mul_assoc, hMulEqOneComm, Matrix.mul_one]
  · have h1 := hConjActionProp (castBlock (z.2⁻¹ • z.1) * a * symplecticAdjoint (castBlock (z.2⁻¹ • z.1)))
    have h2 : p a = a := (sub_eq_zero.1 (nd _ (sub_mem ha (hp a).1) (hp a).2)).symm
    rw [Matrix.inv_eq_right_inv hOneProp]
    generalize symplecticAdjoint (castBlock (z.2⁻¹ • z.1)) = x' at *
    generalize castBlock (z.2⁻¹ • z.1) = x at *
    rw [show x' * (x * a * x') * x = a by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x' x, hMulEqOneComm, Matrix.one_mul, Matrix.mul_one], h2] at h1
    rw [h1]
    exact (hp _).1

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
