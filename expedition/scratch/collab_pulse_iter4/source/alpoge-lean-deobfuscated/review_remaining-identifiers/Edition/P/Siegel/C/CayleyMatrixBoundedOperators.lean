/- Reading edition
Develops endomorphisms that scale an approach bound by a constant, proves closure under
algebra operations, and studies a block Cayley matrix built from τ that squares to minus
one and is infinitesimally symplectic.
-/

import P.Siegel.K.KroneckerAdjointActionAndEntryBounds
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.IntegerRelationBound
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open Siegel2.uniformHeightOrSubspace.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section hbMem
variable {R : Type} [NormedCommRing R] [NormOneClass R]
def IsCheapDecodable (K : ℝ) (E : Module.End R (TensorMatrix g R)) : Prop := ∀ μ y, Control μ y → Control (K * μ) (E y)
omit [NormOneClass R] in
theorem IsCheapDecodable.mono {K K' : ℝ} {E : Module.End R (TensorMatrix g R)} (h : IsCheapDecodable K E) (hK : K ≤ K') : IsCheapDecodable K' E :=
  fun μ y hy p q => (h μ y hy p q).trans (mul_le_mul_of_nonneg_right hK ((norm_nonneg _).trans (hy p q)))
omit [NormOneClass R] in
theorem IsCheapDecodable.mul {K K' : ℝ} {E E' : Module.End R (TensorMatrix g R)} (h : IsCheapDecodable K E) (h' : IsCheapDecodable K' E') : IsCheapDecodable (K * K') (E * E') :=
  fun μ y hy => by rw [mul_assoc]; exact h _ _ (h' μ y hy)
omit [NormOneClass R] in
theorem IsCheapDecodable.add {K K' : ℝ} {E E' : Module.End R (TensorMatrix g R)} (h : IsCheapDecodable K E) (h' : IsCheapDecodable K' E') : IsCheapDecodable (K + K') (E + E') :=
  fun μ y hy => by rw [add_mul]; exact isLinearApproach_add (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem IsCheapDecodable.sub2 {K K' : ℝ} {E E' : Module.End R (TensorMatrix g R)} (h : IsCheapDecodable K E) (h' : IsCheapDecodable K' E') : IsCheapDecodable (K + K') (E - E') :=
  fun μ y hy => by rw [add_mul]; exact isLinearApproach_sub (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem IsCheapDecodable.smul {K : ℝ} {E : Module.End R (TensorMatrix g R)} (h : IsCheapDecodable K E) (r : R) : IsCheapDecodable (‖r‖ * K) (r • E) :=
  fun μ y hy p q => by
    rw [mul_assoc]
    exact (norm_mul_le r (E y p q)).trans (mul_le_mul_of_nonneg_left (h μ y hy p q) (norm_nonneg _))
omit [NormOneClass R] in
theorem isBoundedEnd_one : IsCheapDecodable 1 (1 : Module.End R (TensorMatrix g R)) := fun μ y hy => by rwa [one_mul]
theorem isBoundedEnd_adjointSquare {a : ℝ} {x : MatrixFamily g R} (h : Control a x) : IsCheapDecodable (4 * Fintype.card (SymplecticIndex g × SymplecticIndex g) * a) (DomainSizeBound x x) :=
  fun μ y hy => bound_mono8 (isLinearApproach_sub (coeff_degree_bound_mul (adMatrix_entryBound_two_mul h) hy) (coeff_degree_bound_mul hy (adMatrix_entryBound_two_mul h))) (le_of_eq (by ring))
end hbMem

theorem isBoundedEnd_cubicShiftProduct {K : ℝ} {E : Module.End ℂ (TensorMatrix g ℂ)} (h : IsCheapDecodable K E) : IsCheapDecodable ((K + 4) ^ 3) (cubicShiftProduct E) := by
  have h0 : IsCheapDecodable (K + 4) E := h.mono (by linarith)
  have h1 : IsCheapDecodable (K + 4) (E - (2 * I) • 1) := (h.sub2 (isBoundedEnd_one.smul _)).mono (by simp; norm_num)
  have h2 : IsCheapDecodable (K + 4) (E - (4 * I) • 1) := (h.sub2 (isBoundedEnd_one.smul _)).mono (by simp)
  exact ((h0.mul h1).mul h2).mono (le_of_eq (by ring))

theorem adjointSquare_commutator {R : Type} [CommRing R] (a b : MatrixFamily g R) :
    DomainSizeBound a a * DomainSizeBound b b - DomainSizeBound b b * DomainSizeBound a a = DomainSizeBound (a * b - b * a) (a * b - b * a) := by
  ext1 y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, pairAd_apply, adMatrix_commutator]
  noncomm_ring
theorem adjointSquare_smul {R : Type} [CommRing R] (r : R) (a : MatrixFamily g R) : DomainSizeBound (r • a) (r • a) = r • DomainSizeBound a a := by
  ext1 y
  simp only [LinearMap.smul_apply, pairAd_apply, adMatrix_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem adjointSquare_complexify (a : MatrixFamily g ℝ) (y : TensorMatrix g ℝ) : DomainSizeBound (toC a) (toC a) (y.map ofReal) = (DomainSizeBound a a y).map ofReal := by
  have h : (adTensor a).map ofReal = adTensor (toC a) := adMatrix_map_ringHom ofRealHom a
  have m : ∀ u v : TensorMatrix g ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal :=
    fun u v => Matrix.map_mul (f := ofRealHom)
  rw [pairAd_apply, pairAd_apply, ← h, ← m, ← m]
  ext p q
  simp

def cayleyBlock (τ : CoordinateFamily g) : MatrixFamily g ℂ := fromBlocks ((-I) • 1) ((2 * I) • τ) 0 (I • 1)

theorem cayleyMatrix_mul_self (τ : CoordinateFamily g) : cayleyBlock τ * cayleyBlock τ = -1 := by
  rw [cayleyBlock, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul, neg_zero]
  congr 1
  · rw [neg_mul_neg, I_mul_I, neg_one_smul]
  · rw [show 2 * I * -I + I * (2 * I) = 0 by ring, zero_smul]
  · rw [I_mul_I, neg_one_smul]

theorem cayleyMatrix_infinitesimallySymplectic {τ : CoordinateFamily g} (h : τ.IsSymm) : IsInfinitesimallySymplectic (cayleyBlock τ) := by
  rw [IsInfinitesimallySymplectic, cayleyBlock, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp [h.eq]

theorem cayleyMatrix_commutator_hodge (l1 : coefficientNorm2) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    cayleyBlock τ * toC (hcLe2 τ) - toC (hcLe2 τ) * cayleyBlock τ = (2 * I) • (toC (hcLe2 τ) - cayleyBlock τ) := by
  obtain ⟨-, hTauSpec, -, -, hc⟩ := (l1 g).1 τ hτ
  have h1 : toC (hcLe2 τ) * fromRows τ (1 : CoordinateFamily g) = I • fromRows τ (1 : CoordinateFamily g) := (hc _).2 rfl
  have h2 : cayleyBlock τ + I • 1 = fromRows τ (1 : CoordinateFamily g) * fromCols (0 : CoordinateFamily g) ((2 * I) • (1 : CoordinateFamily g)) := by
    rw [fromRows_mul_fromCols, cayleyBlock, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp [two_mul, add_smul, Matrix.mul_add]
  have h3 : toC (hcLe2 τ) * (cayleyBlock τ + I • 1) = I • (cayleyBlock τ + I • 1) := by
    rw [h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  have hIndexJ : (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h4 : (toC (hcLe2 τ))ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * toC (hcLe2 τ) = 0 := by
    have := congrArg ofRealHom.mapMatrix (show (hcLe2 τ)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * hcLe2 τ = 0 from hTauSpec)
    rw [map_add, map_mul, map_mul, map_zero] at this
    rw [← hIndexJ]
    exact this
  have h5 : (cayleyBlock τ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * cayleyBlock τ = 0 := cayleyMatrix_infinitesimallySymplectic hτ.1
  have hJSquared : J (Fin g) ℂ * J (Fin g) ℂ = -1 := J_squared _ _
  generalize toC (hcLe2 τ) = a at *
  generalize cayleyBlock τ = b at *
  generalize J (Fin g) ℂ = w at *
  have hAB : a * b = I • (b - a) - 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul] at h3
    rw [smul_sub, eq_sub_of_add_eq h3]
    abel
  have h7 : bᵀ * aᵀ * w = I • (bᵀ * w - aᵀ * w) - w := by
    rw [← transpose_mul, hAB, transpose_sub, transpose_smul, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h4, Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h5] at h7
  have hBA : b * a = I • (a - b) - 1 := by
    have hNegMulEq := congrArg (fun z => -(w * z)) h7
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, hJSquared,
      Matrix.one_mul] at hNegMulEq
    rw [hNegMulEq]
    module
  rw [hAB, hBA]
  module

def EntrywiseDifferentiable {m n : Type} (M : Point3 g → Matrix m n ℂ) : Prop := ∀ p q, Differentiable ℂ fun w => M w p q
theorem EntrywiseDifferentiable.mul {m n k : Type} [Fintype n] {M : Point3 g → Matrix m n ℂ} {N : Point3 g → Matrix n k ℂ} (h : EntrywiseDifferentiable M) (h' : EntrywiseDifferentiable N) :
    EntrywiseDifferentiable fun w => M w * N w := fun p q => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (h p i).mul (h' i q)
theorem holomorphic_sym : EntrywiseDifferentiable (sym : Point3 g → CoordinateFamily g) := fun i j => by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dif_pos h]; exact differentiable_apply _
  · simp only [sym, of_apply, dif_neg h]; exact differentiable_apply _
theorem holomorphic_scalar_cayley : EntrywiseDifferentiable fun w : Point3 g => adTensor (cayleyBlock (sym w)) := by
  have h : EntrywiseDifferentiable fun w : Point3 g => cayleyBlock (sym w) := by
    rintro (i | i) (j | j)
    · exact differentiable_const _
    · exact (holomorphic_sym i j).const_mul (2 * I)
    · exact differentiable_const _
    · exact differentiable_const _
  exact fun p q => ((h p.1 q.1).mul_const _).sub ((h q.2 p.2).const_mul _)
theorem EntrywiseDifferentiable.commutator_cayley_sub_smul {y : Point3 g → TensorMatrix g ℂ} (h : EntrywiseDifferentiable y) (r : ℂ) :
    EntrywiseDifferentiable fun w => (DomainSizeBound (cayleyBlock (sym w)) (cayleyBlock (sym w)) - r • 1 : Module.End ℂ (TensorMatrix g ℂ)) (y w) :=
  fun p q => ((holomorphic_scalar_cayley.mul h p q).sub (h.mul holomorphic_scalar_cayley p q)).sub ((h p q).const_mul r)

theorem gram_factor_of_inputs : GramFactorFromInputs := by
  intro l1 hExistsConstant _ ⟨r₀, r₁, ops⟩ g
  obtain ⟨C, hC, hE⟩ := hExistsConstant g
  set m : ℝ := (Fintype.card (SymplecticIndex g × SymplecticIndex g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := exists_pow_bound_const_mul ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, fun y => ⟨fun w => cubicShiftProduct (DomainSizeBound (cayleyBlock (sym w)) (cayleyBlock (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : EntrywiseDifferentiable fun _ : Point3 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.commutator_cayley_sub_smul (4 * I)).commutator_cayley_sub_smul (2 * I)
    exact fun p q => (holomorphic_scalar_cayley.mul h1 p q).sub (h1.mul holomorphic_scalar_cayley p q)
  change (DomainSizeBound (hcLe2 (sym w)) (hcLe2 (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → Control B (hcLe2 (sym w)) →
    _ ∧ (_ → Control _ ((DomainSizeBound (hcLe2 (sym w)) (hcLe2 (sym w)) ^ 2) y))
  have hτ : sym w ∈ siegelProof g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (hcLe2 τ) * toC (hcLe2 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := adjointSquare_commutator (cayleyBlock τ) (toC (hcLe2 τ))
  rw [cayleyMatrix_commutator_hodge l1 hτ, adjointSquare_smul, pairAd_sub] at hb
  have hr := adjointSquare_complexify (hcLe2 τ)
  have hBranchDecodable : ∀ B, Control B (hcLe2 τ) → IsCheapDecodable (4 * m * B) (DomainSizeBound (toC (hcLe2 τ)) (toC (hcLe2 τ))) := fun B h => isBoundedEnd_adjointSquare (entryBound_ofReal_iff.2 h)
  have hSquareSpec := pairAd_annihilating_poly _ hsq
  have hTauFormula := pairAd_annihilating_poly _ (cayleyMatrix_mul_self τ)
  have hTauDecodable : ∀ B, Control B (cayleyBlock τ) → IsCheapDecodable (4 * m * B) (DomainSizeBound (cayleyBlock τ) (cayleyBlock τ)) := fun B h => isBoundedEnd_adjointSquare h
  generalize DomainSizeBound (toC (hcLe2 τ)) (toC (hcLe2 τ)) = D at *
  generalize DomainSizeBound (cayleyBlock τ) (cayleyBlock τ) = E at *
  generalize DomainSizeBound (hcLe2 τ) (hcLe2 τ) = D₀ at *
  have hOpsED := ops _ E D hSquareSpec (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have hOpsDE := ops _ D E hTauFormula (by rw [← hb]; noncomm_ring)
  have hCubicExpansion : cubicShiftProduct D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [cubicShiftProduct, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB hIndexJ => ?_⟩
  · have z : (0 : TensorMatrix g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [hOpsED, Module.End.mul_apply, hCubicExpansion, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have hOneLeBSq : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have hTauBound := (hE τ hτ).2.1 B (by linarith) hIndexJ
  have hLinearApproach : Control (2 * (C * B ^ 2)) (cayleyBlock τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : CoordinateFamily g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (isLinearApproach_one i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [hTauBound i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hEDecodable : IsCheapDecodable K E := hTauDecodable _ hLinearApproach
  have hDDecodable : IsCheapDecodable K D := hBranchDecodable _ (bound_mono8 hIndexJ (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have hCubeNonneg : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((isBoundedEnd_cubicShiftProduct hEDecodable).mono (le_trans ?_ hK1)) μ _ (entryBound_ofReal_iff.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right hCubeNonneg (by nlinarith)
  · have hProductBound := ((isBoundedEnd_cubicShiftProduct hDDecodable).mul ((isBoundedEnd_one.smul r₀).add (hEDecodable.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hCubeNonneg) hK1)
    have h1 := hProductBound μ _ hF p q
    rw [← Module.End.mul_apply, ← hOpsDE, hCubicExpansion] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]

end Siegel2.uniformHeightOrSubspace.IntegerRelationBound
