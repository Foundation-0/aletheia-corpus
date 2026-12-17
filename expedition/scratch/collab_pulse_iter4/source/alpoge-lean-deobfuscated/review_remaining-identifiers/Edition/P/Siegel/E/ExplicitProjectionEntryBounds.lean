/- Reading edition
Bounds entries of projection tensors for special subalgebras by an explicit tower function
of R0, using Kronecker trace identities, symplectic involutions, and compatibility of the
tensor with the complex structure.
-/

import Mathlib
import P.Siegel.E.ExplicitReducedHodgeMetricBounds
import P.Siegel.E.ExplicitTraceBoundIntegerMatrices

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma tensor_apply_add (v : TensorMatrix g ℝ) (X Y : MatrixFamily g ℝ) : map_mem2 v (X + Y) = map_mem2 v X + map_mem2 v Y := by
  ext i j
  simp [map_mem2, mul_add, Finset.sum_add_distrib]

private lemma tensor_apply_smul (v : TensorMatrix g ℝ) (a : ℝ) (X : MatrixFamily g ℝ) : map_mem2 v (a • X) = a • map_mem2 v X := by
  ext i j
  simp [map_mem2, Finset.mul_sum, mul_left_comm]

private lemma tensor_mulVec_eq_apply (v : TensorMatrix g ℝ) (w : SymplecticIndex g × SymplecticIndex g → ℝ) :
    v *ᵥ w = fun q => map_mem2 v (Matrix.of fun i j => w (i, j)) q.1 q.2 :=
  rfl

private lemma of_tensor_mulVec_eq (v : TensorMatrix g ℝ) (w : SymplecticIndex g × SymplecticIndex g → ℝ) :
    (Matrix.of fun i j => (v *ᵥ w) (i, j)) = map_mem2 v (Matrix.of fun i j => w (i, j)) :=
  rfl

private lemma kronecker_bilinear_eq_trace (M M' : MatrixFamily g ℝ) (x y : SymplecticIndex g × SymplecticIndex g → ℝ) :
    x ⬝ᵥ kroneckerMap (· * ·) M M' *ᵥ y =
      ((Matrix.of fun i j => x (i, j))ᵀ * M * (Matrix.of fun i j => y (i, j)) * M'ᵀ).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma trace_le_card_of_idempotent {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℝ)
    (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  have hf : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast this

private lemma matrix_ext_of_bilinear {κ : Type} [Fintype κ] [DecidableEq κ] (M M' : Matrix κ κ ℝ)
    (h : ∀ x y : κ → ℝ, x ⬝ᵥ M *ᵥ y = x ⬝ᵥ M' *ᵥ y) : M = M' := by
  ext a b
  simpa [mulVec_single, single_dotProduct] using h (Pi.single a 1) (Pi.single b 1)

private lemma symplectic_adjoint_fixed_of_mem {𝔩 : Lie g} (h : IsSymplecticLieSubalgebra 𝔩) {Z : MatrixFamily g ℝ} (hDataZ : Z ∈ project2 𝔩) :
    J (Fin g) ℝ * Zᵀ * J (Fin g) ℝ = Z := by
  have hMapJ : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.J, Matrix.one_apply, apply_ite]
  have key : Zᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Z = 0 := by
    change Z ∈ Submodule.span ℝ _ at hDataZ
    induction hDataZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have h₀ := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
      rw [map_add, map_mul, map_mul, map_zero, hMapJ] at h₀
      simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using h₀
    | zero => simp
    | add x y _ _ hx hy =>
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  have h₁ : Zᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Z) := eq_neg_of_add_eq_zero_left key
  rw [Matrix.mul_assoc, h₁, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, Matrix.neg_mul,
    Matrix.one_mul, neg_neg]

private lemma additive_map_conj_by_structure (e : MatrixFamily g ℝ → MatrixFamily g ℝ) (C : MatrixFamily g ℝ) (hC : C * C = -1)
    (hAdd2 : ∀ X Y, e (X + Y) = e X + e Y) (hSmul12 : ∀ (a : ℝ) X, e (a • X) = a • e X)
    (hcomm : ∀ Y, e (C * Y - Y * C) = C * e Y - e Y * C) (Y : MatrixFamily g ℝ) :
    e (C * Y * C) = C * e Y * C := by
  have hneg : ∀ X, e (-X) = -e X := fun X => by simpa using hSmul12 (-1) X
  have key : ∀ M : MatrixFamily g ℝ,
      C * M * C = -M - (1 / 2 : ℝ) • (C * (C * M - M * C) - (C * M - M * C) * C) := by
    intro M
    have h2 : C * (C * M - M * C) - (C * M - M * C) * C =
        C * C * M - C * M * C - C * M * C + M * (C * C) := by noncomm_ring
    rw [h2, hC]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    module
  rw [key Y, key (e Y), sub_eq_add_neg, hAdd2, hneg, hneg, hSmul12, hcomm, hcomm, ← sub_eq_add_neg]

private lemma map_commutes_with_symplectic_adjoint {𝔩 : Lie g} (h : IsSymplecticLieSubalgebra 𝔩) (e : MatrixFamily g ℝ → MatrixFamily g ℝ) (N : ℝ)
    (hnd : ∀ Y ∈ project2 𝔩, (∀ Z ∈ project2 𝔩, (Y * Z).trace = 0) → Y = 0)
    (he1 : ∀ Y, e Y ∈ project2 𝔩) (hScaleOn : ∀ Y ∈ project2 𝔩, e Y = N • Y)
    (hTraceSymm : ∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) (X : MatrixFamily g ℝ) :
    e (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ) = J (Fin g) ℝ * (e X)ᵀ * J (Fin g) ℝ := by
  rw [symplectic_adjoint_fixed_of_mem h (he1 X)]
  refine sub_eq_zero.1 (hnd _ (sub_mem (he1 _) (he1 _)) fun Z hDataZ => ?_)
  have hX : (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace = (X * Z).trace := by
    calc (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace
        = ((J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z)ᵀ).trace := (trace_transpose _).symm
      _ = (Zᵀ * (J (Fin g) ℝ)ᵀ * X * (J (Fin g) ℝ)ᵀ).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((J (Fin g) ℝ)ᵀ * Zᵀ * (J (Fin g) ℝ)ᵀ * X).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Z * X).trace := by
        simp only [J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          symplectic_adjoint_fixed_of_mem h hDataZ]
      _ = (X * Z).trace := trace_mul_comm _ _
  rw [Matrix.sub_mul, trace_sub, hTraceSymm, hTraceSymm, hScaleOn Z hDataZ, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, hX, sub_self]

private lemma hodge_trace_eq_symplectic_trace (τ : CoordinateFamily g) (hC : hcLe2 τ * hcLe2 τ = -1) (X Y : MatrixFamily g ℝ) :
    (Xᵀ * extendModuli τ * Y * (extendModuli τ)⁻¹).trace =
      (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * (hcLe2 τ * Y * hcLe2 τ)).trace := by
  have hinv : (extendModuli τ)⁻¹ = -(hcLe2 τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [extendModuli, neg_mul_neg, show J (Fin g) ℝ * hcLe2 τ * (hcLe2 τ * J (Fin g) ℝ) =
      J (Fin g) ℝ * (hcLe2 τ * hcLe2 τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc], hC,
      mul_neg_one, neg_mul, J_squared, neg_neg]
  rw [hinv, extendModuli]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [show Xᵀ * (J (Fin g) ℝ * hcLe2 τ) * Y * (hcLe2 τ * J (Fin g) ℝ) =
      Xᵀ * J (Fin g) ℝ * (hcLe2 τ * Y * hcLe2 τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem exists_explicit_projection_constant (hOneLeL4 : coefficientNorm2) (polyBounds : SpecialLieStructure) (g : ℕ) (c : ℝ) (R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hκ : g ≤ R₀) (hc : 0 < c)
    (hcR : c⁻¹ ≤ R₀) : ∃ C : ℝ, C ≤ GrowthBounds.E 10 R₀ ∧ GrowthBounds.projectionEntryBound g c C := by
  have hAux := dominance_closure_properties
  obtain ⟨c₁, hc1Prop, hc₁, h₄⟩ := explicit_reduced_metric_bounds g c hc R₀ hR hκ hcR
  obtain ⟨c₂, hc2Prop, hc₂, h₁⟩ := explicit_inverse_weighted_estimate (SymplecticIndex g) c₁ hc₁ _ (hR.E 2) (GrowthBounds.up (GrowthBounds.hMeetEstimate hR hκ)) hc1Prop
  rw [GrowthBounds.E_comp] at hc2Prop
  have hc₃ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hMinInvLe : (min c₁ c₂ ^ 2)⁻¹ ≤ GrowthBounds.E 4 R₀ := GrowthBounds.real_le_E_succ_of_abs_le (k := 3) hR (by
    have := GrowthBounds.inv_min_le (GrowthBounds.real_le_E_of_le_E (k := 3) hc1Prop) (GrowthBounds.real_le_E_of_le_E hc2Prop); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
  obtain ⟨_, -, -, h₁'⟩ := explicit_inverse_weighted_estimate (SymplecticIndex g × SymplecticIndex g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (GrowthBounds.up (GrowthBounds.hEvalBound3 hR hκ)) hMinInvLe
  obtain ⟨C₅, hC5Prop, h₅⟩ := explicit_integer_entry_trace_bound (SymplecticIndex g × SymplecticIndex g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (GrowthBounds.up (GrowthBounds.hEvalBound3 hR hκ)) hMinInvLe
  rw [GrowthBounds.E_comp] at hC5Prop
  refine ⟨C₅ * (4 * g ^ 2 + 1), GrowthBounds.mul_le_E_succ (k := 9) hR (GrowthBounds.real_le_E_of_le_E hC5Prop) (by positivity) (by have := GrowthBounds.le_E_of_le 9 hκ; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound),
    fun 𝔩 τ N hτ hN hD => ?_⟩
  clear hc1Prop hc2Prop hMinInvLe hC5Prop hcR hκ hR
  set Q := extendModuli τ
  obtain ⟨hW, -⟩ := h₄ τ hτ
  obtain ⟨-, hW'⟩ := h₁ _ _ hW
  have hW₃ := (hAux (SymplecticIndex g) (SymplecticIndex g) c₁ Q _ hc₁ hW).1 _ hc₃ (min_le_left _ _)
  have hSBoundApplied := (hAux (SymplecticIndex g) (SymplecticIndex g) c₂ Q⁻¹ _ hc₂ hW').1 _ hc₃ (min_le_right _ _)
  have hK := ((hAux (SymplecticIndex g) (SymplecticIndex g) _ Q _ hc₃ hW₃).2 Q⁻¹ _ hSBoundApplied).1
  set K := kroneckerMap (· * ·) Q Q⁻¹
  have hKu : IsUnit K.det := (isUnit_iff_isUnit_det K).1 (PosDef.isUnit (h₁' K _ hK).1)
  have hC : hcLe2 τ * hcLe2 τ = -1 := ((hOneLeL4 g).1 τ hτ.1).1
  obtain ⟨-, hnd, -, hSpecN, -, hAuxData⟩ := polyBounds g 𝔩 τ hN
  obtain ⟨v, hv⟩ := (hSpecN N).1 hD
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hv.1
  obtain ⟨he1, hScaleOn, hTraceSymm, hVProp⟩ := hAuxData N v hv
  set V : TensorMatrix g ℝ := v.map (Int.cast : ℤ → ℝ)
  have hVSqEq : V * V = (N : ℝ) • V := by
    refine ext_of_mulVec_single fun b => ?_
    rw [← mulVec_mulVec, smul_mulVec, tensor_mulVec_eq_apply V (V *ᵥ _), of_tensor_mulVec_eq, hScaleOn _ (he1 _)]
    rfl
  have hsym : K * V = Vᵀ * K := by
    refine matrix_ext_of_bilinear _ _ fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Vᵀ, vecMul_transpose,
      kronecker_bilinear_eq_trace, kronecker_bilinear_eq_trace, hW'.1.eq, hodge_trace_eq_symplectic_trace τ hC,
      hodge_trace_eq_symplectic_trace τ hC, tensor_mulVec_eq_apply V x, tensor_mulVec_eq_apply V y]
    change (J (Fin g) ℝ * (Matrix.of fun i j => x (i, j))ᵀ * J (Fin g) ℝ *
        (hcLe2 τ * map_mem2 V (Matrix.of fun i j => y (i, j)) * hcLe2 τ)).trace =
      (J (Fin g) ℝ * (map_mem2 V (Matrix.of fun i j => x (i, j)))ᵀ * J (Fin g) ℝ *
        (hcLe2 τ * (Matrix.of fun i j => y (i, j)) * hcLe2 τ)).trace
    rw [← map_commutes_with_symplectic_adjoint hN.2.1 (map_mem2 V) N hnd he1 hScaleOn hTraceSymm, hTraceSymm,
      additive_map_conj_by_structure (map_mem2 V) (hcLe2 τ) hC (tensor_apply_add V) (tensor_apply_smul V) hVProp]
  have hadj : K⁻¹ * Vᵀ * K = V := by
    rw [Matrix.mul_assoc, ← hsym, ← Matrix.mul_assoc, nonsing_inv_mul K hKu, Matrix.one_mul]
  have hTraceLe : (Vᵀ * K * V * K⁻¹).trace ≤ (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by
    have hP : ((N : ℝ)⁻¹ • V) * ((N : ℝ)⁻¹ • V) = (N : ℝ)⁻¹ • V := by
      rw [smul_mul_smul_comm, hVSqEq, smul_smul]
      congr 1
      field_simp
    have h1 := trace_le_card_of_idempotent _ hP
    rw [trace_smul, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : V.trace ≤ N * ((g + g) * (g + g) : ℕ) := by
      rw [inv_mul_le_iff₀ hNPos] at h1
      exact h1
    rw [← hsym, Matrix.mul_assoc K, Matrix.mul_assoc K, trace_mul_comm K, Matrix.mul_assoc,
      nonsing_inv_mul K hKu, Matrix.mul_one, hVSqEq, trace_smul, smul_eq_mul]
    push_cast at h2
    nlinarith
  have hν : (0 : ℝ) < (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by positivity
  have hb := h₅ K _ _ {v} hK hν (by rintro A rfl; exact hTraceLe) v rfl
    (by change K⁻¹ * Vᵀ * K ∈ _; rw [hadj]; exact Submodule.subset_span ⟨v, rfl, rfl⟩)
  refine ⟨v, fun a b => ?_, hv.2⟩
  calc |(v a b : ℝ)| ≤ C₅ * ((4 * g ^ 2 + 1) * (N : ℝ) ^ 2) := hb a b
    _ = C₅ * (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by ring

theorem explicit_projection_entry_bound_proof (hOneLeL4 : coefficientNorm2) (polyBounds : SpecialLieStructure) : GrowthBounds.ExplicitProjectionEntryBound := fun g c R₀ hR hκ hc hcR 𝔩 τ N h1 h2 h3 =>
  let ⟨_, b, H⟩ := exists_explicit_projection_constant hOneLeL4 polyBounds g c R₀ hR hκ hc hcR
  (H 𝔩 τ N h1 h2 h3).imp fun _ h => ⟨fun i j => (h.1 i j).trans
    (mul_le_mul_of_nonneg_right (GrowthBounds.real_le_E_of_le_E b) (by positivity)), h.2⟩

end Siegel2
