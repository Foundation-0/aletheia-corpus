/- Reading edition
Develops adjoint and Killing matrix identities from integer structure constants, proves
nondegeneracy at period points, and shows integral centralizing matrices commute, have
integral traces and nonnegative trace squares.
-/

import Mathlib
import P.PureShimura.S.StructuralHypothesesForZilberPink

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix Complex NumberField PureShimura2.GeometricPointStabilizers
open Transfer4 (RulePiece queryKey)
open E (ComplexSubfield UniformResiduesBelowDepth toPadicSquareMatrix)

section TraceForm
variable {n : ℕ} (L : LieLattice2 n)

theorem ad_apply_eq_sum2 {R : Type} [CommRing R] (x : Vec2 n R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem ad_mulVec_apply {R : Type} [CommRing R] (x y : Vec2 n R) (k : Fin n) :
    (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * (L.c i k j : R) * y j := by
  simp only [Matrix.mulVec, dotProduct, ad_apply_eq_sum2, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem ad_mulVec_antisymm5 {R : Type} [CommRing R] (x y : Vec2 n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  rw [Pi.neg_apply, ad_mulVec_apply, ad_mulVec_apply]
  have h : ∀ i j, x i * (L.c i k j : R) * y j = -(y j * (L.c j k i : R) * x i) := by
    intro i j; rw [L.alt j i k]; push_cast; ring
  simp_rw [h, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem structureConst_jacobi_sum {R : Type} [CommRing R] (a b u v : Fin n) :
    ∑ w, ((L.c a u w : R) * L.c b w v - L.c b u w * L.c a w v) = ∑ k, (L.c a k b : R) * L.c k u v := by
  have h := congrFun (congrFun (L.jac a b) u) v
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [Finset.sum_sub_distrib]
  exact h'

theorem sum_mul_sum_reorder {R : Type} [CommRing R] (f g : Fin n → Fin n → R) :
    ∑ w, (∑ a, f a w) * (∑ b, g b w) = ∑ a, ∑ b, ∑ w, f a w * g b w := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem sum_mul_sum_reorder_swap {R : Type} [CommRing R] (f g : Fin n → Fin n → R) :
    ∑ w, (∑ b, g b w) * (∑ a, f a w) = ∑ a, ∑ b, ∑ w, g b w * f a w := by
  rw [sum_mul_sum_reorder g f, Finset.sum_comm]

theorem triple_sum_mul_reorder {R : Type} [CommRing R] (F : Fin n → Fin n → Fin n → R) (G : Fin n → R) :
    ∑ k, (∑ a, ∑ b, F a k b) * G k = ∑ a, ∑ b, ∑ k, F a k b * G k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem ad_bracket_eq_commutator5 {R : Type} [CommRing R] (x y : Vec2 n R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  ext u v
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ad_apply_eq_sum2]
  simp only [ad_apply_eq_sum2, ad_mulVec_apply]
  rw [triple_sum_mul_reorder (fun a k b => x a * (L.c a k b : R) * y b) (fun k => (L.c k u v : R)),
    sum_mul_sum_reorder (fun a w => x a * (L.c a u w : R)) (fun b w => y b * (L.c b w v : R)),
    sum_mul_sum_reorder_swap (fun a w => x a * (L.c a w v : R)) (fun b w => y b * (L.c b u w : R)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  have h1 : ∑ k, x a * (L.c a k b : R) * y b * (L.c k u v : R) =
      x a * y b * ∑ k, (L.c a k b : R) * L.c k u v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, ← structureConst_jacobi_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem ad_single_eq_structureMatrix {R : Type} [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem killingMatrix_apply_eq_trace2 {R : Type} [CommRing R] (i j : Fin n) :
    killingMatrix2 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
  simp [killingMatrix2, Matrix.trace, Matrix.mul_apply]

theorem killing_form_eq_trace_ad_mul {R : Type} [CommRing R] (u v : Vec2 n R) :
    u ⬝ᵥ (killingMatrix2 L R *ᵥ v) = (ad L R u * ad L R v).trace := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, killingMatrix_apply_eq_trace2]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem killing_form_symm {R : Type} [CommRing R] (u v : Vec2 n R) :
    u ⬝ᵥ (killingMatrix2 L R *ᵥ v) = v ⬝ᵥ (killingMatrix2 L R *ᵥ u) := by
  rw [killing_form_eq_trace_ad_mul, killing_form_eq_trace_ad_mul, Matrix.trace_mul_comm]

theorem trace_ad_bracket_invariant {R : Type} [CommRing R] (v x y : Vec2 n R) :
    (ad L R (ad L R v *ᵥ x) * ad L R y).trace = (ad L R v * ad L R (ad L R x *ᵥ y)).trace := by
  rw [ad_bracket_eq_commutator5, ad_bracket_eq_commutator5, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem killing_det_ne_zero_of_period_point (y : Vec2 n ℝ) (hy : y ∈ periodPoints2 L) : (killingMatrix2 L ℚ).det ≠ 0 := by
  have hP : (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))).PosDef := hy.2
  have h1 := hP.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul] at h1
  have h2 : (killingMatrix2 L ℝ).det ≠ 0 := by intro h; apply h1; rw [h]; ring
  have h3 : killingMatrix2 L ℝ = (Rat.castHom ℝ).mapMatrix (killingMatrix2 L ℚ) := by ext i j; simp [killingMatrix2]
  rw [h3, ← RingHom.map_det] at h2
  intro h; apply h2; rw [h]; simp

theorem eq_zero_of_orthogonal_to_brackets (hK : (killingMatrix2 L ℚ).det ≠ 0) (f : Vec2 n ℚ)
    (h : ∀ x y, f ⬝ᵥ (ad L ℚ x *ᵥ y) = 0) : f = 0 := by
  have hKu : IsUnit (killingMatrix2 L ℚ).det := isUnit_iff_ne_zero.mpr hK
  set v := (killingMatrix2 L ℚ)⁻¹ *ᵥ f with hvDef
  have hKillingMulVec : killingMatrix2 L ℚ *ᵥ v = f := by
    rw [hvDef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKu, Matrix.one_mulVec]
  have hf : ∀ w, f ⬝ᵥ w = (ad L ℚ v * ad L ℚ w).trace := by
    intro w; rw [← hKillingMulVec, dotProduct_comm, killing_form_eq_trace_ad_mul, Matrix.trace_mul_comm]
  have hinj : ∀ z, killingMatrix2 L ℚ *ᵥ z = 0 → z = 0 := fun z hz => by
    have h5 := congrArg (fun t => (killingMatrix2 L ℚ)⁻¹ *ᵥ t) hz
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKu] using h5
  have h2 : ∀ x, ad L ℚ v *ᵥ x = 0 := by
    intro x
    apply hinj
    ext j
    have h6 : Pi.single j 1 ⬝ᵥ (killingMatrix2 L ℚ *ᵥ (ad L ℚ v *ᵥ x)) = 0 := by
      rw [killing_form_eq_trace_ad_mul, Matrix.trace_mul_comm, trace_ad_bracket_invariant, ← hf]
      exact h x _
    simpa using h6
  have h3 : ad L ℚ v = 0 := by
    rw [Matrix.ext_iff_mulVec]
    intro x; rw [h2, Matrix.zero_mulVec]
  ext j
  have h7 := hf (Pi.single j 1)
  rw [h3, Matrix.zero_mul, Matrix.trace_zero] at h7
  simpa using h7

theorem eq_zero_of_mul_ad_eq_zero (hK : (killingMatrix2 L ℚ).det ≠ 0) (X : SquareMatrix n ℚ) (h : ∀ x, X * ad L ℚ x = 0) : X = 0 := by
  ext i j
  have hKernel8 := eq_zero_of_orthogonal_to_brackets L hK (fun k => X i k) (fun x y => by
    have h1 : X *ᵥ (ad L ℚ x *ᵥ y) = 0 := by rw [Matrix.mulVec_mulVec, h x, Matrix.zero_mulVec]
    exact congrFun h1 i)
  exact congrFun hKernel8 j

theorem ad_mulVec_of_centralizing {w : SquareMatrix n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) (x : Vec2 n ℚ) :
    ad L ℚ (w *ᵥ x) = w * ad L ℚ x := by
  rw [Matrix.ext_iff_mulVec]
  intro y
  rw [ad_mulVec_antisymm5 L (w *ᵥ x) y, Matrix.mulVec_mulVec, ← hw y, ← Matrix.mulVec_mulVec, ad_mulVec_antisymm5 L y x,
    Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem centralizing_matrices_commute (hK : (killingMatrix2 L ℚ).det ≠ 0) {w₁ w₂ : SquareMatrix n ℚ}
    (h₁ : ∀ z, w₁ * ad L ℚ z = ad L ℚ z * w₁) (h₂ : ∀ z, w₂ * ad L ℚ z = ad L ℚ z * w₂) :
    w₁ * w₂ = w₂ * w₁ := by
  have hComm10 := eq_zero_of_mul_ad_eq_zero L hK (w₁ * w₂ - w₂ * w₁) (fun x => by
    have e1 : w₁ * w₂ * ad L ℚ x = w₂ * (w₁ * ad L ℚ x) := by
      rw [Matrix.mul_assoc, ← ad_mulVec_of_centralizing L h₂ x, h₁, ad_mulVec_of_centralizing L h₂ x, Matrix.mul_assoc, ← h₁ x]
    rw [Matrix.sub_mul, e1, Matrix.mul_assoc, sub_self])
  exact sub_eq_zero.mp hComm10

theorem conj_preserves_centralizing {α αi w : SquareMatrix n ℚ} (h1 : α * αi = 1) (h2 : αi * α = 1)
    (hα : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) :
    ∀ z, (α * w * αi) * ad L ℚ z = ad L ℚ z * (α * w * αi) := by
  intro z
  have e1 : α * ad L ℚ (αi *ᵥ z) = ad L ℚ z * α := by
    rw [hα, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have e2 : αi * ad L ℚ z = ad L ℚ (αi *ᵥ z) * αi := by
    calc αi * ad L ℚ z = αi * (ad L ℚ z * α) * αi := by simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = αi * (α * ad L ℚ (αi *ᵥ z)) * αi := by rw [e1]
      _ = ad L ℚ (αi *ᵥ z) * αi := by rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
  calc α * w * αi * ad L ℚ z = α * (w * (αi * ad L ℚ z)) := by simp only [Matrix.mul_assoc]
    _ = α * (w * ad L ℚ (αi *ᵥ z)) * αi := by rw [e2]; simp only [Matrix.mul_assoc]
    _ = α * ad L ℚ (αi *ᵥ z) * w * αi := by rw [hw]; simp only [Matrix.mul_assoc]
    _ = ad L ℚ z * (α * w * αi) := by rw [e1]; simp only [Matrix.mul_assoc]

theorem trace_sq_nonneg_of_posDef_adjoint {N : ℕ} {P W : SquareMatrix N ℝ} (hP : P.PosDef) (hW : Wᵀ * P = P * W) :
    0 ≤ (W * W).trace ∧ ((W * W).trace = 0 → W = 0) := by
  set G := LDL.lowerInv hP with hG
  set invG := ⅟G with hInvDef
  have hInvGMul : invG * G = 1 := invOf_mul_self G
  have hMulInvG : G * invG = 1 := mul_invOf_self G
  have hT : Gᵀ * invGᵀ = 1 := by rw [← Matrix.transpose_mul, hInvGMul, Matrix.transpose_one]
  have hD : LDL.diag hP = G * P * Gᵀ := by
    rw [LDL.diag_eq_lowerInv_conj, Matrix.conjTranspose_eq_transpose_of_trivial]
  set d := LDL.diagEntries hP with hdDef2
  have hd : ∀ j, 0 < d j := by
    intro j
    have h1 : d j = (G * P * Gᵀ) j j := by rw [← hD]; simp [LDL.diag, d]
    rw [h1, Matrix.mul_mul_apply, Matrix.transpose_transpose]
    have hGNeZero : G j ≠ 0 := by
      intro h0
      have h2 : (G * invG) j j = 1 := by rw [hMulInvG]; simp
      rw [Matrix.mul_apply] at h2
      simp [h0] at h2
    simpa using hP.dotProduct_mulVec_pos hGNeZero
  set u := invGᵀ * W * Gᵀ with huEq
  have hut : uᵀ = G * Wᵀ * invG := by
    rw [huEq]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsym : uᵀ * LDL.diag hP = LDL.diag hP * u := by
    rw [hut, hD, huEq]
    calc G * Wᵀ * invG * (G * P * Gᵀ) = G * (Wᵀ * P) * Gᵀ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc invG G, hInvGMul, Matrix.one_mul]
      _ = G * (P * W) * Gᵀ := by rw [hW]
      _ = G * P * Gᵀ * (invGᵀ * W * Gᵀ) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᵀ invGᵀ, hT, Matrix.one_mul]
  have hrel : ∀ i j, u j i * d j = d i * u i j := by
    intro i j
    have h4 := congrFun (congrFun hsym i) j
    simpa [LDL.diag, Matrix.mul_diagonal, Matrix.diagonal_mul, d] using h4
  have hTraceEq11 : (W * W).trace = (u * u).trace := by
    have h5 : u * u = invGᵀ * (W * W) * Gᵀ := by
      rw [huEq]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᵀ invGᵀ, hT, Matrix.one_mul]
    rw [h5, Matrix.trace_mul_cycle, hT, Matrix.one_mul]
  have hTraceSq : (u * u).trace = ∑ i, ∑ j, u i j * u j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have hUMulSwapEq : ∀ i j, u i j * u j i = (u i j) ^ 2 * (d i / d j) := by
    intro i j
    have h' : u j i = d i * u i j / d j := (eq_div_iff (hd j).ne').mpr (hrel i j)
    rw [h']
    field_simp
  have hnn : ∀ i j, 0 ≤ u i j * u j i := fun i j => by
    rw [hUMulSwapEq]; exact mul_nonneg (sq_nonneg _) (div_pos (hd i) (hd j)).le
  constructor
  · rw [hTraceEq11, hTraceSq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
  · intro h0
    rw [hTraceEq11, hTraceSq] at h0
    have hu : u = 0 := by
      ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).mp h0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp h1 j (Finset.mem_univ j)
      rw [hUMulSwapEq] at h2
      have h3 : (u i j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h (div_pos (hd i) (hd j)).ne'
      simpa using h3
    have h6 : W = Gᵀ * u * invGᵀ := by
      rw [huEq]; simp only [Matrix.mul_assoc]
      rw [hT, Matrix.mul_one, ← Matrix.mul_assoc, hT, Matrix.one_mul]
    rw [h6, hu, Matrix.mul_zero, Matrix.zero_mul]

theorem centralizing_trace_sq_nonneg (y : Vec2 n ℝ) (hy : y ∈ periodPoints2 L) {w : SquareMatrix n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w)
    (hs : wᵀ * killingMatrix2 L ℚ = killingMatrix2 L ℚ * w) : 0 ≤ (w * w).trace ∧ ((w * w).trace = 0 → w = 0) := by
  set W := (Rat.castHom ℝ).mapMatrix w with hCast2
  have hP : (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))).PosDef := hy.2
  have hK : killingMatrix2 L ℝ = (Rat.castHom ℝ).mapMatrix (killingMatrix2 L ℚ) := by ext i j; simp [killingMatrix2]
  have hC : ∀ i, W * (L.c i).map (Int.cast : ℤ → ℝ) = (L.c i).map (Int.cast : ℤ → ℝ) * W := by
    intro i
    have h1 := congrArg (Rat.castHom ℝ).mapMatrix (hw (Pi.single i 1))
    rw [map_mul, map_mul, ad_single_eq_structureMatrix] at h1
    have h2 : (Rat.castHom ℝ).mapMatrix ((L.c i).map (Int.cast : ℤ → ℚ)) =
        (L.c i).map (Int.cast : ℤ → ℝ) := by ext a b; simp
    rwa [h2] at h1
  have hA : Commute W (ad L ℝ y) := by
    show W * ad L ℝ y = ad L ℝ y * W
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hC]
  have hWSelfAdjoint : Wᵀ * killingMatrix2 L ℝ = killingMatrix2 L ℝ * W := by
    have h3 := congrArg (Rat.castHom ℝ).mapMatrix hs
    rw [map_mul, map_mul] at h3
    rw [hK, ← h3]
    congr 1
  have hX : Commute W (1 + (2 : ℝ) • ad L ℝ y ^ 2) :=
    (Commute.one_right W).add_right ((hA.pow_right 2).smul_right (2 : ℝ))
  have hWFormEq : Wᵀ * (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))) =
      (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))) * W := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hWSelfAdjoint, Matrix.mul_assoc, hX.eq,
      Matrix.mul_assoc]
  obtain ⟨h7, hKernel8⟩ := trace_sq_nonneg_of_posDef_adjoint hP hWFormEq
  have hTraceEq11 : (W * W).trace = (((w * w).trace : ℚ) : ℝ) := by
    rw [hCast2, ← map_mul]
    simp [Matrix.trace]
  rw [hTraceEq11] at h7 hKernel8
  refine ⟨by exact_mod_cast h7, fun h0 => ?_⟩
  have hComm10 := hKernel8 (by rw [h0]; simp)
  ext i j
  have hZNonneg9 := congrFun (congrFun hComm10 i) j
  simpa [hCast2] using hZNonneg9

theorem centralizing_killing_self_adjoint {w : SquareMatrix n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) :
    wᵀ * killingMatrix2 L ℚ = killingMatrix2 L ℚ * w := by
  ext i j
  have e1 : (killingMatrix2 L ℚ * w) i j = (ad L ℚ (Pi.single i 1) * ad L ℚ (w *ᵥ Pi.single j 1)).trace := by
    rw [← killing_form_eq_trace_ad_mul, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have e2 : (wᵀ * killingMatrix2 L ℚ) i j = (ad L ℚ (w *ᵥ Pi.single i 1) * ad L ℚ (Pi.single j 1)).trace := by
    rw [← killing_form_eq_trace_ad_mul]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
  rw [e1, e2, ad_mulVec_of_centralizing L hw, ad_mulVec_of_centralizing L hw, hw (Pi.single i 1), Matrix.mul_assoc]

end TraceForm

section AdjointAction2
variable {n : ℕ}

theorem isIntegral_add_mul_sub_of_commute {a b : SquareMatrix n ℚ} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (hab : Commute a b) :
    IsIntegral ℤ (a + b) ∧ IsIntegral ℤ (a * b) ∧ IsIntegral ℤ (a - b) := by
  have hc : ({a, b} : Set (SquareMatrix n ℚ)).Pairwise Commute := by
    intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  let S := Algebra.adjoin ℤ ({a, b} : Set (SquareMatrix n ℚ))
  letI : CommRing S := Algebra.adjoinCommRingOfComm ℤ hc
  have hai : (a : SquareMatrix n ℚ) ∈ S := Algebra.subset_adjoin (by simp)
  have hbMemS : (b : SquareMatrix n ℚ) ∈ S := Algebra.subset_adjoin (by simp)
  have ha' : IsIntegral ℤ (⟨a, hai⟩ : S) := (isIntegral_algHom_iff S.val Subtype.val_injective).mp ha
  have hb' : IsIntegral ℤ (⟨b, hbMemS⟩ : S) := (isIntegral_algHom_iff S.val Subtype.val_injective).mp hb
  exact ⟨(ha'.add hb').map S.val, (ha'.mul hb').map S.val, (ha'.sub hb').map S.val⟩

theorem isIntegral_int_smul (z : ℤ) {x : SquareMatrix n ℚ} (hx : IsIntegral ℤ x) : IsIntegral ℤ ((z : ℚ) • x) := by
  have h1 : (z : ℚ) • x = algebraMap ℤ (SquareMatrix n ℚ) z * x := by
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast (algebraMap ℤ (SquareMatrix n ℚ))]
  rw [h1]
  exact (isIntegral_add_mul_sub_of_commute isIntegral_algebraMap hx (Algebra.commutes z x)).2.1

theorem isIntegral_intMatrix_cast (A : SquareMatrix n ℤ) : IsIntegral ℤ (queryKey A) :=
  (Matrix.isIntegral A).map_of_comp_eq (RingHom.id ℤ) (Int.castRingHom ℚ).mapMatrix (RingHom.ext_int _ _)

theorem isIntegral_conj {α αi w : SquareMatrix n ℚ} (h1 : α * αi = 1) (h2 : αi * α = 1) (hw : IsIntegral ℤ w) :
    IsIntegral ℤ (α * w * αi) := by
  let f : SquareMatrix n ℚ →ₐ[ℤ] SquareMatrix n ℚ :=
    { toFun := fun x => α * x * αi
      map_one' := by simp [h1]
      map_mul' := fun x y => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun z => by
        show α * (algebraMap ℤ (SquareMatrix n ℚ) z) * αi = algebraMap ℤ (SquareMatrix n ℚ) z
        rw [← Algebra.commutes, Matrix.mul_assoc, h1, Matrix.mul_one] }
  exact hw.map f

theorem trace_int_of_isIntegral {w : SquareMatrix n ℚ} (hw : IsIntegral ℤ w) : ∃ z : ℤ, w.trace = z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [Matrix.trace]⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let K := AlgebraicClosure ℚ
  set W := (algebraMap ℚ K).mapMatrix w with hCast2
  have hW : IsIntegral ℤ W := hw.map_of_comp_eq (RingHom.id ℤ) (algebraMap ℚ K).mapMatrix (RingHom.ext_int _ _)
  obtain ⟨p, hpMonic, hp⟩ := hW
  have hRootsIntegral : ∀ μ ∈ W.charpoly.roots, IsIntegral ℤ μ := by
    intro μ hμ
    have hμ' : μ ∈ spectrum K W :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
    have h1 := spectrum.subset_polynomial_aeval W (p.map (algebraMap ℤ K)) ⟨μ, hμ', rfl⟩
    have h2 : Polynomial.aeval W (p.map (algebraMap ℤ K)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]; exact hp
    rw [h2, spectrum.zero_eq, Set.mem_singleton_iff] at h1
    refine ⟨p, hpMonic, ?_⟩
    rw [← Polynomial.eval_map]
    exact h1
  have hsum : IsIntegral ℤ W.trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    exact multiset_sum_mem (S := integralClosure ℤ K) _ (fun μ hμ => hRootsIntegral μ hμ)
  have hTraceEq11 : W.trace = algebraMap ℚ K w.trace := by
    simp [hCast2, Matrix.trace]
  rw [hTraceEq11] at hsum
  have h3 : IsIntegral ℤ w.trace :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ K) (algebraMap ℚ K).injective).mp hsum
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨z, by rw [← hz]; simp⟩

end AdjointAction2


def IsIntegralCongruenceEndo (D : Datum2) (l : ℕ) (w : SquareMatrix D.n ℚ) : Prop :=
  (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) ∧ IsIntegral ℤ w ∧
    ∃ (s : ℕ) (B : SquareMatrix D.n ℤ), (l : ℚ) ^ s • w = queryKey B

theorem congruence_elements_commute_with_endos : CongruenceElementsCommuteWithEndos := by
  intro D l M hl hM hAux α hα ω hω
  obtain ⟨hAut, ⟨invExp, hScaledInv⟩, ⟨diffExp, A, hA⟩⟩ := hα
  obtain ⟨-, hInvCond, -, matBi, -, hBi⟩ := hScaledInv
  have hOmegaCommutesAd : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  have hK := killing_det_ne_zero_of_period_point D.L D.y₀ D.mem
  have hu : IsUnit α.det := isUnit_iff_ne_zero.mpr hInvCond
  set αi := α⁻¹ with hIntegrable21
  have h1 : α * αi = 1 := Matrix.mul_nonsing_inv α hu
  have h2 : αi * α = 1 := Matrix.nonsing_inv_mul α hu
  have hAlphaAd : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := hAut.1
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hCentClosed : ∀ a b : SquareMatrix D.n ℚ, (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      (∀ z, b * ad D.L ℚ z = ad D.L ℚ z * b) → ∀ z, (a - b) * ad D.L ℚ z = ad D.L ℚ z * (a - b) :=
    fun a b ha hb z => by rw [Matrix.sub_mul, Matrix.mul_sub, ha z, hb z]
  have hCentClosed2 : ∀ a b : SquareMatrix D.n ℚ, (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      (∀ z, b * ad D.L ℚ z = ad D.L ℚ z * b) → ∀ z, (a + b) * ad D.L ℚ z = ad D.L ℚ z * (a + b) :=
    fun a b ha hb z => by rw [Matrix.add_mul, Matrix.mul_add, ha z, hb z]
  have hCommSmul : ∀ (q : ℚ) (a : SquareMatrix D.n ℚ), (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      ∀ z, (q • a) * ad D.L ℚ z = ad D.L ℚ z * (q • a) :=
    fun q a ha z => by rw [Matrix.smul_mul, Matrix.mul_smul, ha z]
  have hCentPres : ∀ w : SquareMatrix D.n ℚ, (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) →
      ∀ z, (α * w * αi) * ad D.L ℚ z = ad D.L ℚ z * (α * w * αi) :=
    fun w hw => conj_preserves_centralizing D.L h1 h2 hAlphaAd hw
  have hpos : ∀ w : SquareMatrix D.n ℚ, (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) →
      0 ≤ (w * w).trace ∧ ((w * w).trace = 0 → w = 0) :=
    fun w hw => centralizing_trace_sq_nonneg D.L D.y₀ D.mem hw (centralizing_killing_self_adjoint D.L hw)
  have hTraceConj : ∀ a b : SquareMatrix D.n ℚ, ((α * a * αi) * (α * b * αi)).trace = (a * b).trace := by
    intro a b
    have h3 : (α * a * αi) * (α * b * αi) = α * (a * b) * αi := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
    rw [h3, Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  have hMapMul : ∀ X Y : SquareMatrix D.n ℤ, queryKey (X * Y) = queryKey X * queryKey Y := fun X Y =>
    map_mul (Int.castRingHom ℚ).mapMatrix X Y
  have hzs : ∀ X Y : SquareMatrix D.n ℤ, queryKey (X - Y) = queryKey X - queryKey Y := fun X Y =>
    map_sub (Int.castRingHom ℚ).mapMatrix X Y
  have hConjSubEq : ∀ w : SquareMatrix D.n ℚ, α * w * αi - w = (α - 1) * w * αi - w * (α - 1) * αi := by
    intro w
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h1]
    abel
  have hMapAEq : queryKey A = (M : ℚ)⁻¹ • ((l : ℚ) ^ diffExp • (α - 1)) := by
    rw [hA, smul_smul, inv_mul_cancel₀ hMq, one_smul]
  have hMapBiEq : queryKey matBi = (l : ℚ) ^ invExp • αi := by rw [hBi]; push_cast; rfl
  have hIterStep : ∀ w, IsIntegralCongruenceEndo D l w → IsIntegralCongruenceEndo D l ((M : ℚ)⁻¹ • (α * w * αi - w)) ∧
      (M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w)) = α * w * αi - w := by
    rintro w ⟨hCent, hWProp, s, hsProp, hWLast⟩
    have hSmulCancel : (M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w)) = α * w * αi - w := by
      rw [smul_smul, mul_inv_cancel₀ hMq, one_smul]
    have hE : (l : ℚ) ^ (diffExp + s + invExp) • ((M : ℚ)⁻¹ • (α * w * αi - w)) =
        queryKey (A * hsProp * matBi - hsProp * A * matBi) := by
      rw [hzs, hMapMul, hMapMul, hMapMul, hMapMul, hMapAEq, hMapBiEq, ← hWLast, hConjSubEq w, pow_add, pow_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    refine ⟨⟨hCommSmul _ _ (hCentClosed _ _ (hCentPres w hCent) hCent), ?_, diffExp + s + invExp, A * hsProp * matBi - hsProp * A * matBi, ?_⟩, hSmulCancel⟩
    · have hcomm : Commute (α * w * αi) w := centralizing_matrices_commute D.L hK (hCentPres w hCent) hCent
      have hIsIntegral4 : IsIntegral ℤ ((M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w))) := by
        rw [hSmulCancel]; exact (isIntegral_add_mul_sub_of_commute (isIntegral_conj h1 h2 hWProp) hWProp hcomm).2.2
      have hle : IsIntegral ℤ ((l : ℚ) ^ (diffExp + s + invExp) • ((M : ℚ)⁻¹ • (α * w * αi - w))) := by
        rw [hE]; exact isIntegral_intMatrix_cast _
      have hcop : IsCoprime (M : ℤ) ((l ^ (diffExp + s + invExp) : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right _ hAux)
      obtain ⟨a, b, hab⟩ := hcop
      have hX := isIntegral_int_smul a hIsIntegral4
      have hY := isIntegral_int_smul b hle
      have hXY := ((((Commute.refl ((M : ℚ)⁻¹ • (α * w * αi - w))).smul_left (M : ℚ)).smul_left
        (a : ℚ)).smul_right ((l : ℚ) ^ (diffExp + s + invExp))).smul_right (b : ℚ)
      have hsum := (isIntegral_add_mul_sub_of_commute hX hY hXY).1
      have hab' : (a : ℚ) * M + b * (l : ℚ) ^ (diffExp + s + invExp) = 1 := by exact_mod_cast hab
      have hee : ∀ E : SquareMatrix D.n ℚ, (a : ℚ) • ((M : ℚ) • E) + (b : ℚ) • ((l : ℚ) ^ (diffExp + s + invExp) • E) = E :=
        fun E => by rw [smul_smul, smul_smul, ← add_smul, hab', one_smul]
      rw [hee] at hsum
      exact hsum
    · exact hE
  have hind : ∀ N : ℕ, ∀ w, IsIntegralCongruenceEndo D l w → (w * w).trace = N → α * w * αi = w := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro w hw hTraceEq11
    by_cases hN : N = 0
    · have h0 : w = 0 := (hpos w hw.1).2 (by rw [hTraceEq11, hN]; simp)
      rw [h0]; simp
    obtain ⟨hStepE, hSmulCancel⟩ := hIterStep w hw
    set e := (M : ℚ)⁻¹ • (α * w * αi - w) with heDef
    have hCe := hStepE.1
    obtain ⟨z, hz⟩ := trace_int_of_isIntegral (isIntegral_add_mul_sub_of_commute hStepE.2.1 hStepE.2.1 (Commute.refl e)).2.1
    have hTraceENonneg : 0 ≤ (e * e).trace := (hpos e hCe).1
    have hcc : ((α * w * αi) * (α * w * αi)).trace = (w * w).trace := hTraceConj w w
    set conjW := α * w * αi with hConjDef
    have hsq : (conjW - w) * (conjW - w) = conjW * conjW - conjW * w - w * conjW + w * w := by noncomm_ring
    have hAddSq : (conjW + w) * (conjW + w) = conjW * conjW + conjW * w + w * conjW + w * w := by noncomm_ring
    have hTraceAddNonneg := (hpos (conjW + w) (hCentClosed2 _ _ (hCentPres w hw.1) hw.1)).1
    rw [hAddSq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm w conjW,
      hcc, hTraceEq11] at hTraceAddNonneg
    have hTraceSubSq : ((conjW - w) * (conjW - w)).trace = (M : ℚ) ^ 2 * (e * e).trace := by
      rw [← hSmulCancel, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_smul,
        smul_eq_mul]
      ring
    rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm w conjW, hcc,
      hTraceEq11] at hTraceSubSq
    have hM3 : (3 : ℚ) ≤ M := by exact_mod_cast hM
    have hNPos : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hComm10 : (9 : ℚ) * (e * e).trace ≤ (M : ℚ) ^ 2 * (e * e).trace :=
      mul_le_mul_of_nonneg_right (by nlinarith) hTraceENonneg
    have hbound : (e * e).trace < N := by nlinarith
    have hIntNonneg2 : (0 : ℤ) ≤ z := by
      have hZNonneg9 : (0 : ℚ) ≤ z := hz ▸ hTraceENonneg
      exact_mod_cast hZNonneg9
    have hlt : z.toNat < N := by
      have hzLtN : (z : ℚ) < N := hz ▸ hbound
      have h12 : z < N := by exact_mod_cast hzLtN
      omega
    have hce : α * e * αi = e := ih z.toNat hlt e hStepE (by
      rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hIntNonneg2).symm)
    have hTraceSubEZero : ((conjW - w) * e).trace = 0 := by
      rw [Matrix.sub_mul, Matrix.trace_sub]
      have h13 : (conjW * e).trace = (w * e).trace := by
        conv_lhs => rw [← hce]
        exact hTraceConj w e
      rw [h13, sub_self]
    rw [← hSmulCancel, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hTraceSubEZero
    have hT : (e * e).trace = 0 := by
      rcases mul_eq_zero.mp hTraceSubEZero with h | h
      · exact absurd h hMq
      · exact h
    have he0 : e = 0 := (hpos e hCe).2 hT
    have hConjSubZero : conjW - w = 0 := by rw [← hSmulCancel, he0, smul_zero]
    exact sub_eq_zero.mp hConjSubZero
  set d : ℕ := ∏ i, ∏ j, (ω i j).den with hd
  have hdNeZero : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => (ω i j).den_nz
  have hint : ∀ i j, ∃ z : ℤ, (d : ℚ) * ω i j = z := by
    intro i j
    have hDenDvd : (ω i j).den ∣ d :=
      (Finset.dvd_prod_of_mem (fun j => (ω i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (ω i j).den) (Finset.mem_univ i))
    obtain ⟨k, hk⟩ := hDenDvd
    refine ⟨(ω i j).num * k, ?_⟩
    rw [hk]
    push_cast
    rw [show ((ω i j).den : ℚ) * (k : ℚ) * ω i j = (k : ℚ) * (ω i j * (ω i j).den) by ring,
      Rat.mul_den_eq_num]
    ring
  choose Z hDataZ using hint
  set w₀ := (d : ℚ) • ω with hw₀
  have hW0Eq2 : w₀ = queryKey (Matrix.of Z) := by
    ext i j
    simp [hw₀, queryKey, hDataZ]
  have hW0Mem : IsIntegralCongruenceEndo D l w₀ :=
    ⟨hCommSmul _ _ hOmegaCommutesAd, by rw [hW0Eq2]; exact isIntegral_intMatrix_cast _, 0, Matrix.of Z, by rw [pow_zero, one_smul, hW0Eq2]⟩
  obtain ⟨z, hz⟩ := trace_int_of_isIntegral (isIntegral_add_mul_sub_of_commute hW0Mem.2.1 hW0Mem.2.1 (Commute.refl w₀)).2.1
  have hIntNonneg2 : (0 : ℤ) ≤ z := by
    have hZNonneg9 : (0 : ℚ) ≤ z := hz ▸ (hpos w₀ hW0Mem.1).1
    exact_mod_cast hZNonneg9
  have hfix := hind z.toNat w₀ hW0Mem (by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hIntNonneg2).symm)
  have hAlphaComm : α * w₀ = w₀ * α := by
    calc α * w₀ = α * w₀ * αi * α := by rw [Matrix.mul_assoc _ αi α, h2, Matrix.mul_one]
      _ = w₀ * α := by rw [hfix]
  rw [hw₀, Matrix.mul_smul, Matrix.smul_mul] at hAlphaComm
  exact smul_right_injective (SquareMatrix D.n ℚ) (by exact_mod_cast hdNeZero : (d : ℚ) ≠ 0) hAlphaComm

end PureShimura2.E7
