/- Reading edition
Proves positivity criteria for real quadratic forms on complex vectors and block
identities for integral symplectic matrices, then shows the symplectic action preserves
Siegel space with nonzero automorphy determinant and composes correctly.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

variable {g : ℕ}

private lemma re_quadForm_ofReal {n : Type} [Fintype n] (Y : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ (Y *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ (Y *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, map_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

private lemma re_quadForm_pos_of_posDef {n : Type} [Fintype n] {Y : Matrix n n ℝ} (hY : Y.PosDef) {w : n → ℂ}
    (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re := by
  rw [re_quadForm_ofReal]
  have key : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) ∧ (x ≠ 0 → 0 < x ⬝ᵥ (Y *ᵥ x)) := fun x => by
    have h := hY.dotProduct_mulVec_pos (x := x)
    simp only [star_trivial] at h
    refine ⟨?_, h⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (h hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    exact add_pos_of_nonneg_of_pos (key _).1 ((key _).2 hb)
  · exact add_pos_of_pos_of_nonneg ((key _).2 ha) (key _).1

private lemma posDef_of_re_quadForm_pos {n : Type} [Fintype n] {Z : Matrix n n ℝ} (hDataZ : Zᵀ = Z)
    (h : ∀ w : n → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ (Z.map ofReal *ᵥ w)).re) : Z.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hDataZ]
  · have hw : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      funext i
      simpa using congrFun h0 i
    have := h _ hw
    rw [re_quadForm_ofReal] at this
    simpa using this

private lemma intCast_mul_fromRows (γ : MatrixFamily g ℤ) (τ : CoordinateFamily g) :
    γ.map (Int.cast : ℤ → ℂ) * fromRows τ (1 : CoordinateFamily g) =
      fromRows ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (den γ τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one, den]

private lemma symplectic_block_identities (γ : SubFamily g) :
    (repMatrix ℂ γ).toBlocks₂₁ᵀ * (repMatrix ℂ γ).toBlocks₁₁ = (repMatrix ℂ γ).toBlocks₁₁ᵀ * (repMatrix ℂ γ).toBlocks₂₁ ∧
    (repMatrix ℂ γ).toBlocks₁₁ᵀ * (repMatrix ℂ γ).toBlocks₂₂ - (repMatrix ℂ γ).toBlocks₂₁ᵀ * (repMatrix ℂ γ).toBlocks₁₂ = 1 ∧
    (repMatrix ℂ γ).toBlocks₂₂ᵀ * (repMatrix ℂ γ).toBlocks₁₂ = (repMatrix ℂ γ).toBlocks₁₂ᵀ * (repMatrix ℂ γ).toBlocks₂₂ := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have hMapJEqBlocks : (J (Fin g) ℤ).map (Int.castRingHom ℂ) = fromBlocks 0 (-1) 1 0 := by
    simp only [J, fromBlocks_map]
    congr 1 <;> ext i j <;> simp [one_apply, apply_ite]
  have hM : γ.1.map (Int.castRingHom ℂ) = fromBlocks (repMatrix ℂ γ).toBlocks₁₁ (repMatrix ℂ γ).toBlocks₁₂
      (repMatrix ℂ γ).toBlocks₂₁ (repMatrix ℂ γ).toBlocks₂₂ := (fromBlocks_toBlocks _).symm
  rw [hMapJEqBlocks, hM, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg, neg_mul, ← sub_eq_add_neg] at h1 h2 h4
  exact ⟨sub_eq_zero.mp h1, by rw [← neg_sub, h2, neg_neg], sub_eq_zero.mp h4⟩

private lemma conjTranspose_eq_transpose_of_real {m n : Type} (N : Matrix m n ℂ) (h : ∀ i k, star (N i k) = N i k) :
    Nᴴ = Nᵀ := by
  ext i k
  simp [conjTranspose_apply, h]

private lemma sub_conjTranspose_eq_im2 {σ : CoordinateFamily g} (hσ : σᵀ = σ) :
    σ - σᴴ = (2 * I) • (σ.map im).map ofReal := by
  ext i k
  have hik : σ k i = σ i k := by simpa using congrFun (congrFun hσ i) k
  apply Complex.ext
  · simp [conjTranspose_apply, hik]
  · simp [conjTranspose_apply, hik]
    ring

private lemma den_det_ne_zero_and_action_mem (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    (den γ.1 τ).det ≠ 0 ∧ act2 γ.1 τ ∈ siegelProof g ∧
      repMatrix ℂ γ * fromRows τ (1 : CoordinateFamily g) = fromRows (act2 γ.1 τ) (1 : CoordinateFamily g) * den γ.1 τ := by
  obtain ⟨hCA, hAD, hDB⟩ := symplectic_block_identities γ
  have hDA : (repMatrix ℂ γ).toBlocks₂₂ᵀ * (repMatrix ℂ γ).toBlocks₁₁ -
      (repMatrix ℂ γ).toBlocks₁₂ᵀ * (repMatrix ℂ γ).toBlocks₂₁ = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have hStarEntry : ∀ i k, star (repMatrix ℂ γ i k) = repMatrix ℂ γ i k := fun i k => by simp [repMatrix]
  have ha := conjTranspose_eq_transpose_of_real (repMatrix ℂ γ).toBlocks₁₁ fun i k => hStarEntry _ _
  have hb := conjTranspose_eq_transpose_of_real (repMatrix ℂ γ).toBlocks₁₂ fun i k => hStarEntry _ _
  have hc := conjTranspose_eq_transpose_of_real (repMatrix ℂ γ).toBlocks₂₁ fun i k => hStarEntry _ _
  have hd := conjTranspose_eq_transpose_of_real (repMatrix ℂ γ).toBlocks₂₂ fun i k => hStarEntry _ _
  set a := (repMatrix ℂ γ).toBlocks₁₁
  set b := (repMatrix ℂ γ).toBlocks₁₂
  set c := (repMatrix ℂ γ).toBlocks₂₁
  set d := (repMatrix ℂ γ).toBlocks₂₂
  have hj : den γ.1 τ = c * τ + d := rfl
  have hact : act2 γ.1 τ = (a * τ + b) * (den γ.1 τ)⁻¹ := rfl
  set X := a * τ + b with hX
  set j := den γ.1 τ
  have hTauSymm : τᵀ = τ := hτ.1
  have hY : (τ.map im).PosDef := hτ.2
  have hTransposeJMulX : jᵀ * X = Xᵀ * j := by
    have e : jᵀ * X - Xᵀ * j = τ * (cᵀ * a - aᵀ * c) * τ + τ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [transpose_add, transpose_mul, hTauSymm]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, hDB, sub_self] at e
    simpa [sub_eq_zero] using e
  have E2 : jᴴ * X - Xᴴ * j = (2 * I) • (τ.map im).map ofReal := by
    have e : jᴴ * X - Xᴴ * j = τᴴ * (cᵀ * a - aᵀ * c) * τ + τᴴ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [conjTranspose_add, conjTranspose_mul, ha, hb, hc, hd]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, hDB, sub_self] at e
    rw [e, ← sub_conjTranspose_eq_im2 hTauSymm]
    noncomm_ring
  have hinj : ∀ w, j *ᵥ w = 0 → w = 0 := by
    intro w hw
    by_contra hNonzero
    have hpos := re_quadForm_pos_of_posDef hY hNonzero
    have h0 : star w ⬝ᵥ ((jᴴ * X - Xᴴ * j) *ᵥ w) = 0 := by
      rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_zero,
        dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, hw, star_zero, zero_dotProduct]
    rw [E2, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · simp at h
    · rw [h] at hpos
      simp at hpos
  have hDetJNeZero : j.det ≠ 0 := by
    intro h
    obtain ⟨v, hWitness, hMulVecZero⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact hWitness (hinj v hMulVecZero)
  have hu : IsUnit j.det := isUnit_iff_ne_zero.mpr hDetJNeZero
  have hjMulInv : j * j⁻¹ = 1 := mul_nonsing_inv j hu
  have hKj : j⁻¹ * j = 1 := nonsing_inv_mul j hu
  have hsym : (X * j⁻¹)ᵀ = X * j⁻¹ := by
    calc (X * j⁻¹)ᵀ = (j⁻¹)ᵀ * (Xᵀ * j) * j⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, hjMulInv, mul_one]
      _ = (j * j⁻¹)ᵀ * X * j⁻¹ := by
          rw [← hTransposeJMulX, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = X * j⁻¹ := by rw [hjMulInv, transpose_one, one_mul]
  have e1 : (j⁻¹)ᴴ * (jᴴ * X) * j⁻¹ = X * j⁻¹ := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, hjMulInv, conjTranspose_one, one_mul]
  have e2 : (j⁻¹)ᴴ * (Xᴴ * j) * j⁻¹ = (X * j⁻¹)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hjMulInv, mul_one, conjTranspose_mul]
  have hDataZ : ((X * j⁻¹).map im).map ofReal = (j⁻¹)ᴴ * (τ.map im).map ofReal * j⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    rw [← sub_conjTranspose_eq_im2 hsym, ← e2, ← e1, ← Matrix.sub_mul, ← Matrix.mul_sub, E2,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hDetJNeZero, ⟨?_, ?_⟩, ?_⟩
  · rw [hact]
    exact hsym
  · rw [hact]
    refine posDef_of_re_quadForm_pos (by rw [← transpose_map, hsym]) fun w hw => ?_
    have hInvMulVecNeZero : j⁻¹ *ᵥ w ≠ 0 := by
      intro h0
      apply hw
      rw [← one_mulVec w, ← hjMulInv, ← mulVec_mulVec, h0, mulVec_zero]
    rw [hDataZ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    exact re_quadForm_pos_of_posDef hY hInvMulVecNeZero
  · rw [hact, fromRows_mul, Matrix.mul_assoc, hKj, mul_one, one_mul]
    exact intCast_mul_fromRows γ.1 τ

private lemma action_mul11 (γ γ' : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (γ' * γ).1 τ = act2 γ'.1 (act2 γ.1 τ) := by
  obtain ⟨hGammaDenom, hs1, he1⟩ := den_det_ne_zero_and_action_mem γ hτ
  obtain ⟨hGammaPrimeDenom, -, hGammaPrimeEq⟩ := den_det_ne_zero_and_action_mem γ' hs1
  have hmul : repMatrix ℂ (γ' * γ) = repMatrix ℂ γ' * repMatrix ℂ γ :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have key : repMatrix ℂ (γ' * γ) * fromRows τ (1 : CoordinateFamily g) =
      fromRows (act2 γ'.1 (act2 γ.1 τ) * (den γ'.1 (act2 γ.1 τ) * den γ.1 τ))
        (den γ'.1 (act2 γ.1 τ) * den γ.1 τ) := by
    rw [hmul, Matrix.mul_assoc, he1, ← Matrix.mul_assoc, hGammaPrimeEq, Matrix.mul_assoc, fromRows_mul,
      one_mul]
  obtain ⟨hN, hD⟩ := fromRows_inj ((intCast_mul_fromRows (γ' * γ).1 τ).symm.trans key)
  have hu : IsUnit (den γ'.1 (act2 γ.1 τ) * den γ.1 τ).det := by
    rw [det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hGammaPrimeDenom hGammaDenom)
  rw [act2, hN, hD, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one]

theorem siegel_action_properties : hLambdaBounds := by
  intro g
  have hSymRecover : ∀ τ ∈ siegelProof g, sym (upperTriangularCoords τ) = τ := fun τ hτ => by
    ext i k
    simp only [sym, upperTriangularCoords, of_apply]
    split_ifs with h
    · rfl
    · exact hτ.1.apply i k
  have hcs : ∀ v : Point3 g, upperTriangularCoords (sym v) = v ∧ (sym v).IsSymm := fun v => by
    refine ⟨funext fun p => by simp [upperTriangularCoords, sym, p.2], IsSymm.ext fun i k => ?_⟩
    simp only [sym, of_apply]
    split_ifs with h1 h2 h2
    · obtain rfl := le_antisymm h2 h1
      rfl
    · rfl
    · rfl
    · exact absurd (le_total i k) (by tauto)
  refine ⟨hSymRecover, hcs, fun v _ => ?_, fun γ v hWitness => ?_⟩
  · have h1 : act2 (1 : SubFamily g).1 (sym v) = sym v := by
      have h1 : (1 : MatrixFamily g ℂ) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      simp only [act2, den, OneMemClass.coe_one, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
      rw [h1]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, one_mul, add_zero, zero_mul, zero_add, inv_one, mul_one]
    rw [act5, h1, (hcs v).1]
  · have hτ : sym v ∈ siegelProof g := hWitness
    obtain ⟨hd, hs, he⟩ := den_det_ne_zero_and_action_mem γ hτ
    have hsa : sym (act5 γ v) = act2 γ.1 (sym v) := hSymRecover _ hs
    refine ⟨hd, ?_, ?_, fun γ' => ?_⟩
    · show sym (act5 γ v) ∈ siegelProof g
      rw [hsa]
      exact hs
    · rw [hsa]
      exact he
    · show upperTriangularCoords (act2 (γ' * γ).1 (sym v)) = upperTriangularCoords (act2 γ'.1 (sym (act5 γ v)))
      rw [hsa, action_mul11 γ γ' hτ]

end Siegel2.AnalyticUniformization
