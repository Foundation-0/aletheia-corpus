import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

variable {g : ℕ}

private lemma re_herm {n : Type} [Fintype n] (Y : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ (Y *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ (Y *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, map_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

private lemma re_herm_pos {n : Type} [Fintype n] {Y : Matrix n n ℝ} (hY : Y.PosDef) {w : n → ℂ}
    (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re := by
  rw [re_herm]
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

private lemma posDef_of_re_herm {n : Type} [Fintype n] {Z : Matrix n n ℝ} (hZ : Zᵀ = Z)
    (h : ∀ w : n → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ (Z.map ofReal *ᵥ w)).re) : Z.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hZ]
  · have hw : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      funext i
      simpa using congrFun h0 i
    have := h _ hw
    rw [re_herm] at this
    simpa using this

private lemma map_mul_fromRows (γ : Mat g ℤ) (τ : Pt g) :
    γ.map (Int.cast : ℤ → ℂ) * fromRows τ (1 : Pt g) =
      fromRows ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (den γ τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one, den]

private lemma symplectic_blocks (γ : Sp g) :
    (spR ℂ γ).toBlocks₂₁ᵀ * (spR ℂ γ).toBlocks₁₁ = (spR ℂ γ).toBlocks₁₁ᵀ * (spR ℂ γ).toBlocks₂₁ ∧
    (spR ℂ γ).toBlocks₁₁ᵀ * (spR ℂ γ).toBlocks₂₂ - (spR ℂ γ).toBlocks₂₁ᵀ * (spR ℂ γ).toBlocks₁₂ = 1 ∧
    (spR ℂ γ).toBlocks₂₂ᵀ * (spR ℂ γ).toBlocks₁₂ = (spR ℂ γ).toBlocks₁₂ᵀ * (spR ℂ γ).toBlocks₂₂ := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have hJ : (J (Fin g) ℤ).map (Int.castRingHom ℂ) = fromBlocks 0 (-1) 1 0 := by
    simp only [J, fromBlocks_map]
    congr 1 <;> ext i j <;> simp [one_apply, apply_ite]
  have hM : γ.1.map (Int.castRingHom ℂ) = fromBlocks (spR ℂ γ).toBlocks₁₁ (spR ℂ γ).toBlocks₁₂
      (spR ℂ γ).toBlocks₂₁ (spR ℂ γ).toBlocks₂₂ := (fromBlocks_toBlocks _).symm
  rw [hJ, hM, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg, neg_mul, ← sub_eq_add_neg] at h1 h2 h4
  exact ⟨sub_eq_zero.mp h1, by rw [← neg_sub, h2, neg_neg], sub_eq_zero.mp h4⟩

private lemma conjTranspose_of_real {m n : Type} (N : Matrix m n ℂ) (h : ∀ i k, star (N i k) = N i k) :
    Nᴴ = Nᵀ := by
  ext i k
  simp [conjTranspose_apply, h]

private lemma sub_conjTranspose_of_symm {σ : Pt g} (hσ : σᵀ = σ) :
    σ - σᴴ = (2 * I) • (σ.map im).map ofReal := by
  ext i k
  have hik : σ k i = σ i k := by simpa using congrFun (congrFun hσ i) k
  apply Complex.ext
  · simp [conjTranspose_apply, hik]
  · simp [conjTranspose_apply, hik]
    ring

private lemma act_siegel (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    (den γ.1 τ).det ≠ 0 ∧ act γ.1 τ ∈ siegel g ∧
      spR ℂ γ * fromRows τ (1 : Pt g) = fromRows (act γ.1 τ) (1 : Pt g) * den γ.1 τ := by
  obtain ⟨hCA, hAD, hDB⟩ := symplectic_blocks γ
  have hDA : (spR ℂ γ).toBlocks₂₂ᵀ * (spR ℂ γ).toBlocks₁₁ -
      (spR ℂ γ).toBlocks₁₂ᵀ * (spR ℂ γ).toBlocks₂₁ = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have hreal : ∀ i k, star (spR ℂ γ i k) = spR ℂ γ i k := fun i k => by simp [spR]
  have ha := conjTranspose_of_real (spR ℂ γ).toBlocks₁₁ fun i k => hreal _ _
  have hb := conjTranspose_of_real (spR ℂ γ).toBlocks₁₂ fun i k => hreal _ _
  have hc := conjTranspose_of_real (spR ℂ γ).toBlocks₂₁ fun i k => hreal _ _
  have hd := conjTranspose_of_real (spR ℂ γ).toBlocks₂₂ fun i k => hreal _ _
  set a := (spR ℂ γ).toBlocks₁₁
  set b := (spR ℂ γ).toBlocks₁₂
  set c := (spR ℂ γ).toBlocks₂₁
  set d := (spR ℂ γ).toBlocks₂₂
  have hj : den γ.1 τ = c * τ + d := rfl
  have hact : act γ.1 τ = (a * τ + b) * (den γ.1 τ)⁻¹ := rfl
  set X := a * τ + b with hX
  set j := den γ.1 τ
  have hτT : τᵀ = τ := hτ.1
  have hY : (τ.map im).PosDef := hτ.2
  have E1 : jᵀ * X = Xᵀ * j := by
    have e : jᵀ * X - Xᵀ * j = τ * (cᵀ * a - aᵀ * c) * τ + τ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [transpose_add, transpose_mul, hτT]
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
    rw [e, ← sub_conjTranspose_of_symm hτT]
    noncomm_ring
  have hinj : ∀ w, j *ᵥ w = 0 → w = 0 := by
    intro w hw
    by_contra hne
    have hpos := re_herm_pos hY hne
    have h0 : star w ⬝ᵥ ((jᴴ * X - Xᴴ * j) *ᵥ w) = 0 := by
      rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_zero,
        dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, hw, star_zero, zero_dotProduct]
    rw [E2, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · simp at h
    · rw [h] at hpos
      simp at hpos
  have hdet : j.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact hv (hinj v hv0)
  have hu : IsUnit j.det := isUnit_iff_ne_zero.mpr hdet
  have hjK : j * j⁻¹ = 1 := mul_nonsing_inv j hu
  have hKj : j⁻¹ * j = 1 := nonsing_inv_mul j hu
  have hsym : (X * j⁻¹)ᵀ = X * j⁻¹ := by
    calc (X * j⁻¹)ᵀ = (j⁻¹)ᵀ * (Xᵀ * j) * j⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, hjK, mul_one]
      _ = (j * j⁻¹)ᵀ * X * j⁻¹ := by
          rw [← E1, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = X * j⁻¹ := by rw [hjK, transpose_one, one_mul]
  have e1 : (j⁻¹)ᴴ * (jᴴ * X) * j⁻¹ = X * j⁻¹ := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, hjK, conjTranspose_one, one_mul]
  have e2 : (j⁻¹)ᴴ * (Xᴴ * j) * j⁻¹ = (X * j⁻¹)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hjK, mul_one, conjTranspose_mul]
  have hZ : ((X * j⁻¹).map im).map ofReal = (j⁻¹)ᴴ * (τ.map im).map ofReal * j⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    rw [← sub_conjTranspose_of_symm hsym, ← e2, ← e1, ← Matrix.sub_mul, ← Matrix.mul_sub, E2,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hdet, ⟨?_, ?_⟩, ?_⟩
  · rw [hact]
    exact hsym
  · rw [hact]
    refine posDef_of_re_herm (by rw [← transpose_map, hsym]) fun w hw => ?_
    have hKw : j⁻¹ *ᵥ w ≠ 0 := by
      intro h0
      apply hw
      rw [← one_mulVec w, ← hjK, ← mulVec_mulVec, h0, mulVec_zero]
    rw [hZ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    exact re_herm_pos hY hKw
  · rw [hact, fromRows_mul, Matrix.mul_assoc, hKj, mul_one, one_mul]
    exact map_mul_fromRows γ.1 τ

private lemma act_mul (γ γ' : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (γ' * γ).1 τ = act γ'.1 (act γ.1 τ) := by
  obtain ⟨hd1, hs1, he1⟩ := act_siegel γ hτ
  obtain ⟨hd2, -, he2⟩ := act_siegel γ' hs1
  have hmul : spR ℂ (γ' * γ) = spR ℂ γ' * spR ℂ γ :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have key : spR ℂ (γ' * γ) * fromRows τ (1 : Pt g) =
      fromRows (act γ'.1 (act γ.1 τ) * (den γ'.1 (act γ.1 τ) * den γ.1 τ))
        (den γ'.1 (act γ.1 τ) * den γ.1 τ) := by
    rw [hmul, Matrix.mul_assoc, he1, ← Matrix.mul_assoc, he2, Matrix.mul_assoc, fromRows_mul,
      one_mul]
  obtain ⟨hN, hD⟩ := fromRows_inj ((map_mul_fromRows (γ' * γ).1 τ).symm.trans key)
  have hu : IsUnit (den γ'.1 (act γ.1 τ) * den γ.1 τ).det := by
    rw [det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hd2 hd1)
  rw [act, hN, hD, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one]

theorem J2_holds : J2 := by
  intro g
  have hsc : ∀ τ ∈ siegel g, sym (upperTriangleCoords τ) = τ := fun τ hτ => by
    ext i k
    simp only [sym, upperTriangleCoords, of_apply]
    split_ifs with h
    · rfl
    · exact hτ.1.apply i k
  have hcs : ∀ v : SymmetricCoordinateSpace g, upperTriangleCoords (sym v) = v ∧ (sym v).IsSymm := fun v => by
    refine ⟨funext fun p => by simp [upperTriangleCoords, sym, p.2], IsSymm.ext fun i k => ?_⟩
    simp only [sym, of_apply]
    split_ifs with h1 h2 h2
    · obtain rfl := le_antisymm h2 h1
      rfl
    · rfl
    · rfl
    · exact absurd (le_total i k) (by tauto)
  refine ⟨hsc, hcs, fun v _ => ?_, fun γ v hv => ?_⟩
  · have h1 : act (1 : Sp g).1 (sym v) = sym v := by
      have h1 : (1 : Mat g ℂ) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      simp only [act, den, OneMemClass.coe_one, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
      rw [h1]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, one_mul, add_zero, zero_mul, zero_add, inv_one, mul_one]
    rw [actV, h1, (hcs v).1]
  · have hτ : sym v ∈ siegel g := hv
    obtain ⟨hd, hs, he⟩ := act_siegel γ hτ
    have hsa : sym (actV γ v) = act γ.1 (sym v) := hsc _ hs
    refine ⟨hd, ?_, ?_, fun γ' => ?_⟩
    · show sym (actV γ v) ∈ siegel g
      rw [hsa]
      exact hs
    · rw [hsa]
      exact he
    · show upperTriangleCoords (act (γ' * γ).1 (sym v)) = upperTriangleCoords (act γ'.1 (sym (actV γ v)))
      rw [hsa, act_mul γ γ' hτ]

end SiegelZilberPink.AxSchanuelOnArc
