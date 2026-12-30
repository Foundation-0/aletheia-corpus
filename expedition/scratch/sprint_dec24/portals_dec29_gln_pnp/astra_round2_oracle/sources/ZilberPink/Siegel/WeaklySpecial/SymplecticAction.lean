import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex
open scoped ComplexOrder

variable {g : ℕ}

private def numer (a : Mat g ℂ) (τ : Pt g) : Pt g := a.toBlocks₁₁ * τ + a.toBlocks₁₂

private def denom (a : Mat g ℂ) (τ : Pt g) : Pt g := a.toBlocks₂₁ * τ + a.toBlocks₂₂

private def IsRealSymplectic (a : Mat g ℂ) : Prop :=
  a ∈ symplecticGroup (Fin g) ℂ ∧ a.map (starRingEnd ℂ) = a

private theorem map_J {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

private theorem map_mem_symplecticGroup {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {a : Mat g R} (h : a ∈ symplecticGroup (Fin g) R) : a.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  have := congrArg (fun M => M.map f) h
  simpa [Matrix.map_mul, transpose_map, map_J] using this

private theorem isRealSymplectic_ratCast {α : Mat g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) :
    IsRealSymplectic (α.map (Rat.cast : ℚ → ℂ)) := by
  refine ⟨map_mem_symplecticGroup (Rat.castHom ℂ) h, ?_⟩
  ext i j
  simp

private theorem isRealSymplectic_intCast (γ : Sp g) : IsRealSymplectic (γ.1.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨map_mem_symplecticGroup (Int.castRingHom ℂ) γ.2, ?_⟩
  ext i j
  simp

private theorem blocks_of_mem {R : Type} [CommRing R] {a : Mat g R}
    (h : a ∈ symplecticGroup (Fin g) R) :
    a.toBlocks₂₁ᵀ * a.toBlocks₁₁ - a.toBlocks₁₁ᵀ * a.toBlocks₂₁ = 0 ∧
    a.toBlocks₂₁ᵀ * a.toBlocks₁₂ - a.toBlocks₁₁ᵀ * a.toBlocks₂₂ = -1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₁ - a.toBlocks₁₂ᵀ * a.toBlocks₂₁ = 1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₂ - a.toBlocks₁₂ᵀ * a.toBlocks₂₂ = 0 := by
  rw [SymplecticGroup.mem_iff'] at h
  rw [← fromBlocks_toBlocks a] at h
  simp only [fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, neg_mul,
    ← sub_eq_add_neg] at h
  exact h

private theorem symplectic_form_identity {A B C D τ X : Pt g} (h₁ : Cᵀ * A - Aᵀ * C = 0)
    (h₂ : Cᵀ * B - Aᵀ * D = -1) (h₃ : Dᵀ * A - Bᵀ * C = 1) (h₄ : Dᵀ * B - Bᵀ * D = 0) :
    (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) = τ - X := by
  have e : (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) =
      X * (Cᵀ * A - Aᵀ * C) * τ + X * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * τ +
        (Dᵀ * B - Bᵀ * D) := by noncomm_ring
  rw [e, h₁, h₂, h₃, h₄]
  noncomm_ring

private theorem denom_transpose_mul {a : Mat g ℂ} (ha : a ∈ symplecticGroup (Fin g) ℂ) {τ : Pt g}
    (hτ : τ.IsSymm) : (denom a τ)ᵀ * numer a τ = (numer a τ)ᵀ * denom a τ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := blocks_of_mem ha
  have e := symplectic_form_identity (X := τ) (τ := τ) h₁ h₂ h₃ h₄
  rw [sub_self, sub_eq_zero] at e
  have hT : τᵀ = τ := hτ
  simp only [denom, numer, transpose_add, transpose_mul, hT]
  exact e

private theorem conjTranspose_eq_transpose {m n : Type} {M : Matrix m n ℂ}
    (h : M.map (starRingEnd ℂ) = M) : Mᴴ = Mᵀ := by
  ext i j
  simpa using congrFun (congrFun h j) i

private theorem denom_conjTranspose_mul {a : Mat g ℂ} (ha : IsRealSymplectic a) (τ : Pt g) :
    (denom a τ)ᴴ * numer a τ - (numer a τ)ᴴ * denom a τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := blocks_of_mem ha.1
  have hb : ∀ M : Pt g, (M = a.toBlocks₁₁ ∨ M = a.toBlocks₁₂ ∨ M = a.toBlocks₂₁ ∨
      M = a.toBlocks₂₂) → Mᴴ = Mᵀ := by
    intro M hM
    apply conjTranspose_eq_transpose
    rcases hM with rfl | rfl | rfl | rfl <;> (conv_rhs => rw [← ha.2]) <;> rfl
  simp only [denom, numer, conjTranspose_add, conjTranspose_mul, hb _ (Or.inl rfl),
    hb _ (Or.inr (Or.inl rfl)), hb _ (Or.inr (Or.inr (Or.inl rfl))),
    hb _ (Or.inr (Or.inr (Or.inr rfl)))]
  exact symplectic_form_identity h₁ h₂ h₃ h₄

private theorem sub_conjTranspose_of_symm {τ : Pt g} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  have e : τ j i = τ i j := by simpa using congrFun (congrFun hτ i) j
  simp [conjTranspose_apply, e, Complex.ext_iff]
  ring

private theorem star_dot_ofReal (Y : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    star (fun i => (x i : ℂ)) ⬝ᵥ (Y.map ofReal *ᵥ fun i => (x i : ℂ)) =
      ((x ⬝ᵥ (Y *ᵥ x) : ℝ) : ℂ) := by
  simp [dotProduct, mulVec]

private theorem star_dot_map_ofReal (Y : Matrix (Fin g) (Fin g) ℝ) (hY : Y.IsHermitian)
    (v : Fin g → ℂ) : star v ⬝ᵥ (Y.map ofReal *ᵥ v) =
      (((fun i => (v i).re) ⬝ᵥ (Y *ᵥ fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ (Y *ᵥ fun i => (v i).im) : ℝ) : ℂ) := by
  have hs : ∀ i j, Y i j = Y j i := fun i j => by simpa using congrFun (congrFun hY j) i
  apply Complex.ext
  · simp [dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib]
  · simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_apply, mul_im, mul_re,
      conj_re, conj_im, ofReal_re, ofReal_im, RCLike.star_def, Complex.im_sum]
    simp only [Finset.sum_add_distrib, zero_mul, sub_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun x y => (v x).im * (Y x y * (v y).re)), add_neg_eq_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
    ring

private theorem posDef_of_map_ofReal {Y : Matrix (Fin g) (Fin g) ℝ} (h : (Y.map ofReal).PosDef) :
    Y.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simpa [conjTranspose_apply] using this
  · have hx' : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0; apply hx; ext i; simpa using congrFun h0 i
    have := h.dotProduct_mulVec_pos hx'
    rw [star_dot_ofReal] at this
    simpa using (Complex.zero_lt_real.mp this)

private theorem posDef_map_ofReal {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    (Y.map ofReal).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (h.1.map _ fun r => by simp) fun v hv => ?_
  rw [star_dot_map_ofReal Y h.1 v]
  have nonneg : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (h.dotProduct_mulVec_pos hx).le
  apply Complex.zero_lt_real.mpr
  by_cases ha : (fun i => (v i).re) = 0
  · have hb : (fun i => (v i).im) ≠ 0 := by
      intro hb; apply hv; funext i
      exact Complex.ext (by simpa using congrFun ha i) (by simpa using congrFun hb i)
    have := h.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).re]
  · have := h.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).im]

private theorem denom_det_ne_zero {a : Mat g ℂ} (ha : IsRealSymplectic a) {τ : Pt g} (hτ : τ ∈ siegel g) :
    (denom a τ).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hpos := (posDef_map_ofReal hτ.2).dotProduct_mulVec_pos hv
  have e := denom_conjTranspose_mul ha τ
  rw [sub_conjTranspose_of_symm hτ.1] at e
  have h : star v ⬝ᵥ (((denom a τ)ᴴ * numer a τ - (numer a τ)ᴴ * denom a τ) *ᵥ v) = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMv, mulVec_zero, sub_zero,
      dotProduct_mulVec, ← star_mulVec, hMv, star_zero, zero_dotProduct]
  rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h
  rcases h with h | h
  · simp [Complex.ext_iff] at h
  · exact hpos.ne' h

private theorem mem_siegel {a : Mat g ℂ} (ha : IsRealSymplectic a) {τ : Pt g} (hτ : τ ∈ siegel g) :
    numer a τ * (denom a τ)⁻¹ ∈ siegel g := by
  set P := numer a τ with hP
  set M := denom a τ with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (denom_det_ne_zero ha hτ)
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M hu
  have hsym : (P * M⁻¹).IsSymm := by
    have e := denom_transpose_mul ha.1 hτ.1
    show (P * M⁻¹)ᵀ = P * M⁻¹
    calc (P * M⁻¹)ᵀ = (M⁻¹)ᵀ * (Pᵀ * M) * M⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, hMM, mul_one]
      _ = (M⁻¹)ᵀ * (Mᵀ * P) * M⁻¹ := by rw [e]
      _ = (M * M⁻¹)ᵀ * P * M⁻¹ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = P * M⁻¹ := by rw [hMM, transpose_one, Matrix.one_mul]
  refine ⟨hsym, posDef_of_map_ofReal ?_⟩
  have hIm : ((P * M⁻¹).map im).map ofReal = (M⁻¹)ᴴ * (τ.map im).map ofReal * M⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    have hMM' : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, hMM, conjTranspose_one]
    rw [← sub_conjTranspose_of_symm hsym, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← sub_conjTranspose_of_symm hτ.1, ← denom_conjTranspose_mul ha τ, conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hMM', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← hP, ← hM, hMM, Matrix.mul_one]
  rw [hIm]
  exact (posDef_map_ofReal hτ.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det _ hu)))

private theorem toBlocks_mul (b a : Mat g ℂ) :
    (b * a).toBlocks₁₁ = b.toBlocks₁₁ * a.toBlocks₁₁ + b.toBlocks₁₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₁₂ = b.toBlocks₁₁ * a.toBlocks₁₂ + b.toBlocks₁₂ * a.toBlocks₂₂ ∧
    (b * a).toBlocks₂₁ = b.toBlocks₂₁ * a.toBlocks₁₁ + b.toBlocks₂₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₂₂ = b.toBlocks₂₁ * a.toBlocks₁₂ + b.toBlocks₂₂ * a.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, mul_apply, Fintype.sum_sum_type]

private theorem numer_denom_mul (b a : Mat g ℂ) (τ : Pt g) (hu : IsUnit (denom a τ).det) :
    numer (b * a) τ = numer b (numer a τ * (denom a τ)⁻¹) * denom a τ ∧
    denom (b * a) τ = denom b (numer a τ * (denom a τ)⁻¹) * denom a τ := by
  have h := nonsing_inv_mul (denom a τ) hu
  obtain ⟨e₁₁, e₁₂, e₂₁, e₂₂⟩ := toBlocks_mul b a
  simp only [numer, denom] at h ⊢
  rw [e₁₁, e₁₂, e₂₁, e₂₂]
  constructor <;>
  · simp only [add_mul, Matrix.mul_assoc, h, Matrix.mul_one]
    noncomm_ring

private theorem moebius_mul₂ (b a : Mat g ℂ) (τ : Pt g) (hu : IsUnit (denom a τ).det) :
    numer (b * a) τ * (denom (b * a) τ)⁻¹ =
      numer b (numer a τ * (denom a τ)⁻¹) * (denom b (numer a τ * (denom a τ)⁻¹))⁻¹ := by
  obtain ⟨h₁, h₂⟩ := numer_denom_mul b a τ hu
  rw [h₁, h₂, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (denom a τ),
    mul_nonsing_inv _ hu, Matrix.one_mul]

private theorem fromRows_moebius (a : Mat g ℂ) (τ : Pt g) (hu : IsUnit (denom a τ).det) :
    fromRows (numer a τ * (denom a τ)⁻¹) (1 : Pt g) = a * fromRows τ (1 : Pt g) * (denom a τ)⁻¹ := by
  have e : a * fromRows τ (1 : Pt g) = fromRows (numer a τ) (denom a τ) := by
    conv_lhs => rw [← fromBlocks_toBlocks a]
    rw [fromBlocks_mul_fromRows]
    simp [numer, denom]
  rw [e, fromRows_mul, mul_nonsing_inv _ hu]

private theorem complexStructure_act_rat (hL1 : L1) {α : Mat g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {τ : Pt g}
    (hτ : τ ∈ siegel g) : cx (rationalSiegelAction α τ) = toR α * cx τ * (toR α)⁻¹ := by
  set a := α.map (Rat.cast : ℚ → ℂ)
  have ha := isRealSymplectic_ratCast hα
  have hu : IsUnit (denom a τ).det := isUnit_iff_ne_zero.mpr (denom_det_ne_zero ha hτ)
  have hτ' : rationalSiegelAction α τ ∈ siegel g := mem_siegel ha hτ
  have hR : toR α ∈ symplecticGroup (Fin g) ℝ := map_mem_symplecticGroup (Rat.castHom ℝ) hα
  have hmapR : (toR α).map ofReal = a := by ext i j; simp [toR, a]
  have hmul : ∀ M N : Mat g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  have hmapinv : ((toR α)⁻¹).map ofReal = a⁻¹ := by
    refine (inv_eq_left_inv ?_).symm
    rw [← hmapR, ← hmul, nonsing_inv_mul _ (SymplecticGroup.symplectic_det hR)]
    simp
  have haa : a⁻¹ * a = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det ha.1)
  have hcx : IsComplexStructureOf τ (cx τ) := (((hL1 g).1 τ hτ).2.2.2.2 (cx τ)).mpr rfl
  refine ((((hL1 g).1 _ hτ').2.2.2.2 _).mp ?_).symm
  show (toR α * cx τ * (toR α)⁻¹).map ofReal * fromRows (rationalSiegelAction α τ) (1 : Pt g) =
    I • fromRows (rationalSiegelAction α τ) (1 : Pt g)
  have hrow : fromRows (rationalSiegelAction α τ) (1 : Pt g) = a * fromRows τ (1 : Pt g) * (denom a τ)⁻¹ :=
    fromRows_moebius a τ hu
  rw [hmul, hmul, hmapR, hmapinv, hrow]
  calc a * (cx τ).map ofReal * a⁻¹ * (a * fromRows τ (1 : Pt g) * (denom a τ)⁻¹)
      = a * ((cx τ).map ofReal * fromRows τ (1 : Pt g)) * (denom a τ)⁻¹ := by
        rw [show ∀ (X : Mat g ℂ) (Ω : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ) (N : Pt g),
            a * X * a⁻¹ * (a * Ω * N) = a * X * (a⁻¹ * a) * Ω * N from
            fun X Ω N => by simp only [Matrix.mul_assoc], haa, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = I • (a * fromRows τ (1 : Pt g) * (denom a τ)⁻¹) := by
        rw [hcx, Matrix.mul_smul, Matrix.smul_mul]

private theorem continuousOn_moebius {a : Mat g ℂ} (ha : IsRealSymplectic a) :
    ContinuousOn (fun τ => numer a τ * (denom a τ)⁻¹) (siegel g) := by
  intro τ hτ
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
  · exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  · refine ContinuousAt.comp (continuousAt_matrix_inv _ ?_)
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (denom_det_ne_zero ha hτ)

theorem L2_holds : L2 := by
  intro g
  have hactQ : ∀ (α : Mat g ℚ) (τ : Pt g),
      rationalSiegelAction α τ = numer (α.map (Rat.cast : ℚ → ℂ)) τ * (denom (α.map (Rat.cast : ℚ → ℂ)) τ)⁻¹ :=
    fun _ _ => rfl
  refine ⟨fun γ τ => ?_, fun γ => ?_, fun τ => ?_, fun α hα => ?_⟩
  · have e : (toQ γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by
      ext i j
      simp [toQ]
    rw [hactQ, e]
    rfl
  · refine ⟨map_mem_symplecticGroup (Int.castRingHom ℚ) γ.2, fun τ hτ => ?_⟩
    have hne : (den γ.1 τ).det ≠ 0 := denom_det_ne_zero (isRealSymplectic_intCast γ) hτ
    refine ⟨hne, fun δ => ?_⟩
    have e : ((δ * γ).1).map (Int.cast : ℤ → ℂ) =
        δ.1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ) :=
      Matrix.map_mul (f := Int.castRingHom ℂ)
    exact (e ▸ (numer_denom_mul (δ.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) τ
      (isUnit_iff_ne_zero.mpr hne)).2 :)
  · have e₁ : (1 : Mat g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 := by
      rw [fromBlocks_one]
      simp
    have e₂ : (-1 : Mat g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks (-1) 0 0 (-1) := by
      ext (i | i) (j | j) <;> simp [one_apply, apply_ite]
    have hneg : (-1 : Pt g)⁻¹ = -1 := inv_eq_left_inv (by simp)
    refine ⟨?_, ?_⟩
    · rw [hactQ, e₁]
      simp only [numer, denom, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, inv_one,
        Matrix.mul_one]
    · simp [hactQ, e₂, numer, denom, hneg]
  · have ha := isRealSymplectic_ratCast hα
    refine ⟨continuousOn_moebius ha, fun τ hτ => ⟨mem_siegel ha hτ, complexStructure_act_rat L1_holds hα hτ,
      fun β _ => ?_⟩⟩
    have e : (β * α).map (Rat.cast : ℚ → ℂ) = β.map (Rat.cast : ℚ → ℂ) * α.map (Rat.cast : ℚ → ℂ) :=
      Matrix.map_mul (f := Rat.castHom ℂ)
    rw [hactQ, hactQ β, hactQ α, e]
    exact moebius_mul₂ _ _ τ (isUnit_iff_ne_zero.mpr (denom_det_ne_zero ha hτ))

end SiegelZilberPink
