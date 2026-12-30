import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.TraceProjector
import ZilberPink.Siegel.WeaklySpecial.BoundedModel
import ZilberPink.Siegel.WeaklySpecial.TangentSlice
import ZilberPink.Siegel.WeaklySpecial.CayleyInterpolation
set_option autoImplicit false

namespace SiegelZilberPink
open Matrix Polynomial

section Algebra
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma exists_inv_eq_aeval (M : Matrix n n ℝ) (h : IsUnit M.det) :
    ∃ p : ℝ[X], M⁻¹ = aeval M p := by
  have hc : M.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have hdet := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, mul_zero] at hdet
    exact h.ne_zero hdet
  have h2 : aeval M (X * M.charpoly.divX + C (M.charpoly.coeff 0)) = 0 := by
    rw [X_mul_divX_add]; exact Matrix.aeval_self_charpoly M
  simp only [map_add, map_mul, aeval_X, aeval_C] at h2
  refine ⟨-C (M.charpoly.coeff 0)⁻¹ * M.charpoly.divX, Matrix.inv_eq_right_inv ?_⟩
  rw [map_mul, map_neg, aeval_C, Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul,
    mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left h2, Algebra.algebraMap_eq_smul_one, smul_neg,
    neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma mul_aeval_mul_mem (V : Submodule ℝ (Matrix n n ℝ)) {J₀ Y : Matrix n n ℝ}
    (hbr : ∀ a ∈ V, ∀ b ∈ V, a * b - b * a ∈ V) (hJ : ∀ a ∈ V, J₀ * a - a * J₀ ∈ V)
    (hY : Y ∈ V) (hanti : J₀ * Y + Y * J₀ = 0) (p : ℝ[X]) : Y * aeval Y p * J₀ ∈ V := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hpow : ∀ k : ℕ, Y ^ (k + 1) * J₀ ∈ V := by
    intro k
    induction k with
    | zero =>
      have h := hJ Y hY
      rw [hJY, ← neg_add', ← two_smul ℝ, ← smul_neg] at h
      simpa using (V.smul_mem_iff two_ne_zero).mp h
    | succ k ih =>
      have h := hbr Y hY _ ih
      have hc : Y ^ (k + 1) * J₀ * Y = -(Y ^ (k + 2) * J₀) := by
        rw [mul_assoc, hJY, mul_neg, ← mul_assoc, ← pow_succ]
      rw [hc, sub_neg_eq_add, ← mul_assoc, ← pow_succ', ← two_smul ℝ] at h
      exact (V.smul_mem_iff two_ne_zero).mp h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul]; exact V.add_mem hp hq
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      smul_mul_assoc, ← pow_succ']
    exact V.smul_mem a (hpow k)


private lemma comm_inv_of_anticomm {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) : J₀ * (1 - Y * Y)⁻¹ = (1 - Y * Y)⁻¹ * J₀ := by
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hWr : W * (1 - Y * Y) = 1 := nonsing_inv_mul _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hJYY : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hJY, neg_mul, mul_assoc, hJY, mul_neg,
      neg_neg, mul_assoc]
  calc J₀ * W = W * (1 - Y * Y) * J₀ * W := by rw [hWr, one_mul]
    _ = W * (J₀ * (1 - Y * Y)) * W := by rw [hJYY]; simp only [mul_assoc]
    _ = W * J₀ * ((1 - Y * Y) * W) := by simp only [mul_assoc]
    _ = W * J₀ := by rw [hWl, mul_one]

private lemma sub_eq_cayley {J J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ : J * (1 + Y) = (1 + Y) * J₀) (hu : IsUnit (1 - Y * Y).det) :
    J - J₀ = (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ := by
  have hJW := comm_inv_of_anticomm hanti hu
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have e1 : J = (1 + Y) * (J₀ * (1 - Y)) * W := by
    calc J = J * ((1 + Y) * (1 - Y) * W) := by
          rw [show (1 + Y) * (1 - Y) = 1 - Y * Y by noncomm_ring, hWl, mul_one]
      _ = J * (1 + Y) * (1 - Y) * W := by simp only [mul_assoc]
      _ = (1 + Y) * (J₀ * (1 - Y)) * W := by rw [hJ]; simp only [mul_assoc]
  have e2 : J₀ * (1 - Y) = (1 + Y) * J₀ := by
    rw [mul_sub, mul_one, hJY, add_mul, one_mul, sub_neg_eq_add]
  have e3 : (1 + Y) * ((1 + Y) * J₀) * W - J₀ =
      (1 + Y) * ((1 + Y) * J₀) * W - (1 - Y * Y) * W * J₀ := by rw [hWl, one_mul]
  rw [e1, e2, e3, mul_assoc (1 + Y) _ W, mul_assoc (1 + Y) J₀ W, hJW, two_smul]
  noncomm_ring

private lemma add_conj_cayley {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) (hu : IsUnit (1 - Y * Y).det) :
    (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ +
        J₀ * ((2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀) * J₀ =
      (2 : ℝ) • ((2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀) := by
  have hJW := comm_inv_of_anticomm hanti hu
  set W := (1 - Y * Y)⁻¹
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hY' : ∀ X, J₀ * (Y * X) = -(Y * (J₀ * X)) := fun X => by
    rw [← mul_assoc, hJY, neg_mul, mul_assoc]
  have hW' : ∀ X, J₀ * (W * X) = W * (J₀ * X) := fun X => by
    rw [← mul_assoc, hJW, mul_assoc]
  simp only [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hY', hW', hJ₀,
    mul_neg, neg_mul, neg_neg, mul_one, smul_add, smul_neg]
  module

private lemma anticomm_cayley {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) :
    J₀ * ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) + (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀ = 0 := by
  have hJW := comm_inv_of_anticomm hanti hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hJY, neg_mul, mul_assoc,
    hJW, mul_assoc, ← smul_add, neg_add_cancel, smul_zero]

private lemma comm_mul_of_anticomm {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) : J₀ * (Y * J₀) - Y * J₀ * J₀ = (2 : ℝ) • Y := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [← mul_assoc, hJY, neg_mul, mul_assoc, hJ₀, two_smul]; noncomm_ring

end Algebra

variable {g : ℕ}


private lemma commutator_mem_realSpan₂ {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) :
    ∀ Y ∈ rs 𝔩, cx τ * Y - Y * cx τ ∈ rs 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have := add_mem hx hy
    rwa [show cx τ * x - x * cx τ + (cx τ * y - y * cx τ) = cx τ * (x + y) - (x + y) * cx τ by
      noncomm_ring] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at this

private lemma siegelQuadForm_mul_isSymm {τ : Pt g} (hτ : τ ∈ siegel g) {Y : Mat g ℝ} (hY : IsSymplecticLie Y)
    (hanti : cx τ * Y + Y * cx τ = 0) : (qf τ * Y).IsSymm := by
  obtain ⟨-, hC, -⟩ := (L1_holds g).1 τ hτ
  unfold IsSymplecticLie at hY hC
  have hYt : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left hY
  have hCt : (cx τ)ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * cx τ) := eq_neg_of_add_eq_zero_left hC
  have hYC : Y * cx τ = -(cx τ * Y) := eq_neg_of_add_eq_zero_right hanti
  unfold IsSymm qf
  rw [transpose_mul, transpose_neg, transpose_mul, J_transpose]
  calc Yᵀ * -((cx τ)ᵀ * -J (Fin g) ℝ) = Yᵀ * ((cx τ)ᵀ * J (Fin g) ℝ) := by simp
    _ = -(Yᵀ * J (Fin g) ℝ * cx τ) := by rw [hCt]; noncomm_ring
    _ = J (Fin g) ℝ * (Y * cx τ) := by rw [hYt]; noncomm_ring
    _ = -(J (Fin g) ℝ * cx τ) * Y := by rw [hYC]; noncomm_ring

theorem L8_holds : L8 := by
  intro g 𝔩 τ₀ hN τ hτ
  have hτ₀ : τ₀ ∈ siegel g := hN.1
  obtain ⟨hJ₀sq, hJ₀sp, hQ, -⟩ := (L1_holds g).1 τ₀ hτ₀
  obtain ⟨hs, hun⟩ := (L6_holds g τ₀ hτ₀).1 τ hτ
  have h7 := L7_holds g τ₀ hτ₀
  set s := co τ₀ τ with hs_def
  set Y := sliceRealPart τ₀ s with hY_eq_gm_hM
  have hsymm : s.IsSymm := hs.1
  obtain ⟨hYsp, hYanti'⟩ := h7.1 s hsymm
  have hanti : cx τ₀ * Y + Y * cx τ₀ = 0 := by simpa [anti] using hYanti'
  obtain ⟨hint, hpos⟩ := h7.2.2.1 s hs
  rw [hun] at hint
  have hslice : s ∈ slice 𝔩 τ₀ ↔ Y ∈ rs 𝔩 := by
    rw [((h7.2.2.2 𝔩 hN).1 s)]; simp [hsymm, hY_eq_gm_hM]
  have hu : IsUnit (1 - Y * Y).det := by
    have := hpos.det_pos.ne'
    rw [det_mul] at this
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul this)
  have hbr := ((L3_holds g).2.2 𝔩).2.2.1
  have hJ := commutator_mem_realSpan₂ hN
  have hD := sub_eq_cayley hanti hint hu
  rw [hslice]
  simp only [ws, Set.mem_ofPred_eq, hτ, true_and, hD]
  constructor
  · intro hmem
    have hconj := (L5_holds g 𝔩 τ₀ hN).1 _ hmem
    have h1 := add_conj_cayley hanti hJ₀sq hu
    have hY₁J : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * cx τ₀ ∈ rs 𝔩 := by
      have := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ hmem hconj)
      rw [h1, smul_smul] at this
      simpa using this
    have ha₁ := anticomm_cayley hanti hu
    have hY₁ : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ ∈ rs 𝔩 := by
      have := hJ _ hY₁J
      rw [comm_mul_of_anticomm ha₁ hJ₀sq] at this
      simpa using (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
    obtain ⟨q, hq⟩ := cayley_transform_interpolation (SymplecticIndex g) (qf τ₀) Y hQ (siegelQuadForm_mul_isSymm hτ₀ hYsp hanti) hpos
    have hYJ : Y * cx τ₀ ∈ rs 𝔩 := by
      have := mul_aeval_mul_mem _ hbr hJ hY₁ ha₁ q
      rwa [← hq] at this
    have := hJ _ hYJ
    rw [comm_mul_of_anticomm hanti hJ₀sq] at this
    exact (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
  · intro hmem
    obtain ⟨p, hp⟩ := exists_inv_eq_aeval _ hu
    have := mul_aeval_mul_mem _ hbr hJ hmem hanti (C 2 * (1 + X) * p.comp (1 - X * X))
    convert this using 1
    simp only [map_mul, map_add, map_one, aeval_X, aeval_C, aeval_comp, map_sub, hp]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, add_mul, mul_one, mul_assoc, smul_add]

end SiegelZilberPink
