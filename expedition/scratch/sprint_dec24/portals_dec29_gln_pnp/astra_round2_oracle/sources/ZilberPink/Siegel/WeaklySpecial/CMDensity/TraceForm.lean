import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.BoundedModel
import ZilberPink.Siegel.WeaklySpecial.TangentSlice
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.TraceForm
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

lemma trace_eq_zero_of_anticommute_left {g : ℕ} (J W : Mat g ℝ) (hJ : J * J = -1)
    (hW : J * W = -(W * J)) : W.trace = 0 := by
  have h1 : (W * J * J).trace = -W.trace := by
    rw [Matrix.mul_assoc, hJ, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h2 : (W * J * J).trace = W.trace := by
    rw [Matrix.trace_mul_comm (W * J) J, ← Matrix.mul_assoc, hW, Matrix.neg_mul,
      Matrix.mul_assoc, hJ, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  linarith

lemma trace_mul_mul_transpose_pos {n : Type} [Fintype n] [DecidableEq n]
    (Z P : Matrix n n ℝ) (hP : P.PosDef) (hZ : Z ≠ 0) : 0 < (Z * P * Zᵀ).trace := by
  have key : ∀ i, (Z * P * Zᵀ).diag i = Z i ⬝ᵥ (P *ᵥ Z i) := fun i => by
    simp [Matrix.diag, Matrix.mul_mul_apply]
  obtain ⟨i, hi⟩ : ∃ i, Z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hZ (funext h)
  unfold Matrix.trace
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [key]
    by_cases hj : Z j = 0
    · simp [hj]
    · simpa using (hP.dotProduct_mulVec_pos hj).le
  · rw [key]
    simpa using hP.dotProduct_mulVec_pos hi

open scoped MatrixOrder in
lemma trace_sq_mul_pos {g : ℕ} (Q Y P : Mat g ℝ) (hQ : Q.PosDef) (hP : P.PosDef)
    (hQY : Q * Y = Yᵀ * Q) (hY : Y ≠ 0) : 0 < (Y * Y * (P * Q)).trace := by
  obtain ⟨C, hC⟩ : ∃ C : Mat g ℝ, Q = Cᵀ * C := by
    refine ⟨CFC.sqrt Q, ?_⟩
    have h0 : 0 ≤ Q := hQ.posSemidef.nonneg
    have hs : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      have := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [hs, CFC.sqrt_mul_sqrt_self Q h0]
  have hCY : C * Y ≠ 0 := by
    intro h
    apply hY
    have hQY0 : Q * Y = 0 := by rw [hC, Matrix.mul_assoc, h, Matrix.mul_zero]
    have hu := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
    calc Y = Q⁻¹ * Q * Y := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, hQY0, Matrix.mul_zero]
  have e : (Y * Y * (P * Q)).trace = (C * Y * P * (C * Y)ᵀ).trace := by
    rw [show Y * Y * (P * Q) = (Y * Y * P) * Q by noncomm_ring,
      Matrix.trace_mul_comm (Y * Y * P) Q,
      show Q * (Y * Y * P) = (Q * Y) * Y * P by noncomm_ring, hQY, hC, Matrix.transpose_mul,
      show Yᵀ * (Cᵀ * C) * Y * P = (Yᵀ * Cᵀ) * (C * Y * P) by noncomm_ring,
      Matrix.trace_mul_comm (Yᵀ * Cᵀ) (C * Y * P)]
  rw [e]
  exact trace_mul_mul_transpose_pos (C * Y) P hP hCY

lemma neg_trace_mul_eq {g : ℕ} (J₀ J Y N : Mat g ℝ) (hJ₀ : J₀ * J₀ = -1)
    (hanti : J₀ * Y + Y * J₀ = 0) (hrel : J * (1 + Y) = (1 + Y) * J₀)
    (hMN : (1 - Y * Y) * N = 1) (hNM : N * (1 - Y * Y) = 1) :
    -(J₀ * J).trace = (2 * g : ℝ) + 2 * (Y * Y * N).trace := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hJYY : J₀ * (Y * Y) = Y * Y * J₀ := by
    calc J₀ * (Y * Y) = J₀ * Y * Y := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * Y := by rw [hJY]
      _ = -(Y * (J₀ * Y)) := by noncomm_ring
      _ = -(Y * -(Y * J₀)) := by rw [hJY]
      _ = Y * Y * J₀ := by noncomm_ring
  have hJM : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    calc J₀ * (1 - Y * Y) = J₀ - J₀ * (Y * Y) := by noncomm_ring
      _ = J₀ - Y * Y * J₀ := by rw [hJYY]
      _ = (1 - Y * Y) * J₀ := by noncomm_ring
  have hJN : J₀ * N = N * J₀ := by
    calc J₀ * N = (N * (1 - Y * Y)) * J₀ * N := by rw [hNM, Matrix.one_mul]
      _ = N * ((1 - Y * Y) * J₀) * N := by noncomm_ring
      _ = N * (J₀ * (1 - Y * Y)) * N := by rw [hJM]
      _ = N * J₀ * ((1 - Y * Y) * N) := by noncomm_ring
      _ = N * J₀ := by rw [hMN, Matrix.mul_one]
  have hJ : J = (1 + Y) * J₀ * (1 - Y) * N := by
    calc J = J * ((1 - Y * Y) * N) := by rw [hMN, Matrix.mul_one]
      _ = J * (1 + Y) * (1 - Y) * N := by noncomm_ring
      _ = (1 + Y) * J₀ * (1 - Y) * N := by rw [hrel]
  have hJ₀1 : J₀ * (1 + Y) = (1 - Y) * J₀ := by
    calc J₀ * (1 + Y) = J₀ + (J₀ * Y + Y * J₀) - Y * J₀ := by noncomm_ring
      _ = (1 - Y) * J₀ := by rw [hanti]; noncomm_ring
  have key : J₀ * J = -((1 - Y * Y) * N + Y * Y * N + Y * Y * N - Y * N - Y * N) := by
    rw [hJ]
    calc J₀ * ((1 + Y) * J₀ * (1 - Y) * N) = (J₀ * (1 + Y)) * J₀ * (1 - Y) * N := by noncomm_ring
      _ = (1 - Y) * (J₀ * J₀) * (1 - Y) * N := by rw [hJ₀1]; noncomm_ring
      _ = _ := by rw [hJ₀]; noncomm_ring
  have hYN : (Y * N).trace = 0 := by
    refine trace_eq_zero_of_anticommute_left J₀ (Y * N) hJ₀ ?_
    calc J₀ * (Y * N) = (J₀ * Y) * N := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * N := by rw [hJY]
      _ = -(Y * (J₀ * N)) := by noncomm_ring
      _ = -(Y * (N * J₀)) := by rw [hJN]
      _ = -(Y * N * J₀) := by noncomm_ring
  rw [key, Matrix.trace_neg, neg_neg, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, hMN, Matrix.trace_one, hYN]
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

lemma two_mul_lt_neg_trace {g : ℕ} (τ₀ τ : Pt g) (h₀ : τ₀ ∈ siegel g) (h : τ ∈ siegel g)
    (hne : τ ≠ τ₀) : (2 * g : ℝ) < -(cx τ₀ * cx τ).trace := by
  obtain ⟨h6a, h6b, h6c, -⟩ := L6_holds g τ₀ h₀
  obtain ⟨h7a, h7b, h7c, -⟩ := L7_holds g τ₀ h₀
  obtain ⟨hsq₀, hsp₀, hQ₀, -⟩ := (L1_holds g).1 τ₀ h₀
  have hsd : co τ₀ τ ∈ disc τ₀ := (h6a τ h).1
  have hus : siegelChartInverse τ₀ (co τ₀ τ) = τ := (h6a τ h).2
  obtain ⟨hYsp, hYanti⟩ := h7a (co τ₀ τ) hsd.1
  obtain ⟨hrel, hR⟩ := h7c (co τ₀ τ) hsd
  rw [hus] at hrel
  unfold qf at hR hQ₀
  have hanti : cx τ₀ * sliceRealPart τ₀ (co τ₀ τ) + sliceRealPart τ₀ (co τ₀ τ) * cx τ₀ = 0 := by
    simpa [anti, LinearMap.mem_ker] using hYanti
  have hY0 : sliceRealPart τ₀ (co τ₀ τ) ≠ 0 := by
    intro hY
    have hz : sliceRealPart τ₀ 0 = 0 := by ext i j; simp [sliceRealPart, xi]
    obtain ⟨s', -, huniq⟩ := h7b 0 (Submodule.zero_mem _) (by simp [IsSymplecticLie])
    have hs0 : co τ₀ τ = 0 :=
      (huniq _ ⟨hsd.1, hY⟩).trans (huniq 0 ⟨Matrix.isSymm_zero, hz⟩).symm
    apply hne
    calc τ = siegelChartInverse τ₀ (co τ₀ τ) := hus.symm
      _ = siegelChartInverse τ₀ (co τ₀ τ₀) := by rw [hs0, h6c]
      _ = τ₀ := (h6a τ₀ h₀).2
  generalize sliceRealPart τ₀ (co τ₀ τ) = Y at hYsp hanti hrel hR hY0
  generalize cx τ₀ = J₀ at hsq₀ hsp₀ hanti hrel hR hQ₀ ⊢
  generalize cx τ = J at hrel ⊢
  generalize hQdef : -(Matrix.J (Fin g) ℝ * J₀) = Q₀ at hR hQ₀
  have hQY : Q₀ * Y = Yᵀ * Q₀ := by
    have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
    have hωY : Matrix.J (Fin g) ℝ * Y = -(Yᵀ * Matrix.J (Fin g) ℝ) :=
      eq_neg_of_add_eq_zero_right hYsp
    rw [← hQdef]
    calc -(Matrix.J (Fin g) ℝ * J₀) * Y = -(Matrix.J (Fin g) ℝ * (J₀ * Y)) := by noncomm_ring
      _ = -(Matrix.J (Fin g) ℝ * -(Y * J₀)) := by rw [hJY]
      _ = (Matrix.J (Fin g) ℝ * Y) * J₀ := by noncomm_ring
      _ = -(Yᵀ * Matrix.J (Fin g) ℝ) * J₀ := by rw [hωY]
      _ = Yᵀ * -(Matrix.J (Fin g) ℝ * J₀) := by noncomm_ring
  have hRdet : IsUnit (Q₀ * (1 - Y * Y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  have hNM : ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) * (1 - Y * Y) = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRdet]
  have hMN : (1 - Y * Y) * ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) = 1 := mul_eq_one_comm.1 hNM
  have e := neg_trace_mul_eq J₀ J Y _ hsq₀ hanti hrel hMN hNM
  have hpos := trace_sq_mul_pos Q₀ Y _ hQ₀ hR.inv hQY hY0
  linarith

end SiegelZilberPink.TraceForm
