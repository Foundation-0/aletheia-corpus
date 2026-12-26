import Conjectures.BapatGurvitsStability.Step
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Bapat–Gurvits stability: comparison of the variance terms of a matrix tuple

For positive semidefinite `A_i` of trace one with sum the identity, and positive `y` for which
`∑ y_i A_i` is the diagonal matrix with entries `ρ_j`, the theorem `compare_diag` bounds
`∑ ‖A_i‖² - 1` by `50 (L + c U)` for every `c ≥ 1 / 48`, where `L = ∑ log ρ_j - ∑ log y_i` is
the logarithmic defect and `U` is the variance term at `y`.
-/

namespace BapatGurvitsStability

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : ℕ}

theorem mul_self_entry {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j k : Fin n) :
    A j k * A k j = ((‖A j k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hA.apply k j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem norm_symm {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j k : Fin n) :
    ‖A j k‖ = ‖A k j‖ := by rw [← hA.apply k j, norm_star]

/-- If `0 ≤ A ≤ D⁻¹` with `D` diagonal and positive then `A D A ≤ A`; this is its diagonal. -/
theorem row_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (d : Fin n → ℝ)
    (hd : ∀ j, 0 < d j)
    (hD : (diagonal (fun j => (((d j)⁻¹ : ℝ) : ℂ)) - A).PosSemidef) (j : Fin n) :
    ∑ k, ‖A j k‖ ^ 2 * d k ≤ (A j j).re := by
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => ((d j : ℝ) : ℂ) with hDd
  set E : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => (((d j)⁻¹ : ℝ) : ℂ) with hEd
  have hDH : Dᴴ = D := by
    rw [hDd, diagonal_conjTranspose]; congr 1; funext j; simp
  have hDE : D * E = 1 := by
    rw [hDd, hEd, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hd j).ne', Complex.ofReal_one]
  have h1 := hA.conjTranspose_mul_mul_same (D * A - 1)
  have h2 := hD.conjTranspose_mul_mul_same (D * A)
  have h3 := h1.add h2
  have h4 : (D * A - 1)ᴴ * A * (D * A - 1) + (D * A)ᴴ * (E - A) * (D * A) = A - A * D * A := by
    rw [conjTranspose_sub, conjTranspose_mul, hDH, hA.isHermitian.eq, conjTranspose_one]
    have : A * D * (E - A) * (D * A) = A * (D * E) * D * A - A * D * A * D * A := by
      noncomm_ring
    rw [this, hDE]
    noncomm_ring
  rw [h4] at h3
  have h5 := h3.diag_nonneg (i := j)
  have h6 : (A * D * A) j j = ((∑ k, ‖A j k‖ ^ 2 * d k : ℝ) : ℂ) := by
    rw [mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDd, mul_diagonal, mul_right_comm, mul_self_entry hA.isHermitian]
    push_cast; ring
  rw [Matrix.sub_apply, h6] at h5
  have := (Complex.le_def.1 h5).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at this
  linarith

/-- `‖G M Gᴴ + g‖² ≥ 0` for `A = Gᴴ G` and a real diagonal `M`, in entries of `A`. -/
theorem quad_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (m : Fin n → ℝ) (g : ℝ) :
    0 ≤ ∑ j, ∑ k, ‖A j k‖ ^ 2 * (m j * m k) + 2 * g * ∑ j, (A j j).re * m j + n * g ^ 2 := by
  obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  rw [star_eq_conjTranspose] at hG
  set M : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => ((m j : ℝ) : ℂ) with hM
  have hMH : Mᴴ = M := by rw [hM, diagonal_conjTranspose]; congr 1; funext j; simp
  set H := G * M * Gᴴ + (g : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) with hH
  have hHH : Hᴴ = H := by
    rw [hH, conjTranspose_add, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hMH,
      conjTranspose_conjTranspose, conjTranspose_one, Matrix.mul_assoc]
    simp
  have h1 := (posSemidef_conjTranspose_mul_self H).trace_nonneg
  have h2 : (Hᴴ * H).trace = (A * M * (A * M)).trace + 2 * g * (A * M).trace + n * g ^ 2 := by
    rw [hHH, hH, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add]
    have e1 : (G * M * Gᴴ * (G * M * Gᴴ)).trace = (A * M * (A * M)).trace := by
      rw [hG, show G * M * Gᴴ * (G * M * Gᴴ) = G * (M * (Gᴴ * G) * M * Gᴴ) by
        simp only [Matrix.mul_assoc], trace_mul_comm,
        show Gᴴ * G * M * (Gᴴ * G * M) = (Gᴴ * G) * (M * (Gᴴ * G) * M) by
        simp only [Matrix.mul_assoc], trace_mul_comm (Gᴴ * G)]
      simp only [Matrix.mul_assoc]
    have e2 : (G * M * Gᴴ).trace = (A * M).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm, hG, Matrix.mul_assoc, trace_mul_comm M]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, Matrix.one_mul, Matrix.mul_one,
      trace_one, e1, e2, smul_eq_mul, Fintype.card_fin]
    ring
  have h3 : (A * M).trace = ((∑ j, (A j j).re * m j : ℝ) : ℂ) := by
    rw [trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, hM, mul_diagonal]
    have : A j j = ((A j j).re : ℂ) := by
      have := hA.isHermitian.apply j j
      rw [Complex.star_def, Complex.conj_eq_iff_re] at this
      exact this.symm
    rw [Complex.ofReal_mul, ← this]
  have h4 : (A * M * (A * M)).trace = ((∑ j, ∑ k, ‖A j k‖ ^ 2 * (m j * m k) : ℝ) : ℂ) := by
    rw [trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hM, mul_diagonal, mul_diagonal, Complex.ofReal_mul, ← mul_self_entry hA.isHermitian]
    push_cast; ring
  rw [h2, h3, h4] at h1
  have := (Complex.le_def.1 h1).1
  norm_cast at this

theorem dev_bound {d : ℝ} (hd : 0 < d) :
    0 ≤ d - 1 - Real.log d ∧ (d ≤ 1 → (1 - d) ^ 2 ≤ 2 * (d - 1 - Real.log d)) ∧
      (1 ≤ d → (1 - d) ^ 2 ≤ 2 * (d - 1 - Real.log d) * d) := by
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hd], fun h => ?_, fun h => ?_⟩
  · have := log_upper_nonpos (z := d - 1) (by linarith) (by linarith)
    rw [show 1 + (d - 1) = d by ring] at this
    nlinarith
  · have := log_upper_nonneg (z := d - 1) (by linarith)
    rw [show 1 + (d - 1) = d by ring, div_le_iff₀ (by linarith)] at this
    have h0 : 0 ≤ d - 1 - Real.log d := by linarith [Real.log_le_sub_one_of_pos hd]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]

/-- The pointwise form of the estimate of the difference of the two tuples. -/
theorem pair_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - a) * (1 - b) ≤ (a - 1 - Real.log a) * (if a ≤ 1 then 1 else b) +
      (b - 1 - Real.log b) * (if b ≤ 1 then 1 else a) := by
  obtain ⟨a0, a1, a2⟩ := dev_bound ha
  obtain ⟨b0, b1, b2⟩ := dev_bound hb
  split_ifs with h1 h2 h2
  · nlinarith [a1 h1, b1 h2, sq_nonneg (a - b)]
  · have : (1 - a) * (1 - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have := mul_nonneg b0 ha.le
    linarith
  · have : (1 - a) * (1 - b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have := mul_nonneg a0 hb.le
    linarith
  · have c1 := a2 (not_le.1 h1).le
    have c2 := b2 (not_le.1 h2).le
    have e1 : (1 - a) ^ 2 / a ≤ 2 * (a - 1 - Real.log a) := (div_le_iff₀ ha).2 c1
    have e2 : (1 - b) ^ 2 / b ≤ 2 * (b - 1 - Real.log b) := (div_le_iff₀ hb).2 c2
    have e3 := mul_le_mul_of_nonneg_right e1 hb.le
    have e4 := mul_le_mul_of_nonneg_right e2 ha.le
    have e5 : (1 - a) ^ 2 / a * b + (1 - b) ^ 2 / b * a - 2 * ((1 - a) * (1 - b)) =
        ((1 - a) * b - (1 - b) * a) ^ 2 / (a * b) := by field_simp; ring
    have e6 : 0 ≤ ((1 - a) * b - (1 - b) * a) ^ 2 / (a * b) := by positivity
    linarith

/-- The estimate of the difference for one matrix. -/
theorem diff_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hA1 : (1 - A).PosSemidef)
    (d : Fin n → ℝ) (hd : ∀ j, 0 < d j)
    (hD : (diagonal (fun j => (((d j)⁻¹ : ℝ) : ℂ)) - A).PosSemidef) :
    ∑ j, ∑ k, ‖A j k‖ ^ 2 * ((1 - d j) * (1 - d k)) ≤
      2 * ∑ j, (A j j).re * (d j - 1 - Real.log (d j)) := by
  have r1 : ∀ j, ∑ k, ‖A j k‖ ^ 2 ≤ (A j j).re := fun j => by
    have := row_bound hA (fun _ => 1) (fun _ => one_pos) (by simpa using hA1) j
    simpa using this
  have r2 := row_bound hA d hd hD
  have key : ∑ j, ∑ k, ‖A j k‖ ^ 2 * ((d j - 1 - Real.log (d j)) *
      (if d j ≤ 1 then 1 else d k)) ≤ ∑ j, (A j j).re * (d j - 1 - Real.log (d j)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 := (dev_bound (hd j)).1
    split_ifs with h
    · calc _ = (∑ k, ‖A j k‖ ^ 2) * (d j - 1 - Real.log (d j)) := by
            rw [Finset.sum_mul]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (r1 j) h0
    · calc _ = (∑ k, ‖A j k‖ ^ 2 * d k) * (d j - 1 - Real.log (d j)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (r2 j) h0
  have key2 : ∑ j, ∑ k, ‖A j k‖ ^ 2 * ((d k - 1 - Real.log (d k)) *
      (if d k ≤ 1 then 1 else d j)) = ∑ j, ∑ k, ‖A j k‖ ^ 2 * ((d j - 1 - Real.log (d j)) *
      (if d j ≤ 1 then 1 else d k)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [norm_symm hA.isHermitian]
  calc _ ≤ ∑ j, ∑ k, (‖A j k‖ ^ 2 * ((d j - 1 - Real.log (d j)) * (if d j ≤ 1 then 1 else d k)) +
        ‖A j k‖ ^ 2 * ((d k - 1 - Real.log (d k)) * (if d k ≤ 1 then 1 else d j))) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (pair_bound (hd j) (hd k)) (sq_nonneg _)
    _ ≤ _ := by simp only [Finset.sum_add_distrib]; rw [key2]; linarith

/-- Comparison of the variance terms at the all-ones point and at `y`. -/
theorem compare_diag (hn : 0 < n) (A : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (y ρ : Fin n → ℝ) (hy : ∀ i, 0 < y i) (hρ : ∀ j, 0 < ρ j)
    (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ)) {c : ℝ}
    (hc : 1 / 48 ≤ c) :
    ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1 ≤
      50 * (∑ j, Real.log (ρ j) - ∑ i, Real.log (y i) +
        c * (∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) - 1)) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let d : Fin n → Fin n → ℝ := fun i j => y i / ρ j
  have hd : ∀ i j, 0 < d i j := fun i j => div_pos (hy i) (hρ j)
  -- order relations
  have h1 : ∀ i, (1 - A i).PosSemidef := by
    intro i
    rw [← hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    exact posSemidef_sum _ fun j _ => hA j
  have h2 : ∀ i, (diagonal (fun j => (((d i j)⁻¹ : ℝ) : ℂ)) - A i).PosSemidef := by
    intro i
    have e : diagonal (fun j => (((d i j)⁻¹ : ℝ) : ℂ)) - A i =
        (((y i)⁻¹ : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i, ((y j : ℝ) : ℂ) • A j := by
      have : diagonal (fun j => (((d i j)⁻¹ : ℝ) : ℂ)) =
          (((y i)⁻¹ : ℝ) : ℂ) • ∑ j, ((y j : ℝ) : ℂ) • A j := by
        rw [hR, ← diagonal_smul]
        congr 1; funext j
        simp only [d, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
        congr 1; field_simp
      rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), smul_add, smul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (hy i).ne', Complex.ofReal_one, one_smul,
        add_sub_cancel_left]
    rw [e]
    refine PosSemidef.smul (posSemidef_sum _ fun j _ => (hA j).smul ?_) ?_
    · exact_mod_cast (hy j).le
    · exact_mod_cast (inv_pos.2 (hy i)).le
  -- linear relations
  have s1 : ∀ j, ∑ i, (A i j j).re = 1 := by
    intro j
    have := congrFun (congrFun hs j) j
    rw [Matrix.sum_apply, one_apply_eq] at this
    simpa using congrArg Complex.re this
  have s2 : ∀ i, ∑ j, (A i j j).re = 1 := by
    intro i
    have := congrArg Complex.re (ht i)
    simpa [trace] using this
  have s3 : ∀ j, ∑ i, y i * (A i j j).re = ρ j := by
    intro j
    have := congrFun (congrFun hR j) j
    rw [Matrix.sum_apply, diagonal_apply_eq] at this
    simpa using congrArg Complex.re this
  have t1 : ∑ i, ∑ j, (A i j j).re = n := by simp [s2]
  have td : ∑ i, ∑ j, (A i j j).re * d i j = n := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, (A i j j).re * d i j = 1 := by
      intro j
      have e : ∀ i, (A i j j).re * d i j = y i * (A i j j).re / ρ j := fun i => by
        simp only [d]; ring
      simp_rw [e]
      rw [← Finset.sum_div, s3, div_self (hρ j).ne']
    simp [this]
  have tl : ∑ i, ∑ j, (A i j j).re * Real.log (d i j) =
      ∑ i, Real.log (y i) - ∑ j, Real.log (ρ j) := by
    have e : ∀ i j, (A i j j).re * Real.log (d i j) =
        (A i j j).re * Real.log (y i) - (A i j j).re * Real.log (ρ j) := fun i j => by
      simp only [d]; rw [Real.log_div (hy i).ne' (hρ j).ne']; ring
    simp_rw [e, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, s2, one_mul]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, s1, one_mul]
  -- quadratic sums
  set S11 := ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 with hS11
  set S1d := ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * d i j with hS1d
  set Sdd := ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * (d i j * d i k) with hSdd
  have hS1d' : ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * d i k = S1d := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [norm_symm (hA i).isHermitian]
  have hy2 : ∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) = Sdd := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [d]
    have := (hρ j).ne'
    have := (hρ k).ne'
    field_simp
  have expand : ∀ α β g : ℝ, ∑ i, (∑ j, ∑ k, ‖A i j k‖ ^ 2 * ((α + β * d i j) * (α + β * d i k)) +
      2 * g * ∑ j, (A i j j).re * (α + β * d i j) + n * g ^ 2) =
      α ^ 2 * S11 + 2 * α * β * S1d + β ^ 2 * Sdd + 2 * g * (α * n + β * n) + n * (n * g ^ 2) := by
    intro α β g
    have e1 : ∀ i j k, ‖A i j k‖ ^ 2 * ((α + β * d i j) * (α + β * d i k)) =
        α ^ 2 * ‖A i j k‖ ^ 2 + α * β * (‖A i j k‖ ^ 2 * d i j) +
          α * β * (‖A i j k‖ ^ 2 * d i k) + β ^ 2 * (‖A i j k‖ ^ 2 * (d i j * d i k)) :=
      fun i j k => by ring
    have e2 : ∀ i j, (A i j j).re * (α + β * d i j) =
        α * (A i j j).re + β * ((A i j j).re * d i j) := fun i j => by ring
    simp only [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, hS1d', t1, td]
    rw [← hS11, ← hS1d, ← hSdd]
    simp
    ring
  have q1 : 0 ≤ Sdd - 1 := by
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      quad_nonneg (hA i) (fun j => 0 + 1 * d i j) (-(1 / n))
    rw [expand] at h
    have e : (0 : ℝ) ^ 2 * S11 + 2 * 0 * 1 * S1d + 1 ^ 2 * Sdd + 2 * -(1 / (n : ℝ)) *
        (0 * n + 1 * n) + n * (n * (-(1 / (n : ℝ))) ^ 2) = Sdd - 1 := by field_simp; ring
    rwa [e] at h
  have q2 : 0 ≤ S11 - 25 / 12 * S1d + 625 / 576 * Sdd - 1 / 576 := by
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      quad_nonneg (hA i) (fun j => 1 + (-(25 / 24)) * d i j) (1 / (24 * n))
    rw [expand] at h
    have e : (1 : ℝ) ^ 2 * S11 + 2 * 1 * (-(25 / 24)) * S1d + (-(25 / 24)) ^ 2 * Sdd +
        2 * (1 / (24 * (n : ℝ))) * (1 * n + -(25 / 24) * n) + n * (n * (1 / (24 * (n : ℝ))) ^ 2) =
        S11 - 25 / 12 * S1d + 625 / 576 * Sdd - 1 / 576 := by field_simp; ring
    rwa [e] at h
  have q3 : S11 - 2 * S1d + Sdd ≤ 2 * (∑ j, Real.log (ρ j) - ∑ i, Real.log (y i)) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      diff_bound (hA i) (h1 i) (d i) (hd i) (h2 i)
    have e1 : ∀ i j k, ‖A i j k‖ ^ 2 * ((1 - d i j) * (1 - d i k)) =
        ‖A i j k‖ ^ 2 - ‖A i j k‖ ^ 2 * d i j - ‖A i j k‖ ^ 2 * d i k +
          ‖A i j k‖ ^ 2 * (d i j * d i k) := fun i j k => by ring
    have e2 : ∀ i j, (A i j j).re * (d i j - 1 - Real.log (d i j)) =
        (A i j j).re * d i j - (A i j j).re - (A i j j).re * Real.log (d i j) :=
      fun i j => by ring
    simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS1d',
      t1, td, tl] at h
    rw [← hS11, ← hS1d, ← hSdd] at h
    linarith
  rw [hy2]
  have q4 := mul_le_mul_of_nonneg_right hc q1
  linarith

end BapatGurvitsStability
