import Conjectures.BapatGurvitsStability.Capacity
import Conjectures.BapatGurvitsStability.Compare
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Bapat–Gurvits stability: determinantal pencils

For Hermitian `A_i` the polynomial `det (∑ z_i A_i)` has real coefficients.  For positive definite
`A_i` it is homogeneous, stable and positive on the closed orthant away from zero, and its variance
term at a positive point is computed in an eigenbasis of `∑ y_i A_i`.  With `capacity` and
`compare_diag` this gives the bound `posDef_bound` for positive definite tuples.
-/

namespace BapatGurvitsStability

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The matrix `∑ z_i A_i` of polynomials. -/
noncomputable def pencil (A : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun j k => ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (A i j k)

theorem eval_pencil (A : Fin n → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (pencil A).det = (∑ i, z i • A i).det := by
  rw [RingHom.map_det]
  congr 1
  ext j k
  simp [pencil, Matrix.sum_apply]

theorem pencil_homogeneous (A : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    (pencil A).det.IsHomogeneous n := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have h1 : MvPolynomial.IsHomogeneous (∏ i, pencil A (σ i) i) (∑ _i : Fin n, 1) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => ?_
    change MvPolynomial.IsHomogeneous
      (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (A i (σ j) j)) 1
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_C _ (A i (σ j) j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  rw [Units.smul_def]
  refine (MvPolynomial.mem_homogeneousSubmodule n _).1 ?_
  exact zsmul_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2 h1) _

/-- The coefficients of the determinant of a Hermitian pencil are real. -/
theorem exists_real (A : Fin n → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).IsHermitian) :
    ∃ p : MvPolynomial (Fin n) ℝ, MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det := by
  have h1 : MvPolynomial.map (starRingEnd ℂ) (pencil A).det = (pencil A).det := by
    rw [RingHom.map_det, ← Matrix.det_transpose]
    congr 1
    ext1 j k
    simp only [pencil, RingHom.mapMatrix_apply, transpose_apply, map_apply, of_apply, map_sum,
      map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (hA i).apply j k]; rfl
  have h2 : (pencil A).det ∈ Set.range (MvPolynomial.map (algebraMap ℝ ℂ) :
      MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℂ) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 ?_
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    have h3 := congrArg (fun q : MvPolynomial (Fin n) ℂ => q.coeff m) h1
    simp only [MvPolynomial.coeff_map] at h3
    exact ⟨_, Complex.conj_eq_iff_re.1 h3⟩
  exact h2

theorem eval_real {A : Fin n → Matrix (Fin n) (Fin n) ℂ} {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det) (x : Fin n → ℝ) :
    ((MvPolynomial.eval x p : ℝ) : ℂ) = (∑ i, ((x i : ℝ) : ℂ) • A i).det := by
  rw [← eval_pencil, ← hp]
  exact (eval_ofReal p x).symm

theorem comb_posDef {A : Fin n → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i, (A i).PosDef)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hx' : ∃ i, 0 < x i) :
    (∑ i, ((x i : ℝ) : ℂ) • A i).PosDef := by
  obtain ⟨i, hi⟩ := hx'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine ((hA i).smul (by exact_mod_cast hi)).add_posSemidef (posSemidef_sum _ fun j _ => ?_)
  exact (hA j).posSemidef.smul (by exact_mod_cast hx j)

theorem pencil_tpos {A : Fin n → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i, (A i).PosDef)
    (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det) : TPos n p where
  hom := MvPolynomial.IsHomogeneous.of_map (algebraMap ℝ ℂ).injective
    (by rw [hp]; exact pencil_homogeneous A)
  stab := by
    intro z hz h0
    rw [hp, eval_pencil] at h0
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 : star v ⬝ᵥ ((∑ i, z i • A i) *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
    rw [sum_mulVec, dotProduct_sum] at h1
    have h2 : ∀ i, 0 < star v ⬝ᵥ (A i *ᵥ v) := fun i => (hA i).dotProduct_mulVec_pos hv
    have h3 : (∑ i, star v ⬝ᵥ ((z i • A i) *ᵥ v)).im =
        ∑ i, (z i).im * (star v ⬝ᵥ (A i *ᵥ v)).re := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_im,
        ← (Complex.lt_def.1 (h2 i)).2]
      simp
    rw [h1] at h3
    have : 0 < ∑ i, (z i).im * (star v ⬝ᵥ (A i *ᵥ v)).re :=
      Finset.sum_pos (fun i _ => mul_pos (hz i) (Complex.lt_def.1 (h2 i)).1)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    simp only [Complex.zero_im] at h3
    linarith
  pos := by
    intro x hx hx'
    have h1 := (comb_posDef hA x hx hx').det_pos
    rw [← eval_real hp] at h1
    exact_mod_cast h1

theorem det_one_add_smul {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) (t : ℂ) :
    (1 + t • B).det = ∏ k, (1 + t * (hB.eigenvalues k : ℂ)) := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
  have h1 : B = U * diagonal (fun k => (hB.eigenvalues k : ℂ)) * star U := by
    have := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have h2 : 1 + t • B = U * diagonal (fun k => 1 + t * (hB.eigenvalues k : ℂ)) * star U := by
    have h3 : diagonal (fun k => 1 + t * (hB.eigenvalues k : ℂ)) =
        1 + t • diagonal (fun k => (hB.eigenvalues k : ℂ)) := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]; rfl
    rw [h3, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, Matrix.mul_smul, Matrix.smul_mul,
      ← h1]
  rw [h2, det_mul, det_mul, mul_right_comm, ← det_mul, hUU, det_one, one_mul, det_diagonal]

theorem sum_eigenvalues_sq {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) :
    ∑ k, hB.eigenvalues k ^ 2 = ∑ j, ∑ k, ‖B j k‖ ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  set Λ := diagonal (fun k => (hB.eigenvalues k : ℂ)) with hΛ
  have h1 : B = U * Λ * star U := by
    have := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have h2 : (B * B).trace = (Λ * Λ).trace := by
    conv_lhs => rw [h1]
    rw [show U * Λ * star U * (U * Λ * star U) = U * (Λ * (star U * U) * Λ * star U) by
      simp only [Matrix.mul_assoc], hUU, trace_mul_comm, Matrix.mul_one, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
  have h3 : (B * B).trace = ((∑ j, ∑ k, ‖B j k‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => mul_self_entry hB j k
  have h4 : (Λ * Λ).trace = ((∑ k, hB.eigenvalues k ^ 2 : ℝ) : ℂ) := by
    rw [hΛ, diagonal_mul_diagonal, trace_diagonal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [h3, h4] at h2
  exact_mod_cast h2.symm

theorem derivs_prod_one_add {ι : Type*} (s : Finset ι) (μ : ι → ℝ) :
    let f : Polynomial ℝ := ∏ k ∈ s, (1 + Polynomial.C (μ k) * Polynomial.X)
    f.eval 0 = 1 ∧ f.derivative.eval 0 = ∑ k ∈ s, μ k ∧
      f.derivative.derivative.eval 0 = (∑ k ∈ s, μ k) ^ 2 - ∑ k ∈ s, μ k ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, add_zero,
      zero_add, mul_one, zero_mul, mul_zero, h0, h1, h2]
    exact ⟨trivial, by ring, by ring⟩

/-- The second logarithmic derivative of a determinant at a point where the pencil is diagonal. -/
theorem gg_pencil {A : Fin n → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i, (A i).IsHermitian)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det) (y ρ : Fin n → ℝ)
    (hρ : ∀ j, 0 < ρ j) (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ))
    (i : Fin n) : gg p i y = ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) := by
  classical
  set S : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => (((√(ρ j))⁻¹ : ℝ) : ℂ) with hS
  set T : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => ((√(ρ j) : ℝ) : ℂ) with hT
  have hsq : ∀ j, 0 < √(ρ j) := fun j => Real.sqrt_pos.2 (hρ j)
  have hTS : T * S = 1 := by
    rw [hS, hT, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hsq j).ne', Complex.ofReal_one]
  have hST : S * T = 1 := mul_eq_one_comm.1 hTS
  have hTT : T * T = diagonal fun j => ((ρ j : ℝ) : ℂ) := by
    rw [hT, diagonal_mul_diagonal]; congr 1; funext j
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ j).le]
  have hSH : Sᴴ = S := by rw [hS, diagonal_conjTranspose]; congr 1; funext j; simp
  set B := S * A i * S with hBdef
  have hB : B.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hBdef, conjTranspose_mul, conjTranspose_mul, hSH, (hA i).eq, Matrix.mul_assoc]
  have hdet : ∀ t : ℝ, ((MvPolynomial.eval (fun j => y j + t * (Pi.single i 1 : Fin n → ℝ) j) p :
      ℝ) : ℂ) = ((∏ j, ρ j : ℝ) : ℂ) * ∏ k, (1 + (t : ℂ) * (hB.eigenvalues k : ℂ)) := by
    intro t
    rw [eval_real hp, ← det_one_add_smul hB]
    have h1 : ∑ l, ((y l + t * (Pi.single i 1 : Fin n → ℝ) l : ℝ) : ℂ) • A l =
        T * T + (t : ℂ) • A i := by
      rw [hTT, ← hR]
      simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · simp
    have h2 : T * T + (t : ℂ) • A i = T * (1 + (t : ℂ) • B) * T := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hBdef,
        show T * (S * A i * S) * T = (T * S) * A i * (S * T) by simp only [Matrix.mul_assoc],
        hTS, hST, Matrix.one_mul, Matrix.mul_one]
    rw [h1, h2, det_mul, det_mul, mul_right_comm, ← det_mul, hTT, det_diagonal]
    push_cast; ring
  have hline : line p y (Pi.single i 1) = Polynomial.C (∏ j, ρ j) *
      ∏ k, (1 + Polynomial.C (hB.eigenvalues k) * Polynomial.X) := by
    refine Polynomial.funext fun t => ?_
    rw [eval_line, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have := hdet t
    have h3 : ((∏ j, ρ j : ℝ) : ℂ) * ∏ k, (1 + (t : ℂ) * (hB.eigenvalues k : ℂ)) =
        (((∏ j, ρ j) * ∏ k, (1 + hB.eigenvalues k * t) : ℝ) : ℂ) := by
      push_cast; congr 1; exact Finset.prod_congr rfl fun k _ => by ring
    rw [h3] at this
    exact_mod_cast this
  obtain ⟨h0, h1, h2⟩ := derivs_prod_one_add Finset.univ hB.eigenvalues
  have hev : ∀ q : MvPolynomial (Fin n) ℝ,
      MvPolynomial.eval y q = (line q y (Pi.single i 1)).eval 0 := by
    intro q; rw [eval_line]; simp
  have hP : (∏ j, ρ j) ≠ 0 := (Finset.prod_pos fun j _ => hρ j).ne'
  have hgg : gg p i y = ∑ k, hB.eigenvalues k ^ 2 := by
    unfold gg lg
    rw [hev (MvPolynomial.pderiv i p), hev (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)),
      hev p]
    simp only [← TPos.eval_derivative_line_single]
    rw [hline]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [h0, h1, h2]
    field_simp
    ring
  rw [hgg, sum_eigenvalues_sq hB]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hBdef, hS, mul_diagonal, diagonal_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hsq j)).le,
    Real.norm_of_nonneg (inv_pos.2 (hsq k)).le, mul_pow, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (hρ j).le, Real.sq_sqrt (hρ k).le]
  field_simp

theorem gg_scale (p : MvPolynomial (Fin n) ℝ) {y : Fin n → ℝ} (i : Fin n) :
    gg (scale y p) i (fun _ => 1) = y i ^ 2 * gg p i y := by
  unfold gg lg
  rw [pderiv_scale, MvPolynomial.pderiv_C_mul, pderiv_scale]
  simp only [map_mul, MvPolynomial.eval_C, eval_scale, mul_one]
  ring

/-- The sum of squared entries is unitarily invariant. -/
theorem sum_sq_conj {A U : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hU : U * star U = 1) :
    ∑ j, ∑ k, ‖(star U * A * U) j k‖ ^ 2 = ∑ j, ∑ k, ‖A j k‖ ^ 2 := by
  have key : ∀ B : Matrix (Fin n) (Fin n) ℂ, B.IsHermitian →
      (B * B).trace = ((∑ j, ∑ k, ‖B j k‖ ^ 2 : ℝ) : ℂ) := by
    intro B hB
    rw [trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => mul_self_entry hB j k
  have h1 : (star U * A * U).IsHermitian := by
    simpa [star_eq_conjTranspose] using isHermitian_conjTranspose_mul_mul U hA
  have h2 : (star U * A * U * (star U * A * U)).trace = (A * A).trace := by
    rw [show star U * A * U * (star U * A * U) = star U * (A * (U * star U) * A * U) by
      simp only [Matrix.mul_assoc], hU, trace_mul_comm, Matrix.mul_one, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  rw [key _ h1, key _ hA] at h2
  exact_mod_cast h2

/-- The bound for positive definite tuples, with the variance written as `∑ ‖A_i‖² - 1`. -/
theorem posDef_bound {r : ℕ} (A : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hr : 1 ≤ r) (hA : ∀ i, (A i).PosDef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1) :
    ∃ a : ℝ, (pencil A).det.coeff (ones (r + 1)) = (a : ℂ) ∧
      ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp ((∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1) / 50) ≤ a := by
  obtain ⟨p, hp⟩ := exists_real A fun i => (hA i).isHermitian
  have hT := pencil_tpos hA (Nat.succ_pos r) hp
  obtain ⟨h1, h2⟩ := capacity r p hT ((∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1) / 50) (by
    intro y hy
    have hRp := comb_posDef hA y (fun i => (hy i).le) ⟨0, hy 0⟩
    set R := ∑ i, ((y i : ℝ) : ℂ) • A i with hRdef
    have hRH := hRp.isHermitian
    set U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
      (hRH.eigenvectorUnitary : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) with hU
    have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hRH.eigenvectorUnitary.2
    have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hRH.eigenvectorUnitary.2
    set ρ := hRH.eigenvalues with hρdef
    have hρ : ∀ j, 0 < ρ j := fun j => hRp.eigenvalues_pos j
    have hspec : R = U * diagonal (fun k => (ρ k : ℂ)) * star U := by
      have := hRH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    let A' : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun i => star U * A i * U
    have hA' : ∀ i, (A' i).PosSemidef := fun i => by
      simpa [A', star_eq_conjTranspose] using
        (hA i).posSemidef.conjTranspose_mul_mul_same U
    have ht' : ∀ i, (A' i).trace = 1 := fun i => by
      simp only [A']
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hUU', Matrix.mul_one, ht]
    have hcomb : ∀ z : Fin (r + 1) → ℂ, ∑ i, z i • A' i = star U * (∑ i, z i • A i) * U := by
      intro z
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [A']; rw [Matrix.mul_smul, Matrix.smul_mul]
    have hs' : ∑ i, A' i = 1 := by
      have := hcomb fun _ => 1
      simp only [one_smul] at this
      rw [this, hs, Matrix.mul_one, hUU]
    have hR' : ∑ i, ((y i : ℝ) : ℂ) • A' i = diagonal fun j => ((ρ j : ℝ) : ℂ) := by
      rw [hcomb, ← hRdef, hspec,
        show star U * (U * diagonal (fun k => (ρ k : ℂ)) * star U) * U =
          (star U * U) * diagonal (fun k => (ρ k : ℂ)) * (star U * U) by
          simp only [Matrix.mul_assoc], hUU, Matrix.one_mul, Matrix.mul_one]
    have hp' : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A').det := by
      rw [hp]
      refine MvPolynomial.funext fun z => ?_
      rw [eval_pencil, eval_pencil, hcomb, det_mul, det_mul, mul_right_comm, ← det_mul, hUU,
        det_one, one_mul]
    have hcmp := compare_diag (Nat.succ_pos r) A' hA' ht' hs' y ρ hy hρ hR'
      (cc_ge (show 2 ≤ r + 1 by omega))
    have hUUe : UU (scale y p) =
        ∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A' i j k‖ ^ 2 / (ρ j * ρ k) - 1 := by
      unfold UU
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [gg_scale, gg_pencil (fun i => (hA' i).isHermitian) hp' y ρ hρ hR']
    have hev : MvPolynomial.eval y p = ∏ j, ρ j := by
      have := eval_real hp' y
      rw [hR', det_diagonal] at this
      exact_mod_cast this
    have hsq : ∑ i, ∑ j, ∑ k, ‖A' i j k‖ ^ 2 = ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => sum_sq_conj (hA i).isHermitian hUU'
    rw [hUUe, hev, Real.log_prod fun j _ => (hρ j).ne']
    rw [hsq] at hcmp
    linarith)
  refine ⟨p.coeff (ones (r + 1)), ?_, ?_⟩
  · rw [← hp, MvPolynomial.coeff_map]; rfl
  · have hf : (0 : ℝ) < ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by positivity
    rw [← Real.exp_log h1, ← Real.exp_log hf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

end BapatGurvitsStability
