import Conjectures.TriangularDnQuadruples.Pell
import Mathlib.Analysis.Real.Sqrt

/-!
# Size of the Pell numbers

With `β = 3 + 2√2` and `β' = 3 - 2√2 = β⁻¹`, `Vx r + 2√2 Uy r = β^r` and
`Vx r - 2√2 Uy r = β'^r`.  Hence `4√2 Uy r = β^r - β'^r < β^r` (`four_sqrt_two_Uy_lt`) and
`32 Uy l Uy (l+1) = β^(2l+1) - 6 + β'^(2l+1)` (`thirtytwo_Uy_mul`).
-/

namespace TriangularDnQuadruples

noncomputable section

/-- `√2`. -/
abbrev s2 : ℝ := Real.sqrt 2

/-- `β = 3 + 2√2`. -/
abbrev β : ℝ := 3 + 2 * s2

/-- `β' = 3 - 2√2`. -/
abbrev β' : ℝ := 3 - 2 * s2

theorem s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem s2_gt : (1.41421 : ℝ) < s2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem s2_lt : s2 < 1.41422 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem β_mul_β' : β * β' = 1 := by
  have := s2_sq; nlinarith

theorem β'_pos : 0 < β' := by have := s2_lt; simp only [β']; linarith

theorem β'_lt_one : β' < 1 := by have := s2_gt; simp only [β']; linarith

theorem one_lt_β : 1 < β := by have := s2_gt; simp only [β]; linarith

theorem β_pos : 0 < β := lt_trans one_pos one_lt_β

theorem VU_real (r : ℕ) : (Vx r : ℝ) + 2 * s2 * Uy r = β ^ r ∧ (Vx r : ℝ) - 2 * s2 * Uy r = β' ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 := s2_sq
    rw [pow_succ, pow_succ, ← ih.1, ← ih.2, Vx_succ, Uy_succ]
    push_cast
    constructor <;> linear_combination (-(4 : ℝ) * Uy r) * h2

theorem four_sqrt_two_Uy (r : ℕ) : 4 * s2 * Uy r = β ^ r - β' ^ r := by
  have := VU_real r; linarith [this.1, this.2]

theorem four_sqrt_two_Uy_lt (r : ℕ) : 4 * s2 * Uy r < β ^ r := by
  rw [four_sqrt_two_Uy]; have := pow_pos β'_pos r; linarith

theorem thirtytwo_Uy_mul (l : ℕ) :
    32 * ((Uy l : ℝ) * Uy (l + 1)) = β ^ (2 * l + 1) - 6 + β' ^ (2 * l + 1) := by
  have h1 := four_sqrt_two_Uy l
  have h2 := four_sqrt_two_Uy (l + 1)
  have hs := s2_sq
  have hbb : (β * β') ^ l = 1 := by rw [β_mul_β', one_pow]
  have e : 32 * ((Uy l : ℝ) * Uy (l + 1)) = (4 * s2 * Uy l) * (4 * s2 * Uy (l + 1)) := by
    linear_combination (-(16 : ℝ) * Uy l * Uy (l + 1)) * hs
  rw [e, h1, h2, mul_pow] at *
  have : β ^ (2 * l + 1) = β ^ l * β ^ l * β := by ring
  have h' : β' ^ (2 * l + 1) = β' ^ l * β' ^ l * β' := by ring
  rw [this, h']
  simp only [β, β'] at hbb ⊢
  linear_combination (-(3 + 2 * s2) - (3 - 2 * s2) + 0) * hbb + 0 * hs

theorem thirtytwo_Uy_mul_lt (l : ℕ) : 32 * ((Uy l : ℝ) * Uy (l + 1)) < β ^ (2 * l + 1) := by
  rw [thirtytwo_Uy_mul]; have := pow_le_one₀ β'_pos.le β'_lt_one.le (n := 2 * l + 1); linarith

theorem thirtytwo_Uy_mul_gt (l : ℕ) : β ^ (2 * l + 1) - 6 < 32 * ((Uy l : ℝ) * Uy (l + 1)) := by
  rw [thirtytwo_Uy_mul]; have := pow_pos β'_pos (2 * l + 1); linarith

theorem β_sq_lt : β ^ 2 < 33.98 := by
  have := s2_sq; have := s2_lt; nlinarith

theorem β_cube_lt : β ^ 3 < 198 := by
  have h : β ^ 3 = 99 + 70 * s2 := by
    have := s2_sq; simp only [β]; linear_combination (8 * s2 + 36) * this
  rw [h]; have := s2_lt; linarith

theorem β_four_lt : β ^ 4 < 1155 := by
  have h : β ^ 4 = 577 + 408 * s2 := by
    have := s2_sq; simp only [β]; linear_combination (16 * s2 ^ 2 + 96 * s2 + 248) * this
  rw [h]; have := s2_lt; linarith

theorem β_gt : (5.8284 : ℝ) < β := by have := s2_gt; simp only [β]; linarith

/-- Comparing powers of `β`. -/
theorem lt_of_pow_lt {m k : ℕ} (h : β ^ k < β ^ m) : k < m :=
  (pow_lt_pow_iff_right₀ one_lt_β).mp h

end

end TriangularDnQuadruples
