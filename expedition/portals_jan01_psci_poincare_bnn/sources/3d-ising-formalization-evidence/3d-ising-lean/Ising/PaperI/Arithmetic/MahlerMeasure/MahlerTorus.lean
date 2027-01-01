import Ising.Shared.Lattice.Periods.CubicPhiWalks

/-!
# Moments of the simple cubic step polynomial on the torus

Let `L(θ) = Σ_i 2 cos(2πθ_i)` on the cube `[0,1]³`; it is the Laurent polynomial
`Σ_i (X_i + X_i⁻¹)` at `X_i = e^{2πiθ_i}`. With the characters
`e_v(θ) = exp(2πi ⟨v, θ⟩)`, `v ∈ ℤ³` (`combR_mahlerChar`):

* `combR_mahler_integral_char`: `∫_{[0,1]³} e_v = [v = 0]`;
* `combR_mahler_L_eq`: `L(θ) = Σ_s e_{step s}(θ)` over the six unit steps;
* `combR_mahler_integral_pow`: `∫_{[0,1]³} L^j = u_j`, the number of closed walks of length `j`
  on `ℤ³` (`cubicReturn j`), since `L^j = Σ_w e_{Σ_k step(w_k)}` over words `w` of length `j`.
-/

open MeasureTheory

namespace Ising3D

/-- The character `θ ↦ exp(2πi ⟨v, θ⟩)` of the torus `ℝ³/ℤ³` attached to `v ∈ ℤ³`. -/
noncomputable def combR_mahlerChar (v : Site) (θ : Fin 3 → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((v i : ℤ) : ℂ) * (θ i : ℂ))

/-- The unit cube `[0,1]³`. -/
def combR_mahlerCube : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1

/-- `∫_0^1 exp(2πi k x) dx = [k = 0]` for an integer `k`. -/
theorem combR_mahler_integral_exp_int (k : ℤ) :
    ∫ x in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (x : ℂ))) =
      if k = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk
    simp
  · have hc : 2 * Real.pi * Complex.I * (k : ℂ) ≠ 0 := by
      simp [hk, Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : ∀ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (x : ℂ))) =
        Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (x : ℂ)) := fun x ↦ by ring_nf
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * (k : ℂ) = k * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h2]

/-- **Orthogonality of characters**: `∫_{[0,1]³} exp(2πi ⟨v, θ⟩) dθ = [v = 0]`. -/
theorem combR_mahler_integral_char (v : Site) :
    ∫ θ in combR_mahlerCube, combR_mahlerChar v θ = if v = 0 then 1 else 0 := by
  have h1 : ∀ θ : Fin 3 → ℝ, combR_mahlerChar v θ =
      ∏ i, Complex.exp (2 * Real.pi * Complex.I * (((v i : ℤ) : ℂ) * (θ i : ℂ))) := by
    intro θ
    rw [combR_mahlerChar, Finset.mul_sum, Complex.exp_sum]
  simp_rw [h1]
  rw [combR_mahlerCube, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod
      (f := fun i (x : ℝ) ↦ Complex.exp (2 * Real.pi * Complex.I * (((v i : ℤ) : ℂ) * (x : ℂ))))]
  simp_rw [combR_mahler_integral_exp_int]
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The characters are multiplicative: `e_{Σ_k f_k} = Π_k e_{f_k}`. -/
theorem combR_mahlerChar_sum {ι : Type*} (s : Finset ι) (f : ι → Site) (θ : Fin 3 → ℝ) :
    combR_mahlerChar (∑ k ∈ s, f k) θ = ∏ k ∈ s, combR_mahlerChar (f k) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [combR_mahlerChar]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, combR_mahlerChar, combR_mahlerChar,
      combR_mahlerChar, ← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]

/-- The step polynomial is the sum of the characters of the six unit steps:
`Σ_i 2 cos(2πθ_i) = Σ_s exp(2πi ⟨step s, θ⟩)`. -/
theorem combR_mahler_L_eq (θ : Fin 3 → ℝ) :
    ((∑ i, 2 * Real.cos (2 * Real.pi * θ i) : ℝ) : ℂ) =
      ∑ s : Fin 3 × Bool, combR_mahlerChar (cubicReturnStep s) θ := by
  rw [Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.two_cos, Fintype.sum_bool]
  have hs : ∀ b : Bool, ∑ j, (((cubicReturnStep (i, b)) j : ℤ) : ℂ) * (θ j : ℂ) =
      if b then (θ i : ℂ) else -(θ i : ℂ) := by
    intro b
    cases b <;> simp [cubicReturnStep, unitVec, Pi.single_apply]
  simp only [combR_mahlerChar, hs, ↓reduceIte, Bool.false_eq_true]
  ring_nf

/-- **The moments of the step polynomial**: `∫_{[0,1]³} (Σ_i 2 cos(2πθ_i))^j dθ = u_j`, the
number of closed walks of length `j` on `ℤ³`. -/
theorem combR_mahler_integral_pow (j : ℕ) :
    ∫ θ in combR_mahlerCube, (∑ i, 2 * Real.cos (2 * Real.pi * θ i)) ^ j =
      (cubicReturn j : ℝ) := by
  have hK : IsCompact combR_mahlerCube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_natCast]
  simp_rw [Complex.ofReal_pow, combR_mahler_L_eq, Fintype.sum_pow, ← combR_mahlerChar_sum]
  rw [integral_finsetSum]
  · simp_rw [combR_mahler_integral_char, Finset.sum_boole]
    rfl
  · intro w _
    refine ContinuousOn.integrableOn_compact hK (Continuous.continuousOn ?_)
    unfold combR_mahlerChar
    fun_prop

end Ising3D
