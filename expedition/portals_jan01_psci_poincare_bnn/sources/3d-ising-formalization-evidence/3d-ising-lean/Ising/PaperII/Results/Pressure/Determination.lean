import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Results.Definitions.Anisotropy
import Ising.PaperII.Results.Pressure.DimensionalReduction
import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder
import Ising.PaperII.Results.Arithmetic.DivisibilityAndDegree
import Ising.PaperII.Results.Pressure.Uniqueness
import Ising.PaperII.Pressure.Analyticity.Zero

/-!
# Paper II, revision ca0b15f7, part B

Theorems: zero_field_ambiguity, isotropic_diagonal, pressure_sequence_determines.

The statements are word for word the challenge theorems of
`IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- On the isotropic diagonal the `n`-th anisotropic term is the `n`-th term of (eq:field):
`C_n^{(3)}(y, y, y)/n · (4 cosh² h)^{-n} = B_n(y)/n · ξ^n`. -/
theorem chRCaB_aux_diag_term (n : ℕ) (y h : ℝ) :
    MvPolynomial.aeval (fun _ : Fin 3 ↦ y) (anisoC 3 (n + 1)) / ((n : ℝ) + 1) *
        (1 / (4 * Real.cosh h ^ 2)) ^ (n + 1) =
      Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1) := by
  have e : MvPolynomial.aeval (fun _ : Fin 3 ↦ y) (anisoC 3 (n + 1)) =
      aeval y (MvPolynomial.aeval (fun _ : Fin 3 ↦ (X : ℚ[X])) (anisoC 3 (n + 1))) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [aeval_X]
  obtain ⟨P, hC, hB, -⟩ := divisibility_and_degree (n + 1) (by omega)
  have hx : xiOf y h = (1 - y) * (1 / (4 * Real.cosh h ^ 2)) := by
    rw [xiOf]
    ring
  rw [e, dimensional_reduction.1, hC, Bval, hB, map_mul, map_pow, map_sub, map_one, aeval_X, hx,
    mul_pow]
  ring

/-- The fields `t_j = e^{-2 s_j}` tend to `0` from the punctured neighbourhood when
`s_j → ∞`. -/
theorem chRCaB_aux_tendsto (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun j ↦ ((Real.exp (-2 * s j) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j ↦ ?_⟩
  · have h1 : Tendsto (fun j ↦ Real.exp (-2 * s j)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (by norm_num))
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at h2
    exact h2
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
    exact (Real.exp_pos _).ne'

/-- **C114 (09:9-15; appendix B.6, B:692-718; 06:158-161: the zero-field restriction does not
determine the polynomials).** "Its polynomials are uniquely fixed by the field and temperature
dependence of the pressure (C16). At zero field alone, integrality and the degree bounds would still
allow different polynomials to give the same sum": there is a sequence of integer polynomials `B'_n`
with `deg B'_n ≤ 2n` whose zero-field series `log 2 - ¾ log y - Σ_{n ≥ 1} (1 - y)^n B'_n(y)/(n 4^n)`
is `ψ_3D(y, 0)` for every `0 < y ≤ 1` (eq:zero), but `B'_n ≠ B_n` for some `n ≥ 1`. (Appendix B.6:
`B'_r = B_r + r(1 - y)`, `B'_{r+1} = B_{r+1} - 4(r + 1)` for any `r ≥ 1`.) -/
theorem zero_field_ambiguity :
    ∃ B' : ℕ → ℤ[X], (∀ n : ℕ, 1 ≤ n → (B' n).natDegree ≤ 2 * n) ∧
      (∀ y ∈ Set.Ioc (0 : ℝ) 1,
        HasSum (fun n : ℕ ↦ (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) *
            aeval y (B' (n + 1)))
          (Real.log 2 - 3 / 4 * Real.log y - pressure3D y 0)) ∧
      ∃ n : ℕ, 1 ≤ n ∧ (B' n).map (Int.castRingHom ℚ) ≠ Bpoly n := by
  obtain ⟨h1, -, h3⟩ := Ising3D.p2M_zero_field_restriction 1 le_rfl
  refine ⟨Ising3D.p2M_Balt 1, h1, fun y hy ↦ ?_, 1, le_rfl, fun h ↦ ?_⟩
  · rw [ch_pressure3D_eq y hy.1 hy.2 0]
    exact h3 y hy
  · rw [ch_Bpoly_eq 1 le_rfl] at h
    have h4 := Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) h
    exact (Ising3D.p2M_perturbation 1 le_rfl).2.2.1.2 (sub_eq_zero.2 h4)

/-- **C115 (appendix E, E:181-183: the isotropic diagonal).** "In three dimensions, setting `K₁ = K₂
= K₃ = K` gives `ψ_3D(K, K, K, h) = ψ_3D(y, h)` in the notation of (eq:field), with `y = e^{-4K}`."
Follows from C98 (1), (3), C8 and C13. -/
theorem isotropic_diagonal (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    anisoPressure 3 (fun _ ↦ K) h = pressure3D (Real.exp (-4 * K)) h := by
  have hy : Real.exp (-4 * K) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  have hS := dimensional_reduction.2.2.1 (fun _ ↦ K) (fun _ ↦ hK) h
  simp only [chRCaB_aux_diag_term] at hS
  have hP := pressure_in_magnetic_field
  have hT : HasSum (fun n : ℕ ↦ Bval (n + 1) (Real.exp (-4 * K)) / ((n : ℝ) + 1) *
      xiOf (Real.exp (-4 * K)) h ^ (n + 1))
      (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log (Real.exp (-4 * K)) -
        pressure3D (Real.exp (-4 * K)) h) := by
    rw [hP.2.1 _ hy h]
    convert ((hP.2.2.1 _ hy h).of_abs).hasSum using 1
    ring
  have := hS.unique hT
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.log_exp] at this
  push_cast at this
  linarith

/-- **C116 (06:426-427, after `thm:layer-pressure`).** "In particular, the exact pressure at a
sequence of positive fields tending to infinity fixes `f_y` throughout the disk": a function
holomorphic on the Lee–Yang disk that gives the normalized pressure `ψ_3D(y, h_j) - 3K - h_j` at
`t_j = e^{-2h_j}` along a sequence `h_j → ∞` of positive fields is `f_y`. (C35 asks for an open
interval of fields, C43 for the layer data.) -/
theorem pressure_sequence_determines (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball 0 1)) (s : ℕ → ℝ) (hs0 : ∀ j, 0 < s j)
    (hs : Tendsto s atTop atTop)
    (hFψ : ∀ j, F ((Real.exp (-2 * s j) : ℝ) : ℂ) =
      ((pressure3D y (s j) - 3 * couplingOf y - s j : ℝ) : ℂ)) :
    Set.EqOn F (fy y) (ball 0 1) := by
  obtain ⟨hA, -, hphys⟩ := (pressure_uniqueness.1 y hy0 hy1).1
  refine (hF.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq hA
    (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) ?_
  exact (chRCaB_aux_tendsto s hs).frequently
    (Frequently.of_forall fun j ↦ by rw [hFψ j, hphys (s j) (hs0 j)])

end IsingGalois
