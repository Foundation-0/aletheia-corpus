import Ising.PaperI.Anisotropic.Resolvent.Spectral

/-!
# Holomorphic dependence of the eigenvalue, the amplitude and the error term

Combined manuscript, proof of Lemma `aniso:rationality`: the functions `λ`, `a` and `E_N` of the
resolvent argument are holomorphic on the polydisc ("by Cauchy's estimates, every Taylor
coefficient of `E_N` tends to zero" presupposes this). Here the statement is made for a
holomorphic one-parameter family `t ↦ T t` of matrices on an open set `U ⊆ ℂ` with
`‖T t - |e⟩⟨e|‖ ≤ 1/64` on `U`; the strips use it on complex lines through the origin.

Route (no several-complex-variables machinery, no differentiation under the contour integral):
by `combRZ_log_identity`, `Z_N(t) = a(t) λ(t)^N (1 + ρ_N(t))` with `|ρ_N| ≤ (1/2)(2/7)^N`
uniformly on `U`, so `λ = lim Z_{N+1}/Z_N` and `a = lim Z_N/λ^N` uniformly on `U`; the
approximants are holomorphic (`Z_N(t) = (T t ^ N) e e` is a polynomial in the entries and does
not vanish), and a locally uniform limit of holomorphic functions is holomorphic
(`TendstoLocallyUniformlyOn.differentiableOn`). Finally `E_N = Log (1 + ρ_N)` with
`1 + ρ_N` in the slit plane.
-/

set_option autoImplicit false

open scoped Matrix.Norms.Operator

namespace Ising3D

/-- A function `f` that is approximated on the open set `U` by holomorphic functions `F n`, with
`|F n t - f t| ≤ C r^n` on `U` for some `0 ≤ r < 1`, is holomorphic on `U` (the convergence is
uniform, and a locally uniform limit of holomorphic functions is holomorphic). -/
theorem combRZ_an_differentiableOn_of_approx {U : Set ℂ} (hU : IsOpen U) (F : ℕ → ℂ → ℂ)
    (f : ℂ → ℂ) (C r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) (hb : ∀ n, ∀ t ∈ U, ‖F n t - f t‖ ≤ C * r ^ n) :
    DifferentiableOn ℂ f U := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ C * r ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  have hu : TendstoUniformlyOn F f Filter.atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hb n t ht) hn
  exact hu.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hF) hU

/-- The entries of the powers `T(t)^N` of a family of matrices with holomorphic entries are
holomorphic. -/
theorem combRZ_an_differentiableOn_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Set ℂ)
    (T : ℂ → Matrix ι ι ℂ) (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ T t i j) U) (N : ℕ) :
    ∀ i j, DifferentiableOn ℂ (fun t ↦ (T t ^ N) i j) U := by
  induction N with
  | zero =>
    intro i j
    simp only [pow_zero]
    exact differentiableOn_const _
  | succ n ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun k _ ↦ (ih i k).mul (hd k j)

/-- **The eigenvalue is holomorphic.** If the entries of `t ↦ T t` are holomorphic on the open
set `U` and `‖T t - |e⟩⟨e|‖ ≤ 1/64` on `U`, then `t ↦ combRZ_eig (T t)` is holomorphic on
`U`. -/
theorem combRZ_differentiableOn_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (U : Set ℂ) (hU : IsOpen U) (T : ℂ → Matrix ι ι ℂ)
    (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ T t i j) U)
    (hT : ∀ t ∈ U, combRZ_opNorm (T t - Matrix.single e e 1) ≤ 1 / 64) :
    DifferentiableOn ℂ (fun t ↦ combRZ_eig (T t)) U := by
  have hZ := combRZ_an_differentiableOn_pow U T hd
  have hZ0 : ∀ n, ∀ t ∈ U, (T t ^ n) e e ≠ 0 := fun n t ht ↦
    (combRZ_log_identity e _ (hT t ht) n).2.2.2.1
  refine combRZ_an_differentiableOn_of_approx hU (fun n t ↦ (T t ^ (n + 1)) e e / (T t ^ n) e e)
    _ 4 (2 / 7) (by norm_num) (by norm_num)
    (fun n ↦ (hZ (n + 1) e e).fun_div (hZ n e e) (hZ0 n)) fun n t ht ↦ ?_
  obtain ⟨-, hZn, hrn, -⟩ := combRZ_log_identity e _ (hT t ht) n
  obtain ⟨-, hZn1, hrn1, -⟩ := combRZ_log_identity e _ (hT t ht) (n + 1)
  have hl := combRZ_norm_eig_sub_one_le e _ (hT t ht)
  have ha0 : combRZ_amp (T t) e ≠ 0 := by
    intro h
    have h1 := combRZ_norm_amp_ge e _ (hT t ht)
    rw [h, norm_zero] at h1
    norm_num at h1
  have hl0 : combRZ_eig (T t) ≠ 0 := by
    intro h
    have h1 := combRZ_norm_eig_ge e _ (hT t ht)
    rw [h, norm_zero] at h1
    norm_num at h1
  set L := combRZ_eig (T t)
  set ρ0 := combRZ_rho (T t) e n
  set ρ1 := combRZ_rho (T t) e (n + 1)
  have h1 : (1 : ℝ) / 2 ≤ ‖1 + ρ0‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (-ρ0)
    rw [sub_neg_eq_add, norm_one, norm_neg] at h2
    have hp : ((2 : ℝ) / 7) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hne : 1 + ρ0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    norm_num at h1
  have hid : ((T t ^ (n + 1)) e e / (T t ^ n) e e - L) * (1 + ρ0) = L * (ρ1 - ρ0) := by
    rw [hZn1, hZn]
    field_simp
    ring
  have hLn : ‖L‖ ≤ 2 := by
    have h2 := norm_le_norm_add_norm_sub' L 1
    rw [norm_one] at h2
    linarith
  have hd1 : ‖ρ1 - ρ0‖ ≤ (2 / 7) ^ n := by
    refine (norm_sub_le _ _).trans ?_
    rw [pow_succ] at hrn1
    have hp : (0 : ℝ) ≤ (2 / 7) ^ n := by positivity
    linarith
  have hprod := congrArg norm hid
  rw [norm_mul, norm_mul] at hprod
  have hx := norm_nonneg ((T t ^ (n + 1)) e e / (T t ^ n) e e - L)
  have hp : (0 : ℝ) ≤ (2 / 7) ^ n := by positivity
  nlinarith [mul_le_mul hLn hd1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    mul_le_mul_of_nonneg_left h1 hx]

/-- **The amplitude is holomorphic.** Under the same hypotheses `t ↦ ⟨e|Π(t)|e⟩` is holomorphic
on `U`. -/
theorem combRZ_differentiableOn_amp {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (U : Set ℂ) (hU : IsOpen U) (T : ℂ → Matrix ι ι ℂ)
    (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ T t i j) U)
    (hT : ∀ t ∈ U, combRZ_opNorm (T t - Matrix.single e e 1) ≤ 1 / 64) :
    DifferentiableOn ℂ (fun t ↦ combRZ_amp (T t) e) U := by
  have hZ := combRZ_an_differentiableOn_pow U T hd
  have hL := combRZ_differentiableOn_eig e U hU T hd hT
  have hl0 : ∀ t ∈ U, combRZ_eig (T t) ≠ 0 := by
    intro t ht h
    have h1 := combRZ_norm_eig_ge e _ (hT t ht)
    rw [h, norm_zero] at h1
    norm_num at h1
  refine combRZ_an_differentiableOn_of_approx hU
    (fun n t ↦ (T t ^ n) e e / combRZ_eig (T t) ^ n) _ 1 (2 / 7) (by norm_num) (by norm_num)
    (fun n ↦ (hZ n e e).fun_div (hL.fun_pow n) fun t ht ↦ pow_ne_zero n (hl0 t ht))
    fun n t ht ↦ ?_
  obtain ⟨-, hZn, hrn, -⟩ := combRZ_log_identity e _ (hT t ht) n
  have ha := combRZ_norm_amp_sub_one_le e _ (hT t ht)
  have hid : (T t ^ n) e e / combRZ_eig (T t) ^ n - combRZ_amp (T t) e =
      combRZ_amp (T t) e * combRZ_rho (T t) e n := by
    rw [hZn]
    field_simp [pow_ne_zero n (hl0 t ht)]
    ring
  have han : ‖combRZ_amp (T t) e‖ ≤ 2 := by
    have h2 := norm_le_norm_add_norm_sub' (combRZ_amp (T t) e) 1
    rw [norm_one] at h2
    linarith
  rw [hid, norm_mul]
  calc ‖combRZ_amp (T t) e‖ * ‖combRZ_rho (T t) e n‖ ≤ 2 * (1 / 2 * (2 / 7) ^ n) :=
        mul_le_mul han hrn (norm_nonneg _) (by norm_num)
    _ = 1 * (2 / 7) ^ n := by ring

/-- **The error term is holomorphic.** Under the same hypotheses `t ↦ E_N(t)` is holomorphic on
`U`, for every `N`. -/
theorem combRZ_differentiableOn_err {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (U : Set ℂ) (hU : IsOpen U) (T : ℂ → Matrix ι ι ℂ)
    (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ T t i j) U)
    (hT : ∀ t ∈ U, combRZ_opNorm (T t - Matrix.single e e 1) ≤ 1 / 64) (N : ℕ) :
    DifferentiableOn ℂ (fun t ↦ combRZ_err (T t) e N) U := by
  have hZ := combRZ_an_differentiableOn_pow U T hd N e e
  have hL := combRZ_differentiableOn_eig e U hU T hd hT
  have hA := combRZ_differentiableOn_amp e U hU T hd hT
  have hden : ∀ t ∈ U, combRZ_amp (T t) e * combRZ_eig (T t) ^ N ≠ 0 := by
    intro t ht
    have h1 := combRZ_norm_eig_ge e _ (hT t ht)
    have h2 := combRZ_norm_amp_ge e _ (hT t ht)
    refine mul_ne_zero (fun h ↦ ?_) (pow_ne_zero N fun h ↦ ?_)
    · rw [h, norm_zero] at h2
      norm_num at h2
    · rw [h, norm_zero] at h1
      norm_num at h1
  have hrho : DifferentiableOn ℂ (fun t ↦ 1 + combRZ_rho (T t) e N) U := by
    simp only [combRZ_rho]
    exact ((hZ.fun_div (hA.fun_mul (hL.fun_pow N)) hden).sub_const 1).const_add 1
  refine hrho.clog fun t ht ↦ Complex.mem_slitPlane_of_norm_lt_one ?_
  have h1 := (combRZ_log_identity e _ (hT t ht) N).2.2.1
  have hp : ((2 : ℝ) / 7) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

end Ising3D
