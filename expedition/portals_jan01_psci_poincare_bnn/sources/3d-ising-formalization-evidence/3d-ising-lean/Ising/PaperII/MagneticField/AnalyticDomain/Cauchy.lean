import Ising.Shared.Lattice.PeriodicBoxes.GraphCauchyBound
import Ising.Shared.Analysis.PowerSeries.MvLogCoeffBound
import Ising.PaperII.MagneticField.Transforms.PhiStab

/-!
# Cauchy estimates for the logarithm of a two-variable polynomial (stage ExAK, tex l.4012)

Paper: `cubic_ising_onsager.tex`, appendix `field:app-locality`, l.4012: "Cauchy's coefficient
estimates". Let `P ∈ ℤ[v, q]` have constant term `1`, with formal logarithm
`log P ∈ ℚ[[v, q]]`, and let `G` be a continuous logarithm of `P` on the closed polydisc
`|v| ≤ r₀`, `|q| ≤ r₁` with `G(0, 0) = 0` and `|G| ≤ B` there. Then

* `exAK_cau_coeff_bound`: `|[v^m q^k] log P| r₀^m r₁^k ≤ B` for all `m`, `k`;
* `exAK_cau_hasSum`: on the open polydisc `G(v, q) = Σ_{m,k} [v^m q^k] log P · v^m q^k`.

Proof. Restrict to a complex line `s ↦ (l₀ s, l₁ s)` through the origin inside the polydisc. The
restriction of `G` is a continuous logarithm of a one-variable polynomial on the closed unit
disc, hence holomorphic inside (`combQA_cau_differentiableAt_of_exp`), and its Taylor
coefficients are the coefficients of the formal logarithm (`combRZ_fm_iteratedDeriv_log`), i.e.
the sums `Σ_{m+k=n} [v^m q^k] log P · l₀^m l₁^k`. Cauchy's estimate bounds them by `B`, and a
discrete Fourier inversion over the torus `l = (r₀ ζ^a, r₁ ζ^b)` isolates one coefficient. The
Taylor series of the restriction to the line through `(v, q)` gives the second statement.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

/-- The substitution `(v, q) ↦ (l₀ s, l₁ s)` restricting a two-variable series to the complex
line through the origin with direction `l`. -/
noncomputable def exAK_cau_lineSubst (l : Fin 2 → ℂ) : Fin 2 → PowerSeries ℂ :=
  fun d ↦ PowerSeries.C (l d) * PowerSeries.X

/-- The two-variable line substitution is admissible: its components have constant
coefficient `0`. -/
theorem exAK_cau_hasSubst_lineSubst (l : Fin 2 → ℂ) :
    MvPowerSeries.HasSubst (exAK_cau_lineSubst l) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro d
  rw [exAK_cau_lineSubst, map_mul,
    show MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℂ) = 0 from
      PowerSeries.constantCoeff_X, mul_zero]

/-- A two-variable monomial evaluated on a line:
`∏_d (a_d x)^{e_d} = (∏_d a_d^{e_d}) x^{|e|}`. -/
theorem exAK_cau_finsuppProd_line_pow {R : Type*} [CommSemiring R] (a : Fin 2 → R) (x : R)
    (e : Fin 2 →₀ ℕ) :
    (e.prod fun d k ↦ (a d * x) ^ k) = (∏ d, a d ^ e d) * x ^ e.degree := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp only [mul_pow]

/-- A two-variable monomial in the line substitution is a scaled power of `X`:
`∏_d (l_d X)^{e_d} = (∏_d l_d^{e_d}) X^{|e|}`. -/
theorem exAK_cau_finsuppProd_lineSubst (l : Fin 2 → ℂ) (e : Fin 2 →₀ ℕ) :
    (e.prod fun d k ↦ exAK_cau_lineSubst l d ^ k) =
      PowerSeries.C (∏ d, l d ^ e d) * PowerSeries.X ^ e.degree := by
  rw [map_prod]
  simp only [map_pow]
  exact exAK_cau_finsuppProd_line_pow (fun d ↦ PowerSeries.C (l d)) PowerSeries.X e

/-- Coefficients of a two-variable series `f` restricted to the line with direction `l`:
`[s^n] f(l₀ s, l₁ s) = Σ_{|e| = n} [v^{e₀} q^{e₁}] f · l₀^{e₀} l₁^{e₁}`. -/
theorem exAK_cau_coeff_subst_lineSubst (l : Fin 2 → ℂ) (f : MvPowerSeries (Fin 2) ℚ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (exAK_cau_lineSubst l) f) =
      ∑ e ∈ Finset.univ.finsuppAntidiag n,
        ((MvPowerSeries.coeff e f : ℚ) : ℂ) * ∏ d, l d ^ e d := by
  classical
  have hterm : ∀ e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e f •
      MvPowerSeries.coeff (Finsupp.single () n)
        (e.prod fun d k ↦ exAK_cau_lineSubst l d ^ k) =
      if e.degree = n then ((MvPowerSeries.coeff e f : ℚ) : ℂ) * ∏ d, l d ^ e d else 0 := by
    intro e
    rw [exAK_cau_finsuppProd_lineSubst]
    change _ • PowerSeries.coeff n _ = _
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · simp [Rat.smul_def]
    · omega
    · omega
    · simp
  change MvPowerSeries.coeff (Finsupp.single () n) _ = _
  rw [MvPowerSeries.coeff_subst (exAK_cau_hasSubst_lineSubst l), finsum_congr hterm,
    finsum_eq_sum_of_support_subset (s := Finset.univ.finsuppAntidiag n)]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum] at he
    simp only [he.1, ↓reduceIte]
  · intro e he
    rw [Function.mem_support] at he
    have h : e.degree = n := by
      by_contra h
      exact he (by simp [h])
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
    exact ⟨h, Finset.subset_univ _⟩

/-- The restriction `Q_l(s) = P(l₀ s, l₁ s)` of an integer polynomial in two variables to the
complex line through the origin with direction `l`, as a one-variable complex polynomial. -/
noncomputable def exAK_cau_linePoly (P : MvPolynomial (Fin 2) ℤ) (l : Fin 2 → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.aeval (fun d ↦ Polynomial.C (l d) * Polynomial.X) P

/-- Evaluating the line polynomial at `s` evaluates `P` at the point `(l₀ s, l₁ s)`. -/
theorem exAK_cau_eval_linePoly (P : MvPolynomial (Fin 2) ℤ) (l : Fin 2 → ℂ) (s : ℂ) :
    (exAK_cau_linePoly P l).eval s = MvPolynomial.aeval ![l 0 * s, l 1 * s] P := by
  rw [exAK_cau_linePoly, ← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    fin_cases i <;> simp

/-- The line polynomial of a polynomial with constant coefficient `1` has constant
coefficient `1`. -/
theorem exAK_cau_coeff_zero_linePoly (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) (l : Fin 2 → ℂ) :
    (exAK_cau_linePoly P l).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, exAK_cau_eval_linePoly]
  have h0 : (![l 0 * 0, l 1 * 0] : Fin 2 → ℂ) = 0 := by
    funext i
    fin_cases i <;> simp
  have h := MvPolynomial.aeval_zero' (S₁ := ℂ) P
  rw [hP, map_one] at h
  rw [h0]
  exact h

/-- The line substitution turns the power series of `P` (with rational coefficients) into the
line polynomial `Q_l`. -/
theorem exAK_cau_subst_lineSubst_series (P : MvPolynomial (Fin 2) ℤ) (l : Fin 2 → ℂ) :
    MvPowerSeries.subst (exAK_cau_lineSubst l)
      (MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) =
      ((exAK_cau_linePoly P l : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [MvPowerSeries.subst_coe, exAK_cau_linePoly,
    ← Polynomial.coeToPowerSeries.ringHom_apply, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp [exAK_cau_lineSubst]

/-- The line substitution commutes with the formal logarithm:
`(log P)(l₀ s, l₁ s) = log Q_l(s)` as formal power series in `s`. -/
theorem exAK_cau_subst_lineSubst_log (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) (l : Fin 2 → ℂ) :
    MvPowerSeries.subst (exAK_cau_lineSubst l) ((PowerSeries.log ℚ).subst
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) =
      (PowerSeries.log ℂ).subst
        (((exAK_cau_linePoly P l : Polynomial ℂ) : PowerSeries ℂ) - 1) := by
  have hc : MvPowerSeries.constantCoeff
      (MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      MvPolynomial.coeff_map]
    change (Int.castRingHom ℚ) (MvPolynomial.constantCoeff P) = 1
    rw [hP, map_one]
  have hh : PowerSeries.HasSubst
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_sub, hc, map_one, sub_self])
  have hq : PowerSeries.HasSubst
      (((exAK_cau_linePoly P l : Polynomial ℂ) : PowerSeries ℂ) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_sub, map_one]
      change PowerSeries.constantCoeff _ - 1 = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        exAK_cau_coeff_zero_linePoly P hP l, sub_self])
  have h1 : MvPowerSeries.subst (exAK_cau_lineSubst l)
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1) =
      ((exAK_cau_linePoly P l : Polynomial ℂ) : PowerSeries ℂ) - 1 := by
    rw [← MvPowerSeries.coe_substAlgHom (exAK_cau_hasSubst_lineSubst l), map_sub, map_one,
      MvPowerSeries.coe_substAlgHom, exAK_cau_subst_lineSubst_series]
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (a := fun _ : Unit ↦
      (MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)
    (PowerSeries.hasSubst_iff.mp hh) (exAK_cau_hasSubst_lineSubst l), h1,
    ← PowerSeries.map_log (algebraMap ℚ ℂ), PowerSeries.map_algebraMap_eq_subst_X,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hq, PowerSeries.subst_X hq]
  rfl

/-- The `n`-th coefficient sum of the formal logarithm of `P` along the line with direction
`l`: `S_n(l) = Σ_{m+k=n} [v^m q^k] log P · l₀^m l₁^k`. -/
noncomputable def exAK_cau_lineSum (P : MvPolynomial (Fin 2) ℤ) (l : Fin 2 → ℂ) (n : ℕ) : ℂ :=
  ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
    ((MvPowerSeries.coeff e ((PowerSeries.log ℚ).subst
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) : ℚ) : ℂ) *
      ∏ d, l d ^ e d

/-- **The one-variable step.** Let `G` be a continuous logarithm of `P` on the closed polydisc
`|v| ≤ r₀`, `|q| ≤ r₁` with `G(0, 0) = 0` and `|G| ≤ B`, and let `l` be a point of the polydisc.
Then the line sums satisfy `|S_n(l)| ≤ B` (Cauchy's estimate on the unit circle), and
`G(l₀ s, l₁ s) = Σ_n S_n(l) s^n` for `|s| < 1` (Taylor's series). -/
theorem exAK_cau_line (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) {r₀ r₁ B : ℝ}
    (G : ℂ × ℂ → ℂ) (hG0 : G (0, 0) = 0)
    (hcont : ContinuousOn G {p : ℂ × ℂ | ‖p.1‖ ≤ r₀ ∧ ‖p.2‖ ≤ r₁})
    (hexp : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ r₀ → ‖p.2‖ ≤ r₁ →
      Complex.exp (G p) = MvPolynomial.aeval ![p.1, p.2] P)
    (hB : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ r₀ → ‖p.2‖ ≤ r₁ → ‖G p‖ ≤ B) (l : Fin 2 → ℂ)
    (hl0 : ‖l 0‖ ≤ r₀) (hl1 : ‖l 1‖ ≤ r₁) :
    (∀ n, ‖exAK_cau_lineSum P l n‖ ≤ B) ∧ ∀ s : ℂ, ‖s‖ < 1 →
      HasSum (fun n ↦ exAK_cau_lineSum P l n * s ^ n) (G (l 0 * s, l 1 * s)) := by
  have hmem : ∀ s : ℂ, ‖s‖ ≤ 1 → ‖l 0 * s‖ ≤ r₀ ∧ ‖l 1 * s‖ ≤ r₁ := by
    intro s hs
    constructor
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans hl0
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans hl1
  set g : ℂ → ℂ := fun s ↦ G (l 0 * s, l 1 * s) with hg
  have hgcont : ContinuousOn g (Metric.closedBall 0 1) := by
    refine hcont.comp (by fun_prop) fun s hs ↦ ?_
    rw [mem_closedBall_zero_iff] at hs
    exact hmem s hs
  have hgexp : ∀ s : ℂ, ‖s‖ ≤ 1 → Complex.exp (g s) = (exAK_cau_linePoly P l).eval s := by
    intro s hs
    rw [exAK_cau_eval_linePoly]
    exact hexp _ (hmem s hs).1 (hmem s hs).2
  have hg0 : g 0 = 0 := by simp [hg, hG0]
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro z hz
    refine (combQA_cau_differentiableAt_of_exp
      (hgcont.continuousAt (Metric.closedBall_mem_nhds_of_mem hz))
      (exAK_cau_linePoly P l).differentiableAt ?_).differentiableWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact hgexp w (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hw))
  have hdc : DiffContOnCl ℂ g (Metric.ball 0 1) :=
    ⟨hdiff, by rwa [closure_ball _ one_ne_zero]⟩
  have hid : ∀ n, iteratedDeriv n g 0 / (n.factorial : ℂ) = exAK_cau_lineSum P l n := by
    intro n
    rw [exAK_cau_lineSum, ← exAK_cau_coeff_subst_lineSubst, exAK_cau_subst_lineSubst_log P hP l]
    exact combRZ_fm_iteratedDeriv_log _ (exAK_cau_coeff_zero_linePoly P hP l) g 1 one_pos hdiff
      hg0 (fun t ht ↦ hgexp t (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall ht))) n
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos hdc
      (C := B) fun z hz ↦ by
        have hz1 : ‖z‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp hz).le
        exact hB _ (hmem z hz1).1 (hmem z hz1).2
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [← hid, norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
    refine hcauchy.trans (le_of_eq ?_)
    rw [one_pow, div_one, mul_comm]
  · have h := Complex.hasSum_taylorSeries_on_ball hdiff (z := s) (by rwa [mem_ball_zero_iff])
    convert h using 1
    funext n
    rw [← hid, sub_zero, smul_eq_mul, smul_eq_mul]
    ring

/-- Discrete Fourier inversion on the torus `(ℤ/N)²`: twisting by `ζ^{-k·m}` and summing over
`k` isolates the coefficient of `m`. -/
theorem exAK_cau_sum_twist_rootOfUnity {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N)
    (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ e ∈ S, ∀ d, e d < N)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ S) :
    ∑ k : Fin 2 → Fin N, (∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d))) *
      ∑ e ∈ S, c e * ∏ d, ζ ^ ((k d : ℕ) * e d) = (N : ℂ) ^ 2 * c m := by
  have hinner : ∀ e ∈ S, ∑ k : Fin 2 → Fin N,
      ∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d + e d)) = if e = m then (N : ℂ) ^ 2 else 0 := by
    intro e he
    rw [← Fintype.prod_sum (fun d (j : Fin N) ↦ ζ ^ ((j : ℕ) * ((N - 1) * m d + e d)))]
    simp_rw [sum_fin_rootOfUnity_pow_mul hζ, dvd_pred_mul_add_iff (hS m hm _) (hS e he _)]
    split_ifs with h
    · subst h
      simp [pow_two]
    · obtain ⟨d, hd⟩ : ∃ d, e d ≠ m d := by
        by_contra h'
        push Not at h'
        exact h (Finsupp.ext h')
      exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd])
  calc _ = ∑ k : Fin 2 → Fin N, ∑ e ∈ S,
        c e * ∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d + e d)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [mul_add, pow_add, Finset.prod_mul_distrib]
        ring
    _ = ∑ e ∈ S, c e * ∑ k : Fin 2 → Fin N,
        ∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d + e d)) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ e ∈ S, c e * if e = m then (N : ℂ) ^ 2 else 0 :=
        Finset.sum_congr rfl fun e he ↦ by rw [hinner e he]
    _ = _ := by simp [hm, mul_comm]

/-- **Fourier inversion of the line bounds.** If the coefficient sums
`Σ_{|e| = n} [x^e] F · l^e` of a two-variable series `F` are bounded by `B` for all directions
`l` in the closed polydisc of polyradius `ρ`, then `|[x^m] F| ρ^m ≤ B` for every monomial
`m`. -/
theorem exAK_cau_fourier (F : MvPowerSeries (Fin 2) ℚ) (ρ : Fin 2 → ℝ) (hρ : ∀ d, 0 < ρ d)
    (B : ℝ)
    (hline : ∀ l : Fin 2 → ℂ, (∀ d, ‖l d‖ ≤ ρ d) → ∀ n : ℕ,
      ‖∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e F : ℚ) : ℂ) * ∏ d, l d ^ e d‖ ≤ B)
    (m : Fin 2 →₀ ℕ) :
    |((MvPowerSeries.coeff m F : ℚ) : ℝ)| * ∏ d, ρ d ^ m d ≤ B := by
  set n := m.degree
  set N := n + 1
  have hNpos : 0 < N := Nat.succ_pos n
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hNpos.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hNpos.ne'
  set S : Finset (Fin 2 →₀ ℕ) := Finset.univ.finsuppAntidiag n
  have hS : ∀ e ∈ S, ∀ d, e d < N := by
    intro e he d
    rw [Finset.mem_finsuppAntidiag] at he
    have h1 : e d ≤ n := he.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)
    omega
  have hm : m ∈ S := by
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum m).symm, Finset.subset_univ _⟩
  set c : (Fin 2 →₀ ℕ) → ℂ := fun e ↦
    ((MvPowerSeries.coeff e F : ℚ) : ℂ) * ∏ d, (ρ d : ℂ) ^ e d
  set l : (Fin 2 → Fin N) → Fin 2 → ℂ := fun k d ↦ (ρ d : ℂ) * ζ ^ (k d : ℕ)
  have hlρ : ∀ k d, ‖l k d‖ ≤ ρ d := by
    intro k d
    simp [l, norm_pow, hζn, abs_of_pos (hρ d)]
  have hL : ∀ k, ∑ e ∈ S, ((MvPowerSeries.coeff e F : ℚ) : ℂ) * ∏ d, l k d ^ e d =
      ∑ e ∈ S, c e * ∏ d, ζ ^ ((k d : ℕ) * e d) := by
    intro k
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [c, l, mul_pow, Finset.prod_mul_distrib, ← pow_mul]
    ring
  have hid := exAK_cau_sum_twist_rootOfUnity hζ S c hS hm
  have hbound : ‖(N : ℂ) ^ 2 * c m‖ ≤ (N : ℝ) ^ 2 * B := by
    rw [← hid]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin 2 → Fin N, ‖(∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d))) *
          ∑ e ∈ S, c e * ∏ d, ζ ^ ((k d : ℕ) * e d)‖
        ≤ ∑ _k : Fin 2 → Fin N, B := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, ← hL k]
          simp only [norm_prod, norm_pow, hζn, one_pow, Finset.prod_const_one, one_mul]
          exact hline (l k) (hlρ k) n
      _ = (N : ℝ) ^ 2 * B := by simp [Finset.card_univ]
  have hcm : ‖(N : ℂ) ^ 2 * c m‖ =
      (N : ℝ) ^ 2 * (|((MvPowerSeries.coeff m F : ℚ) : ℝ)| * ∏ d, ρ d ^ m d) := by
    simp [c, norm_pow, Complex.norm_ratCast, abs_of_pos (hρ _)]
  rw [hcm] at hbound
  exact le_of_mul_le_mul_left hbound (by positivity)

/-- **Cauchy's coefficient estimate** (tex l.4012). Let `P ∈ ℤ[v, q]` have constant term `1` and
let `G` be a continuous logarithm of `P` on the closed polydisc `|v| ≤ r₀`, `|q| ≤ r₁`, with
`G(0, 0) = 0` and `|G| ≤ B` there. Then the coefficients of the formal logarithm satisfy
`|[v^m q^k] log P| r₀^m r₁^k ≤ B`. -/
theorem exAK_cau_coeff_bound (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) {r₀ r₁ B : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (G : ℂ × ℂ → ℂ) (hG0 : G (0, 0) = 0)
    (hcont : ContinuousOn G {p : ℂ × ℂ | ‖p.1‖ ≤ r₀ ∧ ‖p.2‖ ≤ r₁})
    (hexp : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ r₀ → ‖p.2‖ ≤ r₁ →
      Complex.exp (G p) = MvPolynomial.aeval ![p.1, p.2] P)
    (hB : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ r₀ → ‖p.2‖ ≤ r₁ → ‖G p‖ ≤ B) (m k : ℕ) :
    |((MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k)
        ((PowerSeries.log ℚ).subst
          ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) : ℚ) : ℝ)| *
      (r₀ ^ m * r₁ ^ k) ≤ B := by
  have hρ : ∀ d : Fin 2, 0 < (![r₀, r₁] : Fin 2 → ℝ) d := by
    intro d
    fin_cases d
    · exact hr₀
    · exact hr₁
  have h := exAK_cau_fourier ((PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) ![r₀, r₁] hρ B
    (fun l hl ↦ (exAK_cau_line P hP G hG0 hcont hexp hB l (hl 0) (hl 1)).1)
    (Finsupp.single 0 m + Finsupp.single 1 k)
  have hprod : ∏ d : Fin 2, (![r₀, r₁] : Fin 2 → ℝ) d ^
      (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) k) d = r₀ ^ m * r₁ ^ k := by
    simp [Fin.prod_univ_two]
  rw [hprod] at h
  exact h

/-- The sum over the exponents `e` of two variables of total degree `n` is the sum over the
antidiagonal `m + k = n`, with `e = (m, k)`. -/
theorem exAK_cau_sum_finsuppAntidiag (f : (Fin 2 →₀ ℕ) → ℂ) (n : ℕ) :
    ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n, f e =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        f (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) := by
  refine Finset.sum_nbij' (fun e ↦ (e 0, e 1))
    (fun p ↦ Finsupp.single 0 p.1 + Finsupp.single 1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_finsuppAntidiag, Fin.sum_univ_two] at he
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr he.1
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [Finset.mem_finsuppAntidiag, Fin.sum_univ_two]
    refine ⟨by simpa using hp, Finset.subset_univ _⟩
  · intro e _
    exact (exAI_fin2_eq e).symm
  · intro p _
    simp
  · intro e _
    rw [← exAI_fin2_eq e]

/-- **The logarithm is the sum of the formal logarithm** (tex l.4012). Under the hypotheses of
`exAK_cau_coeff_bound`, at every point of the open polydisc `|v| < r₀`, `|q| < r₁` the series
`Σ_{m,k} [v^m q^k] log P · v^m q^k` converges (unconditionally) to `G(v, q)`. -/
theorem exAK_cau_hasSum (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) {r₀ r₁ B : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (G : ℂ × ℂ → ℂ) (hG0 : G (0, 0) = 0)
    (hcont : ContinuousOn G {p : ℂ × ℂ | ‖p.1‖ ≤ r₀ ∧ ‖p.2‖ ≤ r₁})
    (hexp : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ r₀ → ‖p.2‖ ≤ r₁ →
      Complex.exp (G p) = MvPolynomial.aeval ![p.1, p.2] P)
    (hB : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ r₀ → ‖p.2‖ ≤ r₁ → ‖G p‖ ≤ B) {v q : ℂ} (hv : ‖v‖ < r₀)
    (hq : ‖q‖ < r₁) :
    HasSum (fun e : ℕ × ℕ ↦
      ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
        ((PowerSeries.log ℚ).subst
          ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) : ℚ) : ℂ) *
        v ^ e.1 * q ^ e.2) (G (v, q)) := by
  set F : MvPowerSeries (Fin 2) ℚ := (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1) with hF
  set f : ℕ × ℕ → ℂ := fun e ↦
    ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) F : ℚ) : ℂ) *
      v ^ e.1 * q ^ e.2 with hf
  -- the family is summable in norm
  have hx0 : 0 ≤ ‖v‖ / r₀ := div_nonneg (norm_nonneg _) hr₀.le
  have hx1 : ‖v‖ / r₀ < 1 := (div_lt_one hr₀).mpr hv
  have hy0 : 0 ≤ ‖q‖ / r₁ := div_nonneg (norm_nonneg _) hr₁.le
  have hy1 : ‖q‖ / r₁ < 1 := (div_lt_one hr₁).mpr hq
  have hmaj : Summable fun e : ℕ × ℕ ↦ B * ((‖v‖ / r₀) ^ e.1 * (‖q‖ / r₁) ^ e.2) :=
    ((summable_geometric_of_lt_one hx0 hx1).mul_of_nonneg
      (summable_geometric_of_lt_one hy0 hy1) (fun _ ↦ pow_nonneg hx0 _)
      (fun _ ↦ pow_nonneg hy0 _)).mul_left B
  have hfsum : Summable f := by
    refine Summable.of_norm_bounded hmaj fun e ↦ ?_
    have h1 := exAK_cau_coeff_bound P hP hr₀ hr₁ G hG0 hcont hexp hB e.1 e.2
    rw [← hF] at h1
    have h2 : ‖f e‖ = |((MvPowerSeries.coeff
        (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) F : ℚ) : ℝ)| * (r₀ ^ e.1 * r₁ ^ e.2) *
        ((‖v‖ / r₀) ^ e.1 * (‖q‖ / r₁) ^ e.2) := by
      rw [hf]
      simp only [norm_mul, norm_pow, Complex.norm_ratCast, div_pow]
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1
      (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hy0 _))
  -- the line through `(v, q)`
  set ρ : ℝ := max (max (‖v‖ / r₀) (‖q‖ / r₁)) (1 / 2) with hρ
  have hρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt (max_lt hx1 hy1) (by norm_num)
  have hρv : ‖v‖ / r₀ ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hρq : ‖q‖ / r₁ ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρpos.ne'
  set l : Fin 2 → ℂ := ![v / ρ, q / ρ] with hl
  have hl0 : ‖l 0‖ ≤ r₀ := by
    simp only [hl, Matrix.cons_val_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
    rw [div_le_iff₀ hρpos]
    rw [div_le_iff₀ hr₀] at hρv
    linarith
  have hl1 : ‖l 1‖ ≤ r₁ := by
    simp only [hl, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hρpos.le]
    rw [div_le_iff₀ hρpos]
    rw [div_le_iff₀ hr₁] at hρq
    linarith
  have hline := (exAK_cau_line P hP G hG0 hcont hexp hB l hl0 hl1).2 (ρ : ℂ)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hρpos.le]; exact hρ1)
  have hpt : (l 0 * (ρ : ℂ), l 1 * (ρ : ℂ)) = (v, q) := by
    simp only [hl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_mul_cancel₀ _ hρne, div_mul_cancel₀ _ hρne]
  rw [hpt] at hline
  have hterm : ∀ n : ℕ, exAK_cau_lineSum P l n * (ρ : ℂ) ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p := by
    intro n
    rw [exAK_cau_lineSum, ← hF, exAK_cau_sum_finsuppAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h0 : (Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2) 0 = p.1 := by
      simp
    have h1 : (Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2) 1 = p.2 := by
      simp
    rw [hf, ← hp, Fin.prod_univ_two, h0, h1]
    simp only [hl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_pow,
      pow_add]
    field_simp
  -- regroup along antidiagonals
  have hsig : HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p)
      (∑' e, f e) := by
    have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      hfsum.hasSum
    refine h1.sigma fun n ↦ ?_
    have h2 := hasSum_fintype
      (fun c : Finset.HasAntidiagonal.antidiagonal n ↦ f (c : ℕ × ℕ))
    rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) f] at h2
    exact h2
  have heq : ∑' e, f e = G (v, q) :=
    hsig.unique (by simpa only [hterm] using hline)
  rw [← heq]
  exact hfsum.hasSum

end Ising3D
