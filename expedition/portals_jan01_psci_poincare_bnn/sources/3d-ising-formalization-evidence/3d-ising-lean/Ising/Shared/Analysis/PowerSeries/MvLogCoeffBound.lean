import Ising.Shared.Analysis.PowerSeries.LogCoeffComplex
import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Series.HalfSeriesMul
import Ising.Shared.Pressure.Convergence.IsoPolyBridge

/-!
# Coefficients of the logarithm of the even-subgraph polynomial on a zero-free polydisc

Restricting `halfPoly G` to a complex line `q_d = l_d s` through the origin gives a univariate
polynomial `linePoly G l` whose formal logarithm has coefficients
`Σ_{|e| = n} [q^e] logSeries G · l^e`. On the closed polydisc of polyradius `ρ` these are bounded
by `|G|` (`norm_coeff_log_le_of_zero_free`), and a discrete Fourier inversion over the torus
`l_d = ρ_d ζ^{k_d}` (with `ζ` a primitive `(n+1)`-th root of unity) isolates a single
coefficient.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The substitution `q_d ↦ l_d s` restricting a three-variable series to the complex line
through the origin with direction `l`. -/
noncomputable def lineSubst (l : Fin 3 → ℂ) : Fin 3 → ℂ⟦X⟧ :=
  fun d ↦ PowerSeries.C (l d) * PowerSeries.X

/-- The line substitution is admissible. -/
theorem hasSubst_lineSubst (l : Fin 3 → ℂ) : MvPowerSeries.HasSubst (lineSubst l) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro d
  rw [lineSubst, map_mul,
    show MvPowerSeries.constantCoeff (PowerSeries.X : ℂ⟦X⟧) = 0 from
      PowerSeries.constantCoeff_X, mul_zero]

/-- A monomial evaluated on a line: `∏_d (a_d x)^{e_d} = (∏_d a_d^{e_d}) x^{|e|}`. -/
theorem finsuppProd_line_pow {R : Type*} [CommSemiring R] (a : Fin 3 → R) (x : R)
    (e : Fin 3 →₀ ℕ) :
    (e.prod fun d k ↦ (a d * x) ^ k) = (∏ d, a d ^ e d) * x ^ e.degree := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp only [mul_pow]

/-- A monomial in the line substitution is a scaled power of `X`. -/
theorem finsuppProd_lineSubst (l : Fin 3 → ℂ) (e : Fin 3 →₀ ℕ) :
    (e.prod fun d k ↦ lineSubst l d ^ k) =
      PowerSeries.C (∏ d, l d ^ e d) * PowerSeries.X ^ e.degree := by
  rw [map_prod]
  simp only [map_pow]
  exact finsuppProd_line_pow (fun d ↦ PowerSeries.C (l d)) PowerSeries.X e

/-- Coefficients of a three-variable series restricted to the line with direction `l`. -/
theorem coeff_subst_lineSubst (l : Fin 3 → ℂ) (f : MvPowerSeries (Fin 3) ℚ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (lineSubst l) f) =
      ∑ e ∈ Finset.univ.finsuppAntidiag n,
        ((MvPowerSeries.coeff e f : ℚ) : ℂ) * ∏ d, l d ^ e d := by
  classical
  have hterm : ∀ e : Fin 3 →₀ ℕ, MvPowerSeries.coeff e f •
      MvPowerSeries.coeff (Finsupp.single () n) (e.prod fun d k ↦ lineSubst l d ^ k) =
      if e.degree = n then ((MvPowerSeries.coeff e f : ℚ) : ℂ) * ∏ d, l d ^ e d else 0 := by
    intro e
    rw [finsuppProd_lineSubst]
    change _ • PowerSeries.coeff n _ = _
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · simp [Rat.smul_def]
    · omega
    · omega
    · simp
  change MvPowerSeries.coeff (Finsupp.single () n) _ = _
  rw [MvPowerSeries.coeff_subst (hasSubst_lineSubst l), finsum_congr hterm,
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

/-- The even-subgraph polynomial restricted to the line with direction `l`:
`s ↦ Σ_E (∏_d l_d^{|E_d|/2}) s^{|E|/2}`. -/
noncomputable def linePoly (G : Finset Bond) (l : Fin 3 → ℂ) : ℂ[X] :=
  ∑ E ∈ evenSubsets G,
    Polynomial.C (∏ d, l d ^ halfMonomial E d) * Polynomial.X ^ (halfMonomial E).degree

/-- Evaluating `linePoly G l` at `s` evaluates `halfPoly G` at the point `l s`. -/
theorem eval_linePoly (G : Finset Bond) (l : Fin 3 → ℂ) (s : ℂ) :
    (linePoly G l).eval s = MvPolynomial.aeval (fun d ↦ l d * s) (halfPoly G) := by
  rw [linePoly, halfPoly, Polynomial.eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, finsuppProd_line_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- The constant coefficient of `linePoly G l` is `1`. -/
theorem coeff_zero_linePoly (G : Finset Bond) (l : Fin 3 → ℂ) : (linePoly G l).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_linePoly]
  simp only [mul_zero]
  rw [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq, coeff_zero_halfPoly, map_one]

/-- The degree of `linePoly G l` is at most the number of bonds of `G`. -/
theorem natDegree_linePoly_le (G : Finset Bond) (l : Fin 3 → ℂ) :
    (linePoly G l).natDegree ≤ G.card := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun E hE ↦ ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [Finsupp.degree_eq_sum]
  calc ∑ d, halfMonomial E d ≤ ∑ d, dirCount E d :=
        Finset.sum_le_sum fun d _ ↦ Nat.div_le_self _ _
    _ = E.card := isoPoly_sum_dirCount E
    _ ≤ G.card := Finset.card_le_card (mem_evenSubsets.mp hE).1

/-- The line substitution turns `halfSeries G` into `linePoly G l`. -/
theorem subst_lineSubst_halfSeries (G : Finset Bond) (l : Fin 3 → ℂ) :
    MvPowerSeries.subst (lineSubst l) (halfSeries G) = ((linePoly G l : ℂ[X]) : ℂ⟦X⟧) := by
  rw [halfSeries, MvPowerSeries.subst_coe, halfPoly, map_sum, map_sum, linePoly,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [MvPolynomial.map_monomial, map_one, MvPolynomial.aeval_monomial, map_one, one_mul,
    finsuppProd_lineSubst, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

/-- The line substitution commutes with the formal logarithm. -/
theorem subst_lineSubst_logSeries (G : Finset Bond) (l : Fin 3 → ℂ) :
    MvPowerSeries.subst (lineSubst l) (logSeries G) =
      (PowerSeries.log ℂ).subst (((linePoly G l : ℂ[X]) : ℂ⟦X⟧) - 1) := by
  have hh : PowerSeries.HasSubst (halfSeries G - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (by rw [map_sub, constantCoeff_halfSeries, map_one, sub_self])
  have hq : PowerSeries.HasSubst (((linePoly G l : ℂ[X]) : ℂ⟦X⟧) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_sub, map_one]
      change PowerSeries.constantCoeff _ - 1 = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        coeff_zero_linePoly, sub_self])
  have h1 : MvPowerSeries.subst (lineSubst l) (halfSeries G - 1) =
      ((linePoly G l : ℂ[X]) : ℂ⟦X⟧) - 1 := by
    rw [← MvPowerSeries.coe_substAlgHom (hasSubst_lineSubst l), map_sub, map_one,
      MvPowerSeries.coe_substAlgHom, subst_lineSubst_halfSeries]
  rw [logSeries, PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (a := fun _ : Unit ↦ halfSeries G - 1) (PowerSeries.hasSubst_iff.mp hh)
    (hasSubst_lineSubst l), h1,
    ← PowerSeries.map_log (algebraMap ℚ ℂ), PowerSeries.map_algebraMap_eq_subst_X,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hq, PowerSeries.subst_X hq]
  rfl

/-- On a line inside the zero-free polydisc, the coefficient sums of `logSeries G` along the
line are bounded by `|G|`. -/
theorem norm_sum_coeff_logSeries_line_le (G : Finset Bond) (ρ : Fin 3 → ℝ)
    (hzf : ∀ z : Fin 3 → ℂ, (∀ d, ‖z d‖ ≤ ρ d) → MvPolynomial.aeval z (halfPoly G) ≠ 0)
    (l : Fin 3 → ℂ) (hl : ∀ d, ‖l d‖ ≤ ρ d) (n : ℕ) :
    ‖∑ e ∈ Finset.univ.finsuppAntidiag n,
        ((MvPowerSeries.coeff e (logSeries G) : ℚ) : ℂ) * ∏ d, l d ^ e d‖ ≤ G.card := by
  rw [← coeff_subst_lineSubst, subst_lineSubst_logSeries]
  refine (norm_coeff_log_le_of_zero_free _ (coeff_zero_linePoly G l) (fun s hs ↦ ?_) n).trans ?_
  · rw [eval_linePoly]
    refine hzf _ fun d ↦ ?_
    rw [norm_mul]
    calc ‖l d‖ * ‖s‖ ≤ ‖l d‖ * 1 := mul_le_mul_of_nonneg_left hs.le (norm_nonneg _)
      _ = ‖l d‖ := mul_one _
      _ ≤ ρ d := hl d
  · exact_mod_cast natDegree_linePoly_le G l

/-- Orthogonality of the powers of a primitive `N`-th root of unity. -/
theorem sum_fin_rootOfUnity_pow_mul {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (e : ℕ) :
    ∑ j : Fin N, ζ ^ ((j : ℕ) * e) = if N ∣ e then (N : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ (j * e)) N]
  simp_rw [mul_comm _ e, pow_mul]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd e).mpr h]
    simp
  · have hne : ζ ^ e ≠ 1 := fun h' ↦ h ((hζ.pow_eq_one_iff_dvd e).mp h')
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- For `a, b < N`, `N ∣ (N - 1) a + b` exactly when `b = a`. -/
theorem dvd_pred_mul_add_iff {N a b : ℕ} (ha : a < N) (hb : b < N) :
    N ∣ (N - 1) * a + b ↔ b = a := by
  constructor
  · intro h
    have hz : (N : ℤ) ∣ (b : ℤ) - a := by
      have h1 : (N : ℤ) ∣ (((N - 1) * a + b : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
      have h2 : (((N - 1) * a + b : ℕ) : ℤ) = N * a + ((b : ℤ) - a) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
        ring
      rw [h2] at h1
      exact (dvd_add_right (dvd_mul_right _ _)).mp h1
    have h3 := Int.eq_zero_of_abs_lt_dvd hz (by rw [abs_lt]; constructor <;> omega)
    omega
  · rintro rfl
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact ⟨b, by rw [Nat.add_sub_cancel]; ring⟩

/-- Discrete Fourier inversion on the torus `(ℤ/N)³`: twisting by `ζ^{-k·m}` and summing over
`k` isolates the coefficient of `m`. -/
theorem sum_twist_rootOfUnity {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N)
    (S : Finset (Fin 3 →₀ ℕ)) (c : (Fin 3 →₀ ℕ) → ℂ) (hS : ∀ e ∈ S, ∀ d, e d < N)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ S) :
    ∑ k : Fin 3 → Fin N, (∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d))) *
      ∑ e ∈ S, c e * ∏ d, ζ ^ ((k d : ℕ) * e d) = (N : ℂ) ^ 3 * c m := by
  have hinner : ∀ e ∈ S, ∑ k : Fin 3 → Fin N,
      ∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d + e d)) = if e = m then (N : ℂ) ^ 3 else 0 := by
    intro e he
    rw [← Fintype.prod_sum (fun d (j : Fin N) ↦ ζ ^ ((j : ℕ) * ((N - 1) * m d + e d)))]
    simp_rw [sum_fin_rootOfUnity_pow_mul hζ, dvd_pred_mul_add_iff (hS m hm _) (hS e he _)]
    split_ifs with h
    · subst h
      simp [pow_three]
    · obtain ⟨d, hd⟩ : ∃ d, e d ≠ m d := by
        by_contra h'
        push Not at h'
        exact h (Finsupp.ext h')
      exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd])
  calc _ = ∑ k : Fin 3 → Fin N, ∑ e ∈ S,
        c e * ∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d + e d)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [mul_add, pow_add, Finset.prod_mul_distrib]
        ring
    _ = ∑ e ∈ S, c e * ∑ k : Fin 3 → Fin N,
        ∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d + e d)) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ e ∈ S, c e * if e = m then (N : ℂ) ^ 3 else 0 :=
        Finset.sum_congr rfl fun e he ↦ by rw [hinner e he]
    _ = _ := by simp [hm, mul_comm]

/-- If the even-subgraph polynomial of `G` has no zeros on the closed polydisc of polyradius
`ρ`, then `|[q^m] log| · ρ^m ≤ |G|` for every monomial `m`. -/
theorem abs_coeff_logSeries_mul_le (G : Finset Bond) (ρ : Fin 3 → ℝ) (hρ : ∀ d, 0 < ρ d)
    (hzf : ∀ z : Fin 3 → ℂ, (∀ d, ‖z d‖ ≤ ρ d) → MvPolynomial.aeval z (halfPoly G) ≠ 0)
    (m : Fin 3 →₀ ℕ) :
    |((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℝ)| * ∏ d, ρ d ^ m d ≤ G.card := by
  set n := m.degree
  set N := n + 1
  have hNpos : 0 < N := Nat.succ_pos n
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hNpos.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hNpos.ne'
  set S : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag n
  have hS : ∀ e ∈ S, ∀ d, e d < N := by
    intro e he d
    rw [Finset.mem_finsuppAntidiag] at he
    have h1 : e d ≤ n := he.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)
    omega
  have hm : m ∈ S := by
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum m).symm, Finset.subset_univ _⟩
  set c : (Fin 3 →₀ ℕ) → ℂ := fun e ↦
    ((MvPowerSeries.coeff e (logSeries G) : ℚ) : ℂ) * ∏ d, (ρ d : ℂ) ^ e d
  set l : (Fin 3 → Fin N) → Fin 3 → ℂ := fun k d ↦ (ρ d : ℂ) * ζ ^ (k d : ℕ)
  have hlρ : ∀ k d, ‖l k d‖ ≤ ρ d := by
    intro k d
    simp [l, norm_pow, hζn, abs_of_pos (hρ d)]
  have hL : ∀ k, ∑ e ∈ S, ((MvPowerSeries.coeff e (logSeries G) : ℚ) : ℂ) * ∏ d, l k d ^ e d =
      ∑ e ∈ S, c e * ∏ d, ζ ^ ((k d : ℕ) * e d) := by
    intro k
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [c, l, mul_pow, Finset.prod_mul_distrib, ← pow_mul]
    ring
  have hid := sum_twist_rootOfUnity hζ S c hS hm
  have hbound : ‖(N : ℂ) ^ 3 * c m‖ ≤ (N : ℝ) ^ 3 * G.card := by
    rw [← hid]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin 3 → Fin N, ‖(∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d))) *
          ∑ e ∈ S, c e * ∏ d, ζ ^ ((k d : ℕ) * e d)‖
        ≤ ∑ _k : Fin 3 → Fin N, (G.card : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, ← hL k]
          simp only [norm_prod, norm_pow, hζn, one_pow, Finset.prod_const_one, one_mul]
          exact norm_sum_coeff_logSeries_line_le G ρ hzf (l k) (hlρ k) n
      _ = (N : ℝ) ^ 3 * G.card := by simp [Finset.card_univ]
  have hcm : ‖(N : ℂ) ^ 3 * c m‖ =
      (N : ℝ) ^ 3 * (|((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℝ)| * ∏ d, ρ d ^ m d) := by
    simp [c, norm_pow, norm_prod, Complex.norm_ratCast, abs_of_pos (hρ _)]
  rw [hcm] at hbound
  exact le_of_mul_le_mul_left hbound (by positivity)

end Ising3D
