import Ising.Shared.LowTemperature.Expansion.Definitions
import Ising.Shared.Analysis.PowerSeries.LineLogSeries
import Ising.Shared.Lattice.Currents.CurrentExpansion

/-!
# The low-temperature obstruction, analytic endpoint: Cauchy bounds for `log Ξ_L`
(`LT-UNIFORM-BOUND`, `LT-ANALYTIC-LIMIT` coefficient bounds, `LT-PHYSICAL-NORMALIZATION`)

If `Ξ_L` has no zero on the closed polydisc `|q|, |u| ≤ r`, then every coefficient of the formal
logarithm satisfies `|[q^a u^b] log Ξ_L| r^{a + b} ≤ 3 L³`: restricted to a complex line
`(q, u) = (l₀ s, l₁ s)` with `|l₀|, |l₁| ≤ r`, `Ξ_L` is a polynomial in `s` of degree at most
`max_S (A(S) + B(S)) ≤ 3 L³` without zeros in `|s| < 1`, whose logarithm has coefficients bounded
by its degree; a discrete Fourier inversion over the torus `l = (r ζ^j, r ζ^k)` isolates a
single coefficient. The bound is uniform in `L` after division by `L³`.

At real points `0 ≤ q, u < r` the real logarithm of `Ξ_L(q, u) ≥ 1` is the sum of the formal
logarithm (`lowTA_hasSum_log_Xi`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ### The partition polynomial and its constant coefficient -/

/-- A nonempty set of sites has `A(S) ≥ 1`: the bonds of direction `0` leaving its last and
entering its first site in direction `0` are distinct boundary bonds. -/
theorem lowTA_one_le_A {S : Finset Site} (hS : S.Nonempty) : 1 ≤ lowT_A S := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S (fun w ↦ w 0) hS
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image S (fun w ↦ w 0) hS
  have hc : ∀ (x : Site) (c : ℤ), (x + c • unitVec 0) 0 = x 0 + c := by
    intro x c
    simp [unitVec]
  have hv1 : v ∈ lowT_bdry 0 S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_union_left _ hv, ?_⟩
    have : v + unitVec 0 ∉ S := fun h ↦ by
      have := hmax _ h
      have h1 := hc v 1
      simp only [one_smul] at h1
      omega
    tauto
  have hw1 : w - unitVec 0 ∈ lowT_bdry 0 S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_union_right _
      (Finset.mem_image.2 ⟨w, hw, rfl⟩), ?_⟩
    have : w - unitVec 0 ∉ S := fun h ↦ by
      have := hmin _ h
      have h1 := hc w (-1)
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h1
      omega
    simp only [sub_add_cancel]
    tauto
  have hne : v ≠ w - unitVec 0 := by
    intro h
    have : w - unitVec 0 ∉ S := fun h' ↦ by
      have := hmin _ h'
      have h1 := hc w (-1)
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h1
      omega
    exact this (h ▸ hv)
  have h2 : 2 ≤ (lowT_bdry 0 S).card := by
    have := Finset.card_le_card (Finset.insert_subset hv1 (Finset.singleton_subset_iff.2 hw1))
    rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton] at this
    exact this
  unfold lowT_A
  omega

/-- The constant coefficient of `Ξ_L` is `1`: only the empty set has `A(S) = B(S) = 0`. -/
theorem lowTA_sum_ite_A_B (L : ℕ) {M : Type*} [AddCommMonoidWithOne M] :
    ∑ S ∈ (lowT_cube L).powerset, (if lowT_A S + lowT_B S = 0 then (1 : M) else 0) = 1 := by
  rw [Finset.sum_eq_single ∅]
  · simp [lowT_A, lowT_B, lowT_bdry]
  · intro S _ hS
    have := lowTA_one_le_A (Finset.nonempty_of_ne_empty hS)
    simp only [show lowT_A S + lowT_B S ≠ 0 by omega, ↓reduceIte]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- `Ξ_L` with rational coefficients, as a power series. -/
noncomputable def lowTA_XiSeries (L : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  ((MvPolynomial.map (Int.castRingHom ℚ) (lowT_Xi L) : MvPolynomial (Fin 2) ℚ) :
    MvPowerSeries (Fin 2) ℚ)

/-- The formal logarithm of `Ξ_L` is the logarithm of `lowTA_XiSeries L`. -/
theorem lowTA_logXi_eq (L : ℕ) :
    lowT_logXi L = (PowerSeries.log ℚ).subst (lowTA_XiSeries L - 1) := rfl

/-- The constant coefficient of `Ξ_L` is `1`. -/
theorem lowTA_constantCoeff_XiSeries (L : ℕ) :
    MvPowerSeries.constantCoeff (lowTA_XiSeries L) = 1 := by
  rw [lowTA_XiSeries, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_map, lowT_Xi, MvPolynomial.coeff_sum]
  have h : ∀ S : Finset Site,
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ lowT_A S * MvPolynomial.X 1 ^ lowT_B S).coeff
        0 = if lowT_A S + lowT_B S = 0 then 1 else 0 := by
    intro S
    rw [← MvPolynomial.constantCoeff_eq, map_mul, map_pow, map_pow, MvPolynomial.constantCoeff_X,
      MvPolynomial.constantCoeff_X]
    rcases Nat.eq_zero_or_pos (lowT_A S) with h0 | h0
    · rcases Nat.eq_zero_or_pos (lowT_B S) with h1 | h1
      · simp [h0, h1]
      · simp [h0, zero_pow h1.ne', show lowT_B S ≠ 0 by omega]
    · simp only [zero_pow h0.ne', zero_mul, show lowT_A S + lowT_B S ≠ 0 by omega, ↓reduceIte]
  simp only [h]
  rw [map_sum]
  simp only [apply_ite, map_one, map_zero]
  exact lowTA_sum_ite_A_B L

/-! ### Restriction to complex lines -/

/-- The substitution `(q, u) ↦ (l₀ s, l₁ s)` onto the complex line with direction `l`. -/
noncomputable def lowTA_lineSubst (l : Fin 2 → ℂ) : Fin 2 → ℂ⟦X⟧ :=
  fun d ↦ PowerSeries.C (l d) * PowerSeries.X

/-- The line substitution is admissible. -/
theorem lowTA_hasSubst_lineSubst (l : Fin 2 → ℂ) : MvPowerSeries.HasSubst (lowTA_lineSubst l) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro d
  rw [lowTA_lineSubst, map_mul,
    show MvPowerSeries.constantCoeff (PowerSeries.X : ℂ⟦X⟧) = 0 from
      PowerSeries.constantCoeff_X, mul_zero]

/-- A monomial evaluated on a line: `∏_d (a_d x)^{e_d} = (∏_d a_d^{e_d}) x^{|e|}`. -/
theorem lowTA_finsuppProd_line_pow {R : Type*} [CommSemiring R] (a : Fin 2 → R) (x : R)
    (e : Fin 2 →₀ ℕ) :
    (e.prod fun d k ↦ (a d * x) ^ k) = (∏ d, a d ^ e d) * x ^ e.degree := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp only [mul_pow]

/-- A monomial in the line substitution is a scaled power of `X`. -/
theorem lowTA_finsuppProd_lineSubst (l : Fin 2 → ℂ) (e : Fin 2 →₀ ℕ) :
    (e.prod fun d k ↦ lowTA_lineSubst l d ^ k) =
      PowerSeries.C (∏ d, l d ^ e d) * PowerSeries.X ^ e.degree := by
  rw [map_prod]
  simp only [map_pow]
  exact lowTA_finsuppProd_line_pow (fun d ↦ PowerSeries.C (l d)) PowerSeries.X e

/-- Coefficients of a two-variable series restricted to the line with direction `l`. -/
theorem lowTA_coeff_subst_lineSubst (l : Fin 2 → ℂ) (f : MvPowerSeries (Fin 2) ℚ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (lowTA_lineSubst l) f) =
      ∑ e ∈ Finset.univ.finsuppAntidiag n,
        ((MvPowerSeries.coeff e f : ℚ) : ℂ) * ∏ d, l d ^ e d := by
  classical
  have hterm : ∀ e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e f •
      MvPowerSeries.coeff (Finsupp.single () n) (e.prod fun d k ↦ lowTA_lineSubst l d ^ k) =
      if e.degree = n then ((MvPowerSeries.coeff e f : ℚ) : ℂ) * ∏ d, l d ^ e d else 0 := by
    intro e
    rw [lowTA_finsuppProd_lineSubst]
    change _ • PowerSeries.coeff n _ = _
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · simp [Rat.smul_def]
    · omega
    · omega
    · simp
  change MvPowerSeries.coeff (Finsupp.single () n) _ = _
  rw [MvPowerSeries.coeff_subst (lowTA_hasSubst_lineSubst l), finsum_congr hterm,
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

/-- `Ξ_L` restricted to the line with direction `l`:
`s ↦ Σ_{S ⊆ Λ_L} l₀^{A(S)} l₁^{B(S)} s^{A(S) + B(S)}`. -/
noncomputable def lowTA_linePoly (L : ℕ) (l : Fin 2 → ℂ) : ℂ[X] :=
  ∑ S ∈ (lowT_cube L).powerset,
    Polynomial.C (l 0 ^ lowT_A S * l 1 ^ lowT_B S) * Polynomial.X ^ (lowT_A S + lowT_B S)

/-- Evaluating `lowTA_linePoly L l` at `s` evaluates `Ξ_L` at the point `l s`. -/
theorem lowTA_eval_linePoly (L : ℕ) (l : Fin 2 → ℂ) (s : ℂ) :
    (lowTA_linePoly L l).eval s = MvPolynomial.aeval (fun d ↦ l d * s) (lowT_Xi L) := by
  rw [lowTA_linePoly, Polynomial.eval_finsetSum, lowT_Xi, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_pow, MvPolynomial.aeval_X, mul_pow, pow_add]
  ring

/-- The constant coefficient of `lowTA_linePoly L l` is `1`. -/
theorem lowTA_coeff_zero_linePoly (L : ℕ) (l : Fin 2 → ℂ) : (lowTA_linePoly L l).coeff 0 = 1 := by
  rw [lowTA_linePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [← lowTA_sum_ite_A_B L (M := ℂ)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases h : lowT_A S + lowT_B S = 0
  · have h0 : lowT_A S = 0 := by omega
    have h1 : lowT_B S = 0 := by omega
    simp [h0, h1]
  · simp only [Ne.symm h, h, ↓reduceIte]

/-- `A(S) + B(S) ≤ 3 |S|`. -/
theorem lowTA_A_add_B_le (S : Finset Site) : lowT_A S + lowT_B S ≤ 3 * S.card := by
  have hb : ∀ i, (lowT_bdry i S).card ≤ 2 * S.card := by
    intro i
    calc (lowT_bdry i S).card ≤ (S ∪ S.image (· - unitVec i)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ S.card + (S.image (· - unitVec i)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * S.card := by ring
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  unfold lowT_A lowT_B
  omega

/-- The degree of `lowTA_linePoly L l` is at most `3 L³`. -/
theorem lowTA_natDegree_linePoly_le (L : ℕ) (l : Fin 2 → ℂ) :
    (lowTA_linePoly L l).natDegree ≤ 3 * L ^ 3 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S hS ↦ ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  refine (lowTA_A_add_B_le S).trans ?_
  have h := Finset.card_le_card (Finset.mem_powerset.1 hS)
  have hc : (lowT_cube L).card = L ^ 3 := by
    simp [lowT_cube, box, Fintype.card_piFinset]
  omega

/-- The line substitution turns `Ξ_L` into `lowTA_linePoly L l`. -/
theorem lowTA_subst_lineSubst_XiSeries (L : ℕ) (l : Fin 2 → ℂ) :
    MvPowerSeries.subst (lowTA_lineSubst l) (lowTA_XiSeries L) =
      ((lowTA_linePoly L l : ℂ[X]) : ℂ⟦X⟧) := by
  rw [lowTA_XiSeries, MvPowerSeries.subst_coe, lowT_Xi, map_sum, map_sum, lowTA_linePoly,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.aeval_X, lowTA_lineSubst,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, mul_pow,
    pow_add]
  ring

/-- The line substitution commutes with the formal logarithm. -/
theorem lowTA_subst_lineSubst_logXi (L : ℕ) (l : Fin 2 → ℂ) :
    MvPowerSeries.subst (lowTA_lineSubst l) (lowT_logXi L) =
      (PowerSeries.log ℂ).subst (((lowTA_linePoly L l : ℂ[X]) : ℂ⟦X⟧) - 1) := by
  have hh : PowerSeries.HasSubst (lowTA_XiSeries L - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (by rw [map_sub, lowTA_constantCoeff_XiSeries, map_one, sub_self])
  have hq : PowerSeries.HasSubst (((lowTA_linePoly L l : ℂ[X]) : ℂ⟦X⟧) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_sub, map_one]
      change PowerSeries.constantCoeff _ - 1 = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        lowTA_coeff_zero_linePoly, sub_self])
  have h1 : MvPowerSeries.subst (lowTA_lineSubst l) (lowTA_XiSeries L - 1) =
      ((lowTA_linePoly L l : ℂ[X]) : ℂ⟦X⟧) - 1 := by
    rw [← MvPowerSeries.coe_substAlgHom (lowTA_hasSubst_lineSubst l), map_sub, map_one,
      MvPowerSeries.coe_substAlgHom, lowTA_subst_lineSubst_XiSeries]
  rw [lowTA_logXi_eq, PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (a := fun _ : Unit ↦ lowTA_XiSeries L - 1) (PowerSeries.hasSubst_iff.mp hh)
    (lowTA_hasSubst_lineSubst l), h1,
    ← PowerSeries.map_log (algebraMap ℚ ℂ), PowerSeries.map_algebraMap_eq_subst_X,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hq, PowerSeries.subst_X hq]
  rfl

/-! ### The coefficient bound -/

/-- On a complex line inside the zero-free polydisc, the coefficient sums of `log Ξ_L` along the
line are bounded by `3 L³`. -/
theorem lowTA_norm_sum_coeff_logXi_line_le (L : ℕ) {r : ℝ}
    (hzf : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r → ‖z.2‖ ≤ r → MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) ≠ 0)
    (l : Fin 2 → ℂ) (hl : ∀ d, ‖l d‖ ≤ r) (n : ℕ) :
    ‖∑ e ∈ Finset.univ.finsuppAntidiag n,
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * ∏ d, l d ^ e d‖ ≤ 3 * (L : ℝ) ^ 3 := by
  rw [← lowTA_coeff_subst_lineSubst, lowTA_subst_lineSubst_logXi]
  refine (norm_coeff_log_le_of_zero_free _ (lowTA_coeff_zero_linePoly L l) (fun s hs ↦ ?_)
    n).trans ?_
  · rw [lowTA_eval_linePoly]
    have hle : ∀ d, ‖l d * s‖ ≤ r := fun d ↦ by
      rw [norm_mul]
      calc ‖l d‖ * ‖s‖ ≤ ‖l d‖ * 1 := mul_le_mul_of_nonneg_left hs.le (norm_nonneg _)
        _ = ‖l d‖ := mul_one _
        _ ≤ r := hl d
    have hfun : (fun d ↦ l d * s) = ![(l 0 * s, l 1 * s).1, (l 0 * s, l 1 * s).2] := by
      funext d
      fin_cases d <;> rfl
    rw [hfun]
    exact hzf (l 0 * s, l 1 * s) (hle 0) (hle 1)
  · exact_mod_cast lowTA_natDegree_linePoly_le L l

/-- Discrete Fourier inversion on the torus `(ℤ/N)²`: twisting by `ζ^{-k·m}` and summing over
`k` isolates the coefficient of `m`. -/
theorem lowTA_sum_twist {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N)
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
      simp [sq]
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

/-- **Coefficient bound on a zero-free polydisc.** If `Ξ_L` has no zero on the closed polydisc of
radius `r > 0`, then `|[q^a u^b] log Ξ_L| · r^{a + b} ≤ 3 L³`. -/
theorem lowTA_abs_coeff_logXi_le (L : ℕ) {r : ℝ} (hr : 0 < r)
    (hzf : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r → ‖z.2‖ ≤ r → MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) ≠ 0)
    (e : Fin 2 →₀ ℕ) :
    |((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℝ)| * r ^ (e 0 + e 1) ≤ 3 * (L : ℝ) ^ 3 := by
  set m := e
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
    have h1 : e d ≤ n :=
      he.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)
    omega
  have hm : m ∈ S := by
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum m).symm, Finset.subset_univ _⟩
  set c : (Fin 2 →₀ ℕ) → ℂ := fun e ↦
    ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * ∏ d, (r : ℂ) ^ e d
  set l : (Fin 2 → Fin N) → Fin 2 → ℂ := fun k d ↦ (r : ℂ) * ζ ^ (k d : ℕ)
  have hlρ : ∀ k d, ‖l k d‖ ≤ r := by
    intro k d
    simp [l, norm_pow, hζn, abs_of_pos hr]
  have hL : ∀ k, ∑ e ∈ S, ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * ∏ d, l k d ^ e d =
      ∑ e ∈ S, c e * ∏ d, ζ ^ ((k d : ℕ) * e d) := by
    intro k
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [c, l, mul_pow, Finset.prod_mul_distrib, ← pow_mul]
    ring
  have hid := lowTA_sum_twist hζ S c hS hm
  have hbound : ‖(N : ℂ) ^ 2 * c m‖ ≤ (N : ℝ) ^ 2 * (3 * (L : ℝ) ^ 3) := by
    rw [← hid]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin 2 → Fin N, ‖(∏ d, ζ ^ ((k d : ℕ) * ((N - 1) * m d))) *
          ∑ e ∈ S, c e * ∏ d, ζ ^ ((k d : ℕ) * e d)‖
        ≤ ∑ _k : Fin 2 → Fin N, 3 * (L : ℝ) ^ 3 := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, ← hL k]
          simp only [norm_prod, norm_pow, hζn, one_pow, Finset.prod_const_one, one_mul]
          exact lowTA_norm_sum_coeff_logXi_line_le L hzf (l k) (hlρ k) n
      _ = (N : ℝ) ^ 2 * (3 * (L : ℝ) ^ 3) := by simp [Finset.card_univ]
  have hcm : ‖(N : ℂ) ^ 2 * c m‖ =
      (N : ℝ) ^ 2 * (|((MvPowerSeries.coeff m (lowT_logXi L) : ℚ) : ℝ)| * r ^ (m 0 + m 1)) := by
    simp [c, norm_pow, Complex.norm_ratCast, abs_of_pos hr, Fin.prod_univ_two, pow_add]
  rw [hcm] at hbound
  exact le_of_mul_le_mul_left hbound (by positivity)

/-! ### The real logarithm -/

/-- On a real ray strictly inside the zero-free polydisc (scaled by `θ > 0`), the degree-`n`
part of the formal logarithm is bounded by `3 L³ θⁿ`. -/
theorem lowTA_abs_sum_coeff_logXi_line_le (L : ℕ) {r : ℝ}
    (hzf : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r → ‖z.2‖ ≤ r → MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) ≠ 0)
    (θ : ℝ) (hθ : 0 < θ) (t : Fin 2 → ℝ) (ht0 : ∀ d, 0 ≤ t d) (ht : ∀ d, t d ≤ θ * r) (n : ℕ) :
    |∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℝ) * ∏ d, t d ^ e d| ≤
      3 * (L : ℝ) ^ 3 * θ ^ n := by
  have hl : ∀ d, ‖((t d / θ : ℝ) : ℂ)‖ ≤ r := by
    intro d
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (ht0 d) hθ.le),
      div_le_iff₀ hθ]
    linarith [ht d]
  have h := lowTA_norm_sum_coeff_logXi_line_le L hzf (fun d ↦ ((t d / θ : ℝ) : ℂ)) hl n
  have heq : ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
      ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℝ) * ∏ d, t d ^ e d =
      θ ^ n * ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℝ) * ∏ d, (t d / θ) ^ e d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.mem_finsuppAntidiag] at he
    have hprod : ∏ d, t d ^ e d = θ ^ n * ∏ d, (t d / θ) ^ e d := by
      rw [← he.1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      rw [← mul_pow, mul_div_cancel₀ _ hθ.ne']
    rw [hprod]
    ring
  rw [heq, abs_mul, abs_of_pos (pow_pos hθ n), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hθ.le n)
  convert h using 1
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rfl

/-- `Ξ_L ≥ 1` at nonnegative real points (the empty configuration contributes `1`). -/
theorem lowTA_one_le_aeval_Xi (L : ℕ) (t : Fin 2 → ℝ) (ht : ∀ d, 0 ≤ t d) :
    1 ≤ MvPolynomial.aeval t (lowT_Xi L) := by
  rw [lowT_Xi, map_sum]
  have h := Finset.single_le_sum (f := fun S : Finset Site ↦
      MvPolynomial.aeval t ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ lowT_A S *
        MvPolynomial.X 1 ^ lowT_B S))
    (fun S _ ↦ ?_) (Finset.empty_mem_powerset (lowT_cube L))
  · simpa [lowT_A, lowT_B, lowT_bdry] using h
  · simp only [map_mul, map_pow, MvPolynomial.aeval_X]
    exact mul_nonneg (pow_nonneg (ht 0) _) (pow_nonneg (ht 1) _)

/-- `Ξ_L` on the real ray through `t`, expanded in the real parts of the coefficients of
`lowTA_linePoly`. -/
theorem lowTA_aeval_line_eq_sum (L : ℕ) (t : Fin 2 → ℝ) (s : ℝ) :
    MvPolynomial.aeval (fun d ↦ t d * s) (lowT_Xi L) =
      ∑ n ∈ Finset.range ((lowTA_linePoly L fun d ↦ (t d : ℂ)).natDegree + 1),
        ((lowTA_linePoly L fun d ↦ (t d : ℂ)).coeff n).re * s ^ n := by
  have h := lowTA_eval_linePoly L (fun d ↦ (t d : ℂ)) (s : ℂ)
  have hcast : MvPolynomial.aeval (fun d ↦ (t d : ℂ) * (s : ℂ)) (lowT_Xi L) =
      ((MvPolynomial.aeval (fun d ↦ t d * s) (lowT_Xi L) : ℝ) : ℂ) := by
    have hfun : (fun d ↦ (t d : ℂ) * (s : ℂ)) = (algebraMap ℝ ℂ) ∘ fun d ↦ t d * s := by
      funext d
      simp
    rw [hfun, MvPolynomial.aeval_algebraMap_apply, Complex.coe_algebraMap]
  rw [hcast, Polynomial.eval_eq_sum_range] at h
  apply_fun Complex.re at h
  rw [Complex.ofReal_re] at h
  rw [← h, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- Along the ray through a nonnegative real point `t` strictly inside a zero-free polydisc, the
logarithm of `Ξ_L` is the sum of the degree-`n` parts of its formal logarithm. -/
theorem lowTA_hasSum_log_Xi_line (L : ℕ) {r : ℝ}
    (hzf : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r → ‖z.2‖ ≤ r → MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) ≠ 0)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (t : Fin 2 → ℝ) (ht0 : ∀ d, 0 ≤ t d)
    (ht : ∀ d, t d ≤ θ * r) (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℝ) * ∏ d, t d ^ e d)
      (Real.log (MvPolynomial.aeval t (lowT_Xi L))) := by
  set Lc : ℕ → ℝ := fun n ↦ ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
    ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℝ) * ∏ d, t d ^ e d with hL_def
  set Qc : ℂ[X] := lowTA_linePoly L fun d ↦ (t d : ℂ) with hQc
  set F : ℂ⟦X⟧ := (PowerSeries.log ℂ).subst ((Qc : ℂ⟦X⟧) - 1) with hF
  have hQc0 : Qc.coeff 0 = 1 := lowTA_coeff_zero_linePoly L _
  have hLF : ∀ n, PowerSeries.coeff n F = (Lc n : ℂ) := by
    intro n
    rw [hF, hQc, ← lowTA_subst_lineSubst_logXi, lowTA_coeff_subst_lineSubst]
    simp only [hL_def]
    push_cast
    rfl
  set q : ℕ → ℝ := fun n ↦ (Qc.coeff n).re with hq_def
  set N := Qc.natDegree with hN
  have hC : ∀ n : ℕ, (n : ℝ) * q n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      q ij.1 * (ij.2 * Lc ij.2) := by
    intro n
    have h := congrArg Complex.re (natCast_mul_coeff_eq_sum_log_subst Qc hQc0 n)
    simp only [← hF, hLF, Complex.re_sum] at h
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h
    refine h.trans (Finset.sum_congr rfl fun ij _ ↦ ?_)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_mul_ofReal]
  have hL0 : Lc 0 = 0 := by
    have hg0 : PowerSeries.constantCoeff ((Qc : ℂ⟦X⟧) - 1) = 0 := by
      rw [map_sub, map_one, Polynomial.constantCoeff_coe, hQc0, sub_self]
    have h : PowerSeries.coeff 0 F = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact PowerSeries.constantCoeff_subst_eq_zero hg0 _ PowerSeries.constantCoeff_log
    rw [hLF] at h
    exact_mod_cast h
  set ρ : ℝ := (θ + 1) / 2 with hr_def
  have hr0 : 0 < ρ := by positivity
  have hr1 : ρ < 1 := by linarith
  have hLb : ∀ n, |Lc n| ≤ 3 * (L : ℝ) ^ 3 * ρ ^ n :=
    lowTA_abs_sum_coeff_logXi_line_le L hzf ρ hr0 t ht0 fun d ↦ (ht d).trans
      (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  set P : ℝ → ℝ := fun s ↦ MvPolynomial.aeval (fun d ↦ t d * s) (lowT_Xi L) with hP_def
  set f : ℝ → ℝ := fun y ↦ ∑' n, Lc n * y ^ n with hf_def
  set D : ℝ → ℝ := fun y ↦ ∑' n, Lc n * (n * y ^ (n - 1)) with hD_def
  set P' : ℝ → ℝ := fun y ↦ ∑ n ∈ Finset.range (N + 1), q n * (n * y ^ (n - 1)) with hP'_def
  have hPsum : ∀ y : ℝ, P y = ∑ n ∈ Finset.range (N + 1), q n * y ^ n :=
    lowTA_aeval_line_eq_sum L t
  have hPpos : ∀ y : ℝ, 0 ≤ y → 0 < P y := fun y hy ↦
    zero_lt_one.trans_le (lowTA_one_le_aeval_Xi L _ fun d ↦ mul_nonneg (ht0 d) hy)
  have hq : ∀ n ∉ Finset.range (N + 1), q n = 0 := fun n hn ↦ by
    have hn' : N < n := by simpa using hn
    simp [hq_def, Polynomial.coeff_eq_zero_of_natDegree_lt hn']
  have hderivP : ∀ x : ℝ, HasDerivAt P (P' x) x := by
    intro x
    have hfun : P = fun y ↦ ∑ n ∈ Finset.range (N + 1), q n * y ^ n := funext hPsum
    rw [hfun]
    exact HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow n x).const_mul (q n)
  have hderivf : ∀ x : ℝ, ρ * |x| < 1 → HasDerivAt f (D x) x :=
    fun x hx ↦ hasDerivAt_tsum_mul_pow_of_rate Lc _ ρ hr0.le hLb x hx
  have hid : ∀ s : ℝ, 0 < s → s < 1 → P s * D s = P' s := by
    intro s hs hs1
    have hsa : ρ * |s| < 1 := by
      rw [abs_of_pos hs]
      nlinarith
    have hE : s * D s = ∑' n, (n * Lc n) * s ^ n := by
      rw [hD_def, ← tsum_mul_left]
      congr 1
      funext n
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have hP's : s * P' s = ∑ n ∈ Finset.range (N + 1), (n * q n) * s ^ n := by
      rw [hP'_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have h1 : Summable fun n ↦ ‖q n * s ^ n‖ :=
      summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ by simp [hq n hn]
    have h2 : Summable fun n ↦ ‖(n * Lc n) * s ^ n‖ := by
      refine summable_norm_mul_pow_of_rate (fun n ↦ n * Lc n) (3 * (L : ℝ) ^ 3) ρ 1 hr0.le
        (fun n ↦ ?_) s hsa
      rw [abs_mul, Nat.abs_cast, pow_one]
      calc (n : ℝ) * |Lc n| ≤ n * (3 * (L : ℝ) ^ 3 * ρ ^ n) :=
            mul_le_mul_of_nonneg_left (hLb n) (Nat.cast_nonneg n)
        _ = _ := by ring
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2
    have hPs : ∑' n, q n * s ^ n = P s := by
      rw [hPsum, tsum_eq_sum fun n hn ↦ by simp [hq n hn]]
    have hterm : ∀ n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        q kl.1 * s ^ kl.1 * ((kl.2 * Lc kl.2) * s ^ kl.2) = (n * q n) * s ^ n := by
      intro n
      rw [hC n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      rw [← hkl, pow_add]
      ring
    simp only [hterm] at hcauchy
    rw [hPs, tsum_eq_sum (f := fun n : ℕ ↦ (n : ℝ) * q n * s ^ n)
      fun n hn ↦ by simp [hq n hn], ← hP's, ← hE] at hcauchy
    apply mul_left_cancel₀ hs.ne'
    rw [← hcauchy]
    ring
  have hsum1 : Summable Lc := by
    have h := (summable_norm_mul_pow_of_rate Lc _ ρ 0 hr0.le
      (fun n ↦ by simpa using hLb n) 1 (by rw [abs_one, mul_one]; exact hr1)).of_norm
    simpa using h
  have hf0 : f 0 = 0 := by
    change ∑' n, Lc n * (0 : ℝ) ^ n = 0
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp [hL0]
  have hf1 : f 1 = ∑' n, Lc n := by simp [hf_def]
  have hP0 : P 0 = 1 := by
    rw [hPsum, Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [hn]) (by simp)]
    simp [hq_def, hQc0]
  have hP1 : P 1 = MvPolynomial.aeval t (lowT_Xi L) := by simp [hP_def]
  suffices h : Real.log (P 1) = f 1 by
    rw [← hP1, h, hf1]
    exact hsum1.hasSum
  set g : ℝ → ℝ := fun y ↦ Real.log (P y) - f y with hg_def
  have hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (P' x / P x - D x) x := by
    intro x hx
    exact ((hderivP x).log (hPpos x hx.1).ne').sub
      (hderivf x (by rw [abs_of_nonneg hx.1]; nlinarith [hx.2]))
  obtain ⟨ξ, -, hξeq⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) zero_lt_one
    (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      have h := hg x ⟨hx.1.le, hx.2.le⟩
      rwa [← hid x hx.1 hx.2, mul_div_cancel_left₀ _ (hPpos x hx.1.le).ne', sub_self] at h
  have hg0 : g 0 = 0 := by
    simp only [hg_def, hP0, hf0, Real.log_one, sub_zero]
  rw [hg0, sub_zero, sub_zero, div_one, eq_comm] at hξeq
  simpa [hg_def, sub_eq_zero] using hξeq

/-- The geometric majorant `θ^{|m|}` is summable over the monomials in two variables. -/
theorem lowTA_summable_pow_degree (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    Summable fun m : Fin 2 →₀ ℕ ↦ θ ^ m.degree := by
  have h := summable_pi_prod_of_nonneg (fun (_ : Fin 2) (k : ℕ) ↦ θ ^ k)
    (fun _ k ↦ pow_nonneg hθ0 k) fun _ ↦ summable_geometric_of_lt_one hθ0 hθ
  refine ((Finsupp.equivFunOnFinite (α := Fin 2) (M := ℕ)).summable_iff.mpr h).congr
    fun m ↦ ?_
  simp [Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]

/-- **The real logarithm is the sum of the formal logarithm.** If `Ξ_L` has no zero on the
closed polydisc of radius `r`, then at every real point `0 ≤ q, u < r`,
`log Ξ_L(q, u) = Σ_e [q^{e₀} u^{e₁}] log Ξ_L · q^{e₀} u^{e₁}`. -/
theorem lowTA_hasSum_log_Xi (L : ℕ) {r : ℝ} (hr : 0 < r)
    (hzf : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r → ‖z.2‖ ≤ r → MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) ≠ 0)
    (q u : ℝ) (hq0 : 0 ≤ q) (hu0 : 0 ≤ u) (hq : q < r) (hu : u < r) :
    HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℝ) * q ^ e 0 * u ^ e 1)
      (Real.log (MvPolynomial.eval ![q, u]
        (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L)))) := by
  set t : Fin 2 → ℝ := ![q, u] with ht_def
  set θ : ℝ := max q u / r with hθ_def
  have hθ0 : 0 ≤ θ := div_nonneg (le_max_of_le_left hq0) hr.le
  have hθ1 : θ < 1 := by
    rw [hθ_def, div_lt_one hr]
    exact max_lt hq hu
  have ht0 : ∀ d, 0 ≤ t d := by
    intro d
    fin_cases d
    · exact hq0
    · exact hu0
  have ht : ∀ d, t d ≤ θ * r := by
    intro d
    rw [hθ_def, div_mul_cancel₀ _ hr.ne']
    fin_cases d
    · exact le_max_left q u
    · exact le_max_right q u
  have hval : MvPolynomial.eval ![q, u] (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L)) =
      MvPolynomial.aeval t (lowT_Xi L) := by
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    congr 1
  have hfun : (fun e : Fin 2 →₀ ℕ ↦
      ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℝ) * q ^ e 0 * u ^ e 1) =
      fun e ↦ ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℝ) * ∏ d, t d ^ e d := by
    funext e
    simp [ht_def, Fin.prod_univ_two, mul_assoc]
  rw [hval, hfun]
  set f : (Fin 2 →₀ ℕ) → ℝ := fun m ↦
    ((MvPowerSeries.coeff m (lowT_logXi L) : ℚ) : ℝ) * ∏ d, t d ^ m d
  have hs : Summable f := by
    refine ((lowTA_summable_pow_degree θ hθ0 hθ1).mul_left (3 * (L : ℝ) ^ 3)).of_norm_bounded
      fun m ↦ ?_
    rw [Real.norm_eq_abs]
    have hc := lowTA_abs_coeff_logXi_le L hr hzf m
    have hprod : ∏ d, t d ^ m d ≤ r ^ (m 0 + m 1) * θ ^ m.degree := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, pow_add, pow_add, Fin.prod_univ_two]
      have h0 : t 0 ^ m 0 ≤ (θ * r) ^ m 0 := pow_le_pow_left₀ (ht0 0) (ht 0) _
      have h1 : t 1 ^ m 1 ≤ (θ * r) ^ m 1 := pow_le_pow_left₀ (ht0 1) (ht 1) _
      calc t 0 ^ m 0 * t 1 ^ m 1 ≤ (θ * r) ^ m 0 * (θ * r) ^ m 1 :=
            mul_le_mul h0 h1 (pow_nonneg (ht0 1) _) (pow_nonneg (by positivity) _)
        _ = r ^ m 0 * r ^ m 1 * (θ ^ m 0 * θ ^ m 1) := by rw [mul_pow, mul_pow]; ring
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun d _ ↦ pow_nonneg (ht0 d) _)]
    calc |((MvPowerSeries.coeff m (lowT_logXi L) : ℚ) : ℝ)| * ∏ d, t d ^ m d
        ≤ |((MvPowerSeries.coeff m (lowT_logXi L) : ℚ) : ℝ)| *
            (r ^ (m 0 + m 1) * θ ^ m.degree) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = (|((MvPowerSeries.coeff m (lowT_logXi L) : ℚ) : ℝ)| * r ^ (m 0 + m 1)) *
            θ ^ m.degree := by ring
      _ ≤ 3 * (L : ℝ) ^ 3 * θ ^ m.degree := mul_le_mul_of_nonneg_right hc (pow_nonneg hθ0 _)
  have hline : HasSum (fun n : ℕ ↦ ∑ e ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag n,
      f e) (∑' m, f m) := by
    refine (hs.hasSum.tsum_fiberwise Finsupp.degree).congr_fun fun n ↦ ?_
    have hset : Finsupp.degree ⁻¹' {n} =
        (((Finset.univ : Finset (Fin 2)).finsuppAntidiag n : Finset (Fin 2 →₀ ℕ)) :
          Set (Fin 2 →₀ ℕ)) := by
      ext e
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    rw [hset, Finset.tsum_subtype']
  rw [(lowTA_hasSum_log_Xi_line L hzf θ hθ0 hθ1 t ht0 ht hr).unique hline]
  exact hs.hasSum

end Ising3D
