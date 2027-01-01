import Ising.Shared.Anisotropic.Domain.DomainWalks
import Ising.Shared.Anisotropic.Domain.DomainRoots
import Ising.Shared.Analysis.PowerSeries.MvLogCoeffBound
import Ising.Shared.Lattice.Series.HtLogBridge
import Ising.Shared.Pressure.Convergence.AnisoZeroFree
import Ising.Shared.Lattice.Series.HalfPolyLogSeries
import Ising.Shared.Analyticity.Polymers.PolymerLog

/-!
# Lemma `aniso:analytic`, first part: zero-freeness and the logarithm bound

Combined manuscript, appendix "A common high-temperature domain". For `|x_a| ≤ 11/100` the
even-subgraph polynomial `D_S = Z_S^{HT}` of a finite region does not vanish, and the branch of
its logarithm at the origin, which is the sum of the coefficientwise series `log Z_S^{HT}`,
has modulus at most `(81/1000) |S|` (`combD_zeroFree_logBound`).

* Zero-freeness and the vertex-deletion ratios `|Z_S / Z_{S∖v} - 1| ≤ d = 14641/189000` come
  from `CombAnisoDomainWalks`; zero-freeness also holds on the larger polydisc `|x_a| ≤ 14/125`.
* On a complex line through the origin the formal logarithm is the logarithm of a polynomial
  without zeros in the closed unit disc (`CombAnisoDomainRoots`); the coefficient bound of
  `MvLogCoeffBound` gives absolute convergence on the closed polydisc `|x_a| ≤ 11/100`, and the
  sum `L(x)` satisfies `exp L(x) = Z_S^{HT}(x)` (`combD_htLog_summary`).
* The telescoped sum of principal logarithms of the vertex-deletion ratios
  (`combD_logChain`) is another logarithm, bounded by `-log(1 - d) |S| ≤ (81/1000) |S|`. Both
  logarithms are continuous along the segment `s ↦ s x`, `s ∈ [0, 1]`, and vanish at `s = 0`;
  uniqueness of lifts through the covering map `exp` identifies them.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ### The gas partition function and the even-subgraph polynomials -/

/-- The high-temperature polynomial evaluated at `v` is the gas partition function. -/
theorem combD_aeval_htPolynomial (v : Fin 3 → ℂ) (Λ : Finset Site) :
    MvPolynomial.aeval v (htPolynomial Λ) = gasZ v Λ := by
  rw [htPolynomial, gasZ, evenSubgraphs_eq_evenSubsets, map_sum]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [map_prod, bondWeight]
  simp only [MvPolynomial.aeval_X]

/-- At zero activity the gas partition function is `1`. -/
theorem combD_gasZ_zero (Λ : Finset Site) : gasZ (fun _ ↦ (0 : ℂ)) Λ = 1 := by
  rw [← combD_aeval_htPolynomial, MvPolynomial.aeval_zero', constantCoeff_htPolynomial, map_one]

/-- Zero-freeness of `halfPoly` at `z` with `|z_d| ≤ r²` from zero-freeness of the gas at the
square roots `|v_d| ≤ r`. -/
theorem combD_aeval_halfPoly_ne_zero (r : ℝ) (hr : 0 ≤ r)
    (hgas : ∀ v : Fin 3 → ℂ, (∀ d, ‖v d‖ ≤ r) → ∀ Λ : Finset Site, gasZ v Λ ≠ 0)
    (Λ : Finset Site) (z : Fin 3 → ℂ) (hz : ∀ d, ‖z d‖ ≤ r ^ 2) :
    MvPolynomial.aeval z (halfPoly (bonds Λ)) ≠ 0 := by
  set v : Fin 3 → ℂ := fun d ↦ z d ^ (2⁻¹ : ℂ)
  have hsq : ∀ d, v d ^ 2 = z d := fun d ↦ Complex.cpow_ofNat_inv_pow (z d) 2
  have hle : ∀ d, ‖v d‖ ≤ r := fun d ↦
    pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero |>.mp (by rw [← norm_pow, hsq]; exact hz d)
  have hz' : z = fun d ↦ v d ^ 2 := funext fun d ↦ (hsq d).symm
  rw [hz', aeval_halfPoly_eq_gasZ]
  exact hgas v hle Λ

/-- Zero-freeness of `halfPoly` on the closed polydisc `|q_d| ≤ (14/125)²`. -/
theorem combD_halfPoly_ne_zero (Λ : Finset Site) (z : Fin 3 → ℂ)
    (hz : ∀ d, ‖z d‖ ≤ (14 / 125) ^ 2) : MvPolynomial.aeval z (halfPoly (bonds Λ)) ≠ 0 :=
  combD_aeval_halfPoly_ne_zero (14 / 125) (by norm_num)
    (fun v hv Λ ↦ combD_gasZ_ne_zero_rho v hv Λ) Λ z hz

/-! ### `log Z^{HT}` in the variables `x` versus `q = x²` -/

/-- `log Z_Λ^{HT}(x) = (log halfSeries)(x²)`: the high-temperature logarithm is the
`2`-expansion of `logSeries (bonds Λ)`. -/
theorem combD_htLog_eq_expand (Λ : Finset Site) :
    htLog Λ = MvPowerSeries.expand 2 two_ne_zero (logSeries (bonds Λ)) := by
  set Y : MvPowerSeries (Fin 3) ℚ := halfSeries (bonds Λ) - 1 with hY
  have hY₂ : ((MvPolynomial.map (Int.castRingHom ℚ) (htPolynomial Λ) :
      MvPolynomial (Fin 3) ℚ) : MvPowerSeries (Fin 3) ℚ) - 1 =
        MvPowerSeries.expand 2 two_ne_zero Y := by
    rw [hY, map_sub, map_one, halfSeries, MvPowerSeries.expand_eq_expand,
      ← MvPolynomial.map_expand, ← htPolynomial_eq_expand]
  have hc : MvPowerSeries.constantCoeff Y = 0 := by
    rw [hY, map_sub, constantCoeff_halfSeries, map_one, sub_self]
  have hs : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero hc
  have key : MvPowerSeries.expand 2 two_ne_zero ((PowerSeries.log ℚ).subst Y) =
      (PowerSeries.log ℚ).subst (MvPowerSeries.expand 2 two_ne_zero Y) :=
    MvPowerSeries.expand_subst 2 two_ne_zero (PowerSeries.hasSubst_iff.mp hs)
  rw [htLog, hY₂, ← key, logSeries]

/-- The logarithm `log Z_Λ^{HT}` has zero constant coefficient. -/
theorem combD_coeff_zero_htLog (Λ : Finset Site) : MvPowerSeries.coeff 0 (htLog Λ) = 0 := by
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, combD_htLog_eq_expand,
    MvPowerSeries.constantCoeff_expand, logSeries]
  exact PowerSeries.constantCoeff_subst_eq_zero (by simp [constantCoeff_halfSeries]) _
    PowerSeries.constantCoeff_log

/-- Doubling a multi-index is injective. -/
theorem combD_two_smul_injective : Function.Injective fun m : Fin 3 →₀ ℕ ↦ 2 • m := by
  intro a b h
  ext i
  have := congrArg (fun m : Fin 3 →₀ ℕ ↦ m i) h
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  omega

/-- Only the doubled multi-indices occur in `log Z_Λ^{HT}`. -/
theorem combD_coeff_htLog_eq_zero (Λ : Finset Site) (n : Fin 3 →₀ ℕ)
    (hn : n ∉ Set.range fun m : Fin 3 →₀ ℕ ↦ 2 • m) : MvPowerSeries.coeff n (htLog Λ) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ 2 ∣ n i := by
    by_contra h
    push Not at h
    apply hn
    refine ⟨Finsupp.equivFunOnFinite.symm fun i ↦ n i / 2, ?_⟩
    ext i
    simp only [Finsupp.smul_apply, Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (h i)
  rw [combD_htLog_eq_expand]
  exact MvPowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ hi

/-- The term of index `2m` of the `x`-series is the term of index `m` of the `x²`-series. -/
theorem combD_htLog_term_two_smul (Λ : Finset Site) (x : Fin 3 → ℂ) (m : Fin 3 →₀ ℕ) :
    ((MvPowerSeries.coeff (2 • m) (htLog Λ) : ℚ) : ℂ) * ∏ i, x i ^ (2 • m) i =
      ((MvPowerSeries.coeff m (logSeries (bonds Λ)) : ℚ) : ℂ) * ∏ i, (x i ^ 2) ^ m i := by
  rw [coeff_two_smul_htLog]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← pow_mul]

/-- The terms of the `x`-series vanish off the doubled multi-indices. -/
theorem combD_htLog_term_eq_zero (Λ : Finset Site) (x : Fin 3 → ℂ) (n : Fin 3 →₀ ℕ)
    (hn : n ∉ Set.range fun m : Fin 3 →₀ ℕ ↦ 2 • m) :
    ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) * ∏ i, x i ^ n i = 0 := by
  rw [combD_coeff_htLog_eq_zero Λ n hn, Rat.cast_zero, zero_mul]

/-- Sums of the `x`-series are sums of the `x²`-series. -/
theorem combD_hasSum_htLog_iff (Λ : Finset Site) (x : Fin 3 → ℂ) (a : ℂ) :
    HasSum (fun n : Fin 3 →₀ ℕ ↦ ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) *
        ∏ i, x i ^ n i) a ↔
      HasSum (fun m : Fin 3 →₀ ℕ ↦ ((MvPowerSeries.coeff m (logSeries (bonds Λ)) : ℚ) : ℂ) *
        ∏ i, (x i ^ 2) ^ m i) a := by
  rw [← combD_two_smul_injective.hasSum_iff (combD_htLog_term_eq_zero Λ x)]
  exact Iff.of_eq (congrArg (HasSum · a) (funext fun m ↦ combD_htLog_term_two_smul Λ x m))

/-- The `tsum` of the `x`-series is the `tsum` of the `x²`-series. -/
theorem combD_tsum_htLog_eq (Λ : Finset Site) (x : Fin 3 → ℂ) :
    ∑' n : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) * ∏ i, x i ^ n i =
      ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m (logSeries (bonds Λ)) : ℚ) : ℂ) *
        ∏ i, (x i ^ 2) ^ m i := by
  rw [← combD_two_smul_injective.tsum_eq (f := fun n : Fin 3 →₀ ℕ ↦
    ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) * ∏ i, x i ^ n i) fun n hn ↦ by
      by_contra h
      exact hn (combD_htLog_term_eq_zero Λ x n h)]
  exact tsum_congr fun m ↦ combD_htLog_term_two_smul Λ x m

/-- Norm-summability of the `x`-series is norm-summability of the `x²`-series. -/
theorem combD_summable_norm_htLog_iff (Λ : Finset Site) (x : Fin 3 → ℂ) :
    (Summable fun n : Fin 3 →₀ ℕ ↦ ‖((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) *
        ∏ i, x i ^ n i‖) ↔
      Summable fun m : Fin 3 →₀ ℕ ↦ ‖((MvPowerSeries.coeff m (logSeries (bonds Λ)) : ℚ) : ℂ) *
        ∏ i, (x i ^ 2) ^ m i‖ := by
  rw [← combD_two_smul_injective.summable_iff fun n hn ↦ by
    rw [combD_htLog_term_eq_zero Λ x n hn, norm_zero]]
  exact Iff.of_eq (congrArg Summable (funext fun m ↦ by
    simp only [Function.comp_apply, combD_htLog_term_two_smul Λ x m]))

/-! ### The logarithm series at a complex point of a zero-free polydisc -/

/-- **The formal logarithm at a complex point.** If `halfPoly G` has no zeros on the closed
polydisc of radius `R` and `|q_d| ≤ θ R` with `θ < 1`, then the terms of `logSeries G` at `q`
are bounded by `|G| θ^{|m|}`, they are summable, and their sum is a logarithm of `halfPoly G`
at `q`. -/
theorem combD_logSeries_hasSum (G : Finset Bond) (R θ : ℝ) (hR : 0 < R) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1)
    (hzf : ∀ z : Fin 3 → ℂ, (∀ d, ‖z d‖ ≤ R) → MvPolynomial.aeval z (halfPoly G) ≠ 0)
    (q : Fin 3 → ℂ) (hq : ∀ d, ‖q d‖ ≤ θ * R) :
    (∀ m : Fin 3 →₀ ℕ, ‖((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℂ) * ∏ d, q d ^ m d‖ ≤
      G.card * θ ^ m.degree) ∧
    HasSum (fun m : Fin 3 →₀ ℕ ↦ ((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℂ) *
        ∏ d, q d ^ m d)
      (∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℂ) * ∏ d, q d ^ m d) ∧
    Complex.exp (∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℂ) *
        ∏ d, q d ^ m d) = MvPolynomial.aeval q (halfPoly G) := by
  set f : (Fin 3 →₀ ℕ) → ℂ := fun m ↦
    ((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℂ) * ∏ d, q d ^ m d with hf
  have hbound : ∀ m, ‖f m‖ ≤ G.card * θ ^ m.degree := by
    intro m
    have h := abs_coeff_logSeries_mul_prod_le G (fun _ ↦ R) (fun _ ↦ hR) hzf θ hθ0
      (fun d ↦ ‖q d‖) (fun d ↦ norm_nonneg _) hq m
    refine le_of_eq_of_le ?_ h
    rw [hf, norm_mul, norm_prod, Complex.norm_ratCast, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun d _ ↦ pow_nonneg (norm_nonneg _) _)]
    simp only [norm_pow]
  have hs : Summable f :=
    ((summable_pow_degree θ hθ0 hθ1).mul_left (G.card : ℝ)).of_norm_bounded hbound
  refine ⟨hbound, hs.hasSum, ?_⟩
  set Q : ℂ[X] := linePoly G q with hQ
  have hQ0 : Q.coeff 0 = 1 := coeff_zero_linePoly G q
  have hroots : ∀ ρ ∈ Q.roots, 1 < ‖ρ‖ := by
    intro ρ hρ
    by_contra hle
    push Not at hle
    have hroot := Polynomial.isRoot_of_mem_roots hρ
    rw [Polynomial.IsRoot, hQ, eval_linePoly] at hroot
    refine hzf _ (fun d ↦ ?_) hroot
    rw [norm_mul]
    calc ‖q d‖ * ‖ρ‖ ≤ θ * R * 1 :=
          mul_le_mul (hq d) hle (norm_nonneg _) (by positivity)
      _ ≤ R := by nlinarith
  obtain ⟨hsum, hexp⟩ := combD_hasSum_log_poly Q hQ0 hroots
  have hcoeff : ∀ n, PowerSeries.coeff n ((PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1)) =
      ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n, f e := by
    intro n
    rw [hQ, ← subst_lineSubst_logSeries, coeff_subst_lineSubst]
  have hline : HasSum (fun n : ℕ ↦ ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
      f e) (∑' m, f m) := by
    refine (hs.hasSum.tsum_fiberwise Finsupp.degree).congr_fun fun n ↦ ?_
    have hset : Finsupp.degree ⁻¹' {n} =
        (((Finset.univ : Finset (Fin 3)).finsuppAntidiag n : Finset (Fin 3 →₀ ℕ)) :
          Set (Fin 3 →₀ ℕ)) := by
      ext e
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    rw [hset, Finset.tsum_subtype']
  simp_rw [hcoeff] at hsum
  rw [hline.unique hsum, hexp, hQ, eval_linePoly]
  simp only [mul_one]

/-- **The `x`-series on the closed polydisc `|x_a| ≤ 11/100`.** The series `log Z_Λ^{HT}(x)`
converges absolutely, and its sum is a logarithm of `Z_Λ^{HT}(x)`. -/
theorem combD_htLog_summary (Λ : Finset Site) (x : Fin 3 → ℂ) (hx : ∀ d, ‖x d‖ ≤ 11 / 100) :
    (Summable fun n : Fin 3 →₀ ℕ ↦ ‖((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) *
        ∏ i, x i ^ n i‖) ∧
    HasSum (fun n : Fin 3 →₀ ℕ ↦ ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) *
        ∏ i, x i ^ n i)
      (∑' n : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) * ∏ i, x i ^ n i) ∧
    Complex.exp (∑' n : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) *
        ∏ i, x i ^ n i) = MvPolynomial.aeval x (htPolynomial Λ) := by
  have hq : ∀ d, ‖x d ^ 2‖ ≤ 3025 / 3136 * (14 / 125) ^ 2 := by
    intro d
    rw [norm_pow]
    have h := hx d
    have h0 := norm_nonneg (x d)
    nlinarith
  obtain ⟨hb, hsum, hexp⟩ := combD_logSeries_hasSum (bonds Λ) ((14 / 125) ^ 2) (3025 / 3136)
    (by norm_num) (by norm_num) (by norm_num) (combD_halfPoly_ne_zero Λ) (fun d ↦ x d ^ 2) hq
  have hsn : Summable fun m : Fin 3 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff m (logSeries (bonds Λ)) : ℚ) : ℂ) * ∏ i, (x i ^ 2) ^ m i‖ :=
    ((summable_pow_degree (3025 / 3136) (by norm_num) (by norm_num)).mul_left
      ((bonds Λ).card : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  refine ⟨(combD_summable_norm_htLog_iff Λ x).2 hsn, ?_, ?_⟩
  · rw [combD_hasSum_htLog_iff, combD_tsum_htLog_eq]
    exact hsum
  · rw [combD_tsum_htLog_eq, hexp, combD_aeval_htPolynomial, aeval_halfPoly_eq_gasZ]

/-! ### The telescoped logarithm of the vertex-deletion ratios -/

/-- The vertex-deletion ratio `Z_{R ∪ {y}} / Z_R` lies within `d = 14641/189000` of `1`. -/
theorem combD_ratio_le (v : Fin 3 → ℂ) (hv : ∀ d, ‖v d‖ ≤ 11 / 100) (R : Finset Site)
    (y : Site) : ‖gasZ v (insert y R) / gasZ v R - 1‖ ≤ 14641 / 189000 := by
  obtain ⟨hne, -⟩ := combD_gasZ_eleven v hv R
  by_cases hy : y ∈ R
  · rw [Finset.insert_eq_of_mem hy, div_self hne, sub_self, norm_zero]
    norm_num
  · obtain ⟨-, hrat⟩ := combD_gasZ_eleven v hv (insert y R)
    have h := hrat y (Finset.mem_insert_self y R)
    rw [Finset.erase_insert hy] at h
    rw [div_sub_one hne, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
    exact h

/-- `-log (1 - d) ≤ 81/1000` for the manuscript's `d = 14641/189000`. -/
theorem combD_log_one_sub_d : -(81 / 1000 : ℝ) ≤ Real.log (1 - 14641 / 189000) := by
  rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg]
  have he := Real.quadratic_le_exp_of_nonneg (x := 81 / 1000) (by norm_num)
  calc (Real.exp (81 / 1000))⁻¹ ≤ (1 + 81 / 1000 + (81 / 1000) ^ 2 / 2)⁻¹ :=
        inv_anti₀ (by norm_num) he
    _ ≤ 1 - 14641 / 189000 := by norm_num

/-- The principal logarithm of a vertex-deletion ratio is bounded by `81/1000`. -/
theorem combD_norm_log_ratio_le (v : Fin 3 → ℂ) (hv : ∀ d, ‖v d‖ ≤ 11 / 100)
    (R : Finset Site) (y : Site) :
    ‖Complex.log (gasZ v (insert y R) / gasZ v R)‖ ≤ 81 / 1000 := by
  have h := combD_ratio_le v hv R y
  set r := gasZ v (insert y R) / gasZ v R
  have h1 := ottPolymer_norm_log_one_add_le (u := r - 1) (by linarith)
  rw [add_sub_cancel] at h1
  have h2 : Real.log (1 - 14641 / 189000) ≤ Real.log (1 - ‖r - 1‖) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith [combD_log_one_sub_d]

/-- The ratio `Z_{R ∪ {y}} / Z_R` lies in the slit plane. -/
theorem combD_ratio_mem_slitPlane (v : Fin 3 → ℂ) (hv : ∀ d, ‖v d‖ ≤ 11 / 100)
    (R : Finset Site) (y : Site) : gasZ v (insert y R) / gasZ v R ∈ Complex.slitPlane := by
  have h := Complex.mem_slitPlane_of_norm_lt_one
    ((combD_ratio_le v hv R y).trans_lt (by norm_num))
  rwa [add_sub_cancel] at h

/-- The telescoped logarithm `Σ_i Log (Z({y_i, …, y_n}) / Z({y_{i+1}, …, y_n}))` of the gas
partition function along the list `[y_1, …, y_n]`. -/
noncomputable def combD_logChain (v : Fin 3 → ℂ) : List Site → ℂ
  | [] => 0
  | y :: l => Complex.log (gasZ v (insert y l.toFinset) / gasZ v l.toFinset) +
      combD_logChain v l

/-- The telescoped logarithm is a logarithm of the partition function. -/
theorem combD_exp_logChain (v : Fin 3 → ℂ) (hv : ∀ d, ‖v d‖ ≤ 11 / 100) (l : List Site) :
    Complex.exp (combD_logChain v l) = gasZ v l.toFinset := by
  induction l with
  | nil => simp [combD_logChain, gasZ_empty]
  | cons y l ih =>
    have hden := (combD_gasZ_eleven v hv l.toFinset).1
    have hnum := (combD_gasZ_eleven v hv (insert y l.toFinset)).1
    rw [combD_logChain, Complex.exp_add, Complex.exp_log (div_ne_zero hnum hden), ih,
      div_mul_cancel₀ _ hden, List.toFinset_cons]

/-- The telescoped logarithm is bounded by `81/1000` per site. -/
theorem combD_norm_logChain_le (v : Fin 3 → ℂ) (hv : ∀ d, ‖v d‖ ≤ 11 / 100) (l : List Site) :
    ‖combD_logChain v l‖ ≤ 81 / 1000 * l.length := by
  induction l with
  | nil => simp [combD_logChain]
  | cons y l ih =>
    calc ‖combD_logChain v (y :: l)‖
        ≤ ‖Complex.log (gasZ v (insert y l.toFinset) / gasZ v l.toFinset)‖ +
            ‖combD_logChain v l‖ := norm_add_le _ _
      _ ≤ 81 / 1000 + 81 / 1000 * l.length :=
          add_le_add (combD_norm_log_ratio_le v hv _ _) ih
      _ = 81 / 1000 * (y :: l).length := by
          rw [List.length_cons, Nat.cast_succ]
          ring

/-- At zero activity the telescoped logarithm vanishes. -/
theorem combD_logChain_zero (l : List Site) : combD_logChain (fun _ ↦ (0 : ℂ)) l = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [combD_logChain, combD_gasZ_zero, ih]

/-- The gas partition function is continuous in the bond weights along a continuous path. -/
theorem combD_continuous_gasZ {v : ℝ → Fin 3 → ℂ} (hv : Continuous v) (Λ : Finset Site) :
    Continuous fun s ↦ gasZ (v s) Λ := by
  unfold gasZ bondWeight
  fun_prop

/-- Along the segment `s ↦ s x`, `s ∈ [0, 1]`, the telescoped logarithm is continuous. -/
theorem combD_continuousOn_logChain (x : Fin 3 → ℂ) (hx : ∀ d, ‖x d‖ ≤ 11 / 100)
    (l : List Site) :
    ContinuousOn (fun s : ℝ ↦ combD_logChain (fun i ↦ (s : ℂ) * x i) l) (Set.Icc 0 1) := by
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ d, ‖(s : ℂ) * x d‖ ≤ 11 / 100 := by
    intro s hs d
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖x d‖ ≤ 1 * (11 / 100) :=
          mul_le_mul hs.2 (hx d) (norm_nonneg _) zero_le_one
      _ = 11 / 100 := one_mul _
  have hpath : Continuous fun s : ℝ ↦ fun i ↦ (s : ℂ) * x i := by fun_prop
  induction l with
  | nil => exact continuousOn_const
  | cons y l ih =>
    simp only [combD_logChain]
    refine ContinuousOn.add ?_ ih
    refine ContinuousOn.clog ?_ fun s hs ↦ combD_ratio_mem_slitPlane _ (hseg s hs) _ _
    exact ((combD_continuous_gasZ hpath _).continuousOn).div
      (combD_continuous_gasZ hpath _).continuousOn
      fun s hs ↦ (combD_gasZ_eleven _ (hseg s hs) _).1

/-! ### Identification of the two logarithms -/

/-- **Zero-freeness and logarithm bound (Lemma `aniso:analytic`).** For `|x_a| ≤ 11/100` the
even-subgraph polynomial of `Λ` does not vanish, and the sum of the formal series
`log Z_Λ^{HT}` at `x` is a logarithm of it of modulus at most `(81/1000) |Λ|`. -/
theorem combD_zeroFree_logBound (Λ : Finset Site) (x : Fin 3 → ℂ)
    (hx : ∀ a, ‖x a‖ ≤ 11 / 100) :
    MvPolynomial.aeval x (htPolynomial Λ) ≠ 0 ∧
      ∃ L : ℂ, HasSum (fun m : Fin 3 →₀ ℕ ↦
          ((MvPowerSeries.coeff m (htLog Λ) : ℚ) : ℂ) * ∏ i, x i ^ m i) L ∧
        Complex.exp L = MvPolynomial.aeval x (htPolynomial Λ) ∧
        ‖L‖ ≤ 81 / 1000 * Λ.card := by
  have hne : MvPolynomial.aeval x (htPolynomial Λ) ≠ 0 := by
    rw [combD_aeval_htPolynomial]
    exact (combD_gasZ_eleven x hx Λ).1
  obtain ⟨hsn, hsum, hexp⟩ := combD_htLog_summary Λ x hx
  refine ⟨hne, _, hsum, hexp, ?_⟩
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ d, ‖(s : ℂ) * x d‖ ≤ 11 / 100 := by
    intro s hs d
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖x d‖ ≤ 1 * (11 / 100) :=
          mul_le_mul hs.2 (hx d) (norm_nonneg _) zero_le_one
      _ = 11 / 100 := one_mul _
  set A : ℝ → ℂ := fun s ↦ ∑' n : Fin 3 →₀ ℕ,
    ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) * ∏ i, ((s : ℂ) * x i) ^ n i with hA
  set B : ℝ → ℂ := fun s ↦ combD_logChain (fun i ↦ (s : ℂ) * x i) Λ.toList with hB
  have hAc : ContinuousOn A (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun s : ℝ ↦
      ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) * ∏ i, ((s : ℂ) * x i) ^ n i).continuousOn)
      hsn fun n s hs ↦ ?_
    rw [norm_mul, norm_mul, norm_prod, norm_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ ?_) (norm_nonneg _)
    rw [norm_pow, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact pow_le_pow_left₀ (mul_nonneg hs.1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) hs.2) _
  have hBc : ContinuousOn B (Set.Icc 0 1) := combD_continuousOn_logChain x hx Λ.toList
  have hexpA : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp (A s) = gasZ (fun i ↦ (s : ℂ) * x i) Λ := fun s hs ↦ by
    rw [hA, (combD_htLog_summary Λ _ (hseg s hs)).2.2, combD_aeval_htPolynomial]
  have hexpB : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp (B s) = gasZ (fun i ↦ (s : ℂ) * x i) Λ := fun s hs ↦ by
    rw [hB, combD_exp_logChain _ (hseg s hs), Finset.toList_toFinset]
  have h0 : A 0 = B 0 := by
    have hz : (fun i ↦ ((0 : ℝ) : ℂ) * x i) = fun _ ↦ (0 : ℂ) := by
      funext i
      simp
    rw [hA, hB]
    simp only
    rw [hz, combD_logChain_zero, tsum_eq_single 0 fun n hn ↦ ?_]
    · simp [combD_coeff_zero_htLog]
    · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
        by_contra h
        push Not at h
        exact hn (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  have heq := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hAc hBc
    (fun s hs ↦ Subtype.ext (by simp only [Function.comp_apply]; rw [hexpA s hs, hexpB s hs]))
    (Set.left_mem_Icc.2 zero_le_one) h0
  have h1 := heq (Set.right_mem_Icc.2 zero_le_one)
  have hA1 : A 1 = ∑' n : Fin 3 →₀ ℕ,
      ((MvPowerSeries.coeff n (htLog Λ) : ℚ) : ℂ) * ∏ i, x i ^ n i := by
    simp [hA]
  rw [← hA1, h1, hB]
  have hb := combD_norm_logChain_le _ (hseg 1 (Set.right_mem_Icc.2 zero_le_one)) Λ.toList
  rwa [Finset.length_toList] at hb

end Ising3D
