import Ising.PaperII.Pressure.TreeExpansion.Edge
import Ising.PaperII.Pressure.TreeExpansion.Height
import Ising.PaperII.Arithmetic.Reconstruction.Trace
import Ising.PaperII.Pressure.Truncation.Append
import Ising.PaperII.Supplements.Sections.ClausesA

set_option autoImplicit false

/-!
# Paper II, appendix B: steps of the divisibility, digit and root-of-unity arguments

Short assertions of the running text and steps of proofs. Statements and proofs by the independent
auditor of 2026-12-16, who compared every sentence of the appendices with the library. Each
docstring names the passage.
-/

namespace Ising3D

open Filter Topology Polynomial

/-- (Appendix B, l.92-98) (eq:Ulogdiv), general form: "The orders of vanishing add in each product
in the formal logarithm": for `U = 1 + Σ_{j ≥ 1} U_j s^j` over a `ℚ`-algebra, `[s^n] log U =
Σ_{r=1}^n ((-1)^{r+1}/r) Σ_{j_1+…+j_r=n, j_i ≥ 1} U_{j_1} ⋯ U_{j_r}`, and if `d^j ∣ U_j` for all
`j`, then `d^n ∣ [s^n] log U`. -/
theorem p2X_log_composition {A : Type*} [CommRing A] [Algebra ℚ A] (U : PowerSeries A)
    (h0 : PowerSeries.constantCoeff U = 1) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.logOf U) = ∑ r ∈ Finset.Icc 1 n,
      ((-1 : ℚ) ^ (r + 1) / r) • ∑ l ∈ (Finset.finsuppAntidiag (Finset.range r) n).filter
        (fun l ↦ ∀ i ∈ Finset.range r, 1 ≤ l i),
        ∏ i ∈ Finset.range r, PowerSeries.coeff (l i) U ∧
    ∀ d : A, (∀ j, d ^ j ∣ PowerSeries.coeff j U) →
      d ^ n ∣ PowerSeries.coeff n (PowerSeries.logOf U) := by
  have hc : PowerSeries.constantCoeff (U - 1) = 0 := by rw [map_sub, h0, map_one, sub_self]
  have hs : PowerSeries.HasSubst (U - 1) := PowerSeries.HasSubst.of_constantCoeff_zero' hc
  have hpow : ∀ r : ℕ, PowerSeries.coeff n ((U - 1) ^ r) =
      ∑ l ∈ (Finset.finsuppAntidiag (Finset.range r) n).filter
        (fun l ↦ ∀ i ∈ Finset.range r, 1 ≤ l i),
        ∏ i ∈ Finset.range r, PowerSeries.coeff (l i) U := by
    intro r
    rw [PowerSeries.coeff_pow, ← Finset.sum_filter_add_sum_filter_not _
      (fun l : ℕ →₀ ℕ ↦ ∀ i ∈ Finset.range r, 1 ≤ l i)]
    rw [Finset.sum_eq_zero (s := Finset.filter (fun l : ℕ →₀ ℕ ↦
      ¬∀ i ∈ Finset.range r, 1 ≤ l i) _), add_zero]
    · refine Finset.sum_congr rfl fun l hl ↦ Finset.prod_congr rfl fun i hi ↦ ?_
      have h1 := (Finset.mem_filter.1 hl).2 i hi
      rw [map_sub, PowerSeries.coeff_one]
      simp [show l i ≠ 0 by omega]
    · intro l hl
      have h1 := (Finset.mem_filter.1 hl).2
      push Not at h1
      obtain ⟨i, hi, h2⟩ := h1
      refine Finset.prod_eq_zero hi ?_
      rw [show l i = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
  have hbig : ∀ r : ℕ, n < r → PowerSeries.coeff n ((U - 1) ^ r) = 0 := by
    intro r hr
    exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hr)
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero r hc))
  have hsum : PowerSeries.coeff n (PowerSeries.logOf U) = ∑ r ∈ Finset.Icc 1 n,
      ((-1 : ℚ) ^ (r + 1) / r) • PowerSeries.coeff n ((U - 1) ^ r) := by
    rw [PowerSeries.logOf_eq, PowerSeries.coeff_subst' hs, finsum_eq_sum_of_support_subset
      (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : r ≠ 0 := by have := (Finset.mem_Icc.1 hr).1; omega
      rw [PowerSeries.coeff_log, ite_eq_right hr1, algebraMap_smul]
    · intro r hr
      rw [Function.mem_support] at hr
      rw [Finset.coe_Icc, Set.mem_Icc]
      by_contra h
      apply hr
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [PowerSeries.coeff_log]
        simp
      · rw [hbig r (by omega), smul_zero]
  refine ⟨by rw [hsum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hpow], fun d hd ↦ ?_⟩
  rw [hsum]
  refine Finset.dvd_sum fun r _ ↦ ?_
  rw [hpow]
  refine Dvd.dvd.trans ?_ (b := ∑ l ∈ (Finset.finsuppAntidiag (Finset.range r) n).filter
        (fun l ↦ ∀ i ∈ Finset.range r, 1 ≤ l i),
        ∏ i ∈ Finset.range r, PowerSeries.coeff (l i) U) ?_
  · refine Finset.dvd_sum fun l hl ↦ ?_
    have h1 : ∑ i ∈ Finset.range r, l i = n :=
      (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 hl).1).1
    rw [← h1, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hd _
  · rw [Algebra.smul_def]
    exact Dvd.intro_left _ rfl

/-- (Appendix B, l.79-91) (eq:PJ), (eq:Udiv): "Since `(p - 1/2)² = 1/4 - s`", "only sets with at
least `j` edges contribute to `[s^j] U_V`, and at `p = 0` all the `D_e` vanish. Consequently
`U_V(p, v) = 1 + Σ_{j ≥ 1} U_{V,j}(v) s^j` with `U_{V,j}(v) ∈ (v - 1)^j ℚ[v]`", and (eq:Ulogdiv)
`[s^n] log U_V ∈ (v - 1)^n ℚ[v]`. The coefficients are found in `ℤ[v]`. -/
theorem p2X_U_expansion (L : ℕ) [NeZero L] :
    (∀ p : ℚ, (p - 1 / 2) ^ 2 = 1 / 4 - p * (1 - p)) ∧
    (∀ J : Finset (InfraSite L × Fin 3),
      (∀ b, p2K_dis (fun b : InfraSite L × Fin 3 ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) b ∅ = 0) ∧
      (p2K_PJ (fun b : InfraSite L × Fin 3 ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) J).eval 0 =
        if J = ∅ then 1 else 0) ∧
    ∃ U : ℕ → ℤ[X], U 0 = 1 ∧ (∀ j, (X - 1) ^ j ∣ U j) ∧ (∀ j, 3 * L ^ 3 < j → U j = 0) ∧
      (∀ {F : Type*} [Field F] (t v : F), 1 + t ≠ 0 →
        (p2E_QF L (v ^ 2)).eval t / (1 + t) ^ (L ^ 3) =
          ∑ j ∈ Finset.range (3 * L ^ 3 + 1), aeval v (U j) * (t / (1 + t) ^ 2) ^ j) ∧
      ∀ n, (X - 1 : ℚ[X]) ^ n ∣ PowerSeries.coeff n (PowerSeries.logOf
        (PowerSeries.mk fun j ↦ (U j).map (Int.castRingHom ℚ))) := by
  classical
  set src : InfraSite L × Fin 3 → InfraSite L := fun b ↦ b.1 with hsrc
  set tgt : InfraSite L × Fin 3 → InfraSite L := fun b ↦ b.1 + infraUnit L b.2 with htgt
  have hD0 : ∀ b, p2K_dis src tgt b ∅ = 0 := fun b ↦ by simp [p2K_dis]
  have hP0 : ∀ J : Finset (InfraSite L × Fin 3),
      (p2K_PJ src tgt J).eval 0 = if J = ∅ then 1 else 0 := by
    intro J
    have h := p2K_PJ_aeval src tgt J (0 : ℤ)
    rw [show (p2K_PJ src tgt J).eval 0 = aeval (0 : ℤ) (p2K_PJ src tgt J) from by
      rw [aeval_def, eval₂_eq_eval_map]; simp, h, p2K_expect, Finset.sum_eq_single ∅]
    · rcases J.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · simp
      · rw [ite_eq_right (Finset.ne_empty_of_mem hb), Finset.prod_eq_zero hb (by simp [hD0]),
          mul_zero]
    · intro S _ hS
      rw [zero_pow (Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS)), zero_mul, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hR : ∀ J : Finset (InfraSite L × Fin 3), ∃ R : ℤ[X], R.natDegree ≤ J.card ∧
      p2K_PJ src tgt J = R.comp (X * (1 - X)) := fun J ↦ (p2K_PJ_s src tgt J).2.2.2
  choose R hRd hRe using hR
  have hR0 : ∀ J, (R J).coeff 0 = if J = ∅ then 1 else 0 := by
    intro J
    rw [← hP0 J, hRe J, eval_comp, coeff_zero_eq_eval_zero]
    simp
  have hcard : ∀ J : Finset (InfraSite L × Fin 3), J.card ≤ 3 * L ^ 3 := by
    intro J
    have h := J.card_le_univ
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
    omega
  set U : ℕ → ℤ[X] := fun j ↦ ∑ J, (X - 1) ^ J.card * C ((R J).coeff j) with hU
  have hU0 : U 0 = 1 := by
    simp only [hU, hR0]
    rw [Finset.sum_eq_single ∅] <;> simp +contextual
  have hdvd : ∀ j, (X - 1) ^ j ∣ U j := by
    refine fun j ↦ Finset.dvd_sum fun J _ ↦ ?_
    by_cases h : j ≤ J.card
    · exact (pow_dvd_pow _ h).mul_right _
    · rw [coeff_eq_zero_of_natDegree_lt ((hRd J).trans_lt (not_le.1 h))]
      simp
  refine ⟨fun p ↦ by ring, fun J ↦ ⟨hD0, hP0 J⟩, U, hU0, hdvd, fun j hj ↦ ?_, ?_, fun n ↦ ?_⟩
  · refine Finset.sum_eq_zero fun J _ ↦ ?_
    rw [coeff_eq_zero_of_natDegree_lt (((hRd J).trans (hcard J)).trans_lt hj)]
    simp
  · intro F _ t v ht
    rw [(p2K_edgeexpand L t v ht).1, (p2K_edgeexpand L t v ht).2]
    simp only [hU, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have h1 : aeval (t / (1 + t)) (p2K_PJ src tgt J) = aeval (t / (1 + t) ^ 2) (R J) := by
      rw [hRe J, aeval_comp]
      congr 1
      rw [← (p2K_bernoulli_weight t ht).1]
      simp
    rw [h1, aeval_eq_sum_range' (lt_of_le_of_lt ((hRd J).trans (hcard J)) (Nat.lt_succ_self _)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, map_sub, aeval_X, map_one, eq_intCast, map_intCast,
      zsmul_eq_mul]
    ring
  · refine (p2X_log_composition _ ?_ n).2 _ fun j ↦ ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hU0,
        Polynomial.map_one]
    · rw [PowerSeries.coeff_mk]
      have h := Polynomial.map_dvd (Int.castRingHom ℚ) (hdvd j)
      simpa using h

/-- (Appendix B, l.106-109) "Since `v² - 1 = (v - 1)(v + 1)` and `v + 1` is a unit at `v = 1`, we
have `ord_{y=1} C_n(y) = ord_{v=1} C_n(v²) ≥ n`." -/
theorem p2X_vanishing_order : (∀ P : ℚ[X], P ≠ 0 →
      (P.comp (X ^ 2)).rootMultiplicity 1 = P.rootMultiplicity 1) ∧
    ∀ n : ℕ, 1 ≤ n → (exAE_C n).map (Int.castRingHom ℚ) ≠ 0 ∧
      n ≤ ((exAE_C n).map (Int.castRingHom ℚ)).rootMultiplicity 1 ∧
      (((exAE_C n).map (Int.castRingHom ℚ)).comp (X ^ 2)).rootMultiplicity 1 =
        ((exAE_C n).map (Int.castRingHom ℚ)).rootMultiplicity 1 := by
  have key : ∀ P : ℚ[X], P ≠ 0 →
      (P.comp (X ^ 2)).rootMultiplicity 1 = P.rootMultiplicity 1 := by
    intro P hP
    obtain ⟨g, hg, hg1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 1
    set k := P.rootMultiplicity 1
    have hge : g.eval 1 ≠ 0 := fun h ↦ hg1 (dvd_iff_isRoot.2 h)
    set q : ℚ[X] := (X + 1) ^ k * g.comp (X ^ 2) with hq
    have hqe : q.eval 1 ≠ 0 := by
      rw [hq, eval_mul, eval_pow, eval_comp]
      simp only [eval_add, eval_X, eval_one, eval_pow, one_pow]
      exact mul_ne_zero (by norm_num) hge
    have h2 : P.comp (X ^ 2) = (X - C 1) ^ k * q := by
      conv_lhs => rw [hg]
      rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, hq, ← mul_assoc, ← mul_pow]
      congr 2
      rw [C_1]
      ring
    have hq0 : q ≠ 0 := fun h ↦ hqe (by rw [h, eval_zero])
    have hne : (X - C (1 : ℚ)) ^ k * q ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hq0
    rw [h2, rootMultiplicity_mul hne, rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero hqe, add_zero]
  refine ⟨key, fun n hn ↦ ?_⟩
  obtain ⟨h1, -⟩ := exAI_Bpoly n hn
  have h1' : exAE_C n = (1 - X) ^ n * exAE_B n := by
    rw [← exAI_Dtransform.2.2.1 n hn]; exact h1
  have hC0 : (exAE_C n).map (Int.castRingHom ℚ) ≠ 0 := by
    intro h
    have h2 := congrArg (Polynomial.eval 0) h
    rw [h1', eval_map, eval₂_mul, eval₂_pow] at h2
    have h3 := (p2F_B_eval_zero n hn).1
    have h4 : eval₂ (Int.castRingHom ℚ) 0 (exAE_B n) = (((exAE_B n).eval 0 : ℤ) : ℚ) := by
      rw [show (0 : ℚ) = Int.castRingHom ℚ 0 by simp, eval₂_at_apply]; rfl
    rw [h4] at h2
    simp only [eval₂_sub, eval₂_one, eval₂_X, sub_zero, one_pow, one_mul, eval_zero] at h2
    have h5 : (exAE_B n).eval 0 = 0 := by exact_mod_cast h2
    rw [h5, mul_zero] at h3
    exact (Nat.centralBinom_pos n).ne' (by exact_mod_cast h3.symm)
  refine ⟨hC0, ?_, key _ hC0⟩
  rw [le_rootMultiplicity_iff hC0]
  have h2 := Polynomial.map_dvd (Int.castRingHom ℚ) (Dvd.intro _ h1'.symm)
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X] at h2
  refine Dvd.dvd.trans ?_ h2
  rw [C_1, ← neg_sub X (1 : ℚ[X]), neg_pow]
  exact Dvd.intro_left _ rfl

/-- (Appendix B, l.299-301) "The physical endpoint `ξ = ξ₀` need not lie in this neighbourhood": at
low temperature `ξ₀ = (1 - y)/4 > 1/227`; `ξ₀ → 1/4`. -/
theorem p2X_endpoint_outside : Tendsto exAE_d atTop (𝓝 (1 / 4)) ∧ ∀ᶠ K :
    ℝ in atTop, 1 / 227 < exAE_d K := by
  have h : Tendsto exAE_d atTop (𝓝 (1 / 4)) := by
    have h1 := (p2Y_variable_ranges.2.1.const_sub 1).div_const 4
    rw [sub_zero] at h1
    exact h1
  exact ⟨h, h.eventually (lt_mem_nhds (by norm_num))⟩

/-- (Appendix B, l.321-322) "If the coefficients of `B_n` were nonnegative and smaller than `M`,
they would be the digits of `B_n(M)` in base `M`", for any integer polynomial. -/
theorem p2X_digits (P : ℤ[X]) (M : ℤ) (hP : ∀ j, 0 ≤ P.coeff j ∧ P.coeff j < M) (k : ℕ) :
    P.eval M / M ^ k % M = P.coeff k := by
  have hM : 0 < M := lt_of_le_of_lt (hP 0).1 (hP 0).2
  induction k generalizing P with
  | zero =>
    have h := congrArg (Polynomial.eval M) (divX_mul_X_add P)
    rw [eval_add, eval_mul, eval_X, eval_C] at h
    rw [pow_zero, Int.ediv_one, ← h, add_comm, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (hP 0).1 (hP 0).2]
  | succ k ih =>
    have h := congrArg (Polynomial.eval M) (divX_mul_X_add P)
    rw [eval_add, eval_mul, eval_X, eval_C] at h
    have h1 : P.eval M / M = P.divX.eval M := by
      rw [← h, add_comm, Int.add_mul_ediv_right _ _ hM.ne',
        Int.ediv_eq_zero_of_lt (hP 0).1 (hP 0).2,
        zero_add]
    rw [pow_succ', ← Int.ediv_ediv_of_nonneg hM.le, h1, ih P.divX fun j ↦ ?_, coeff_divX]
    rw [coeff_divX]
    exact hP _

/-- (Appendix B, l.391-403) "For `0 ≤ b < R` the definition reads `bal_R(b) = b` for `0 ≤ b < R/2`
and `b - R` for `R/2 ≤ b < R`. In particular, the residue `R_n/2` represents `-R_n/2`. The
strict height bound excludes that residue for the coefficients under consideration." -/
theorem p2X_balanced_residue :
    (∀ R b : ℤ, 0 < R → 0 ≤ b → b < R →
      (2 * b < R → exAA_bal R b = b) ∧ (R ≤ 2 * b → exAA_bal R b = b - R)) ∧
    (∀ R : ℤ, 0 < R → Even R → exAA_bal R (R / 2) = -(R / 2)) ∧
    ∀ n k : ℕ, 1 ≤ n → p2L_b n k ≠ 2 ^ (9 * n) / 2 := by
  have h1 : ∀ R b : ℤ, 0 < R → 0 ≤ b → b < R →
      (2 * b < R → exAA_bal R b = b) ∧ (R ≤ 2 * b → exAA_bal R b = b - R) := by
    refine fun R b hR h0 hb ↦ ⟨fun h ↦ exAA_bal_unique R b b hR rfl (by omega) h, fun h ↦ ?_⟩
    refine exAA_bal_unique R b (b - R) hR ?_ (by omega) (by omega)
    exact (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
  have h2 : ∀ R : ℤ, 0 < R → Even R → exAA_bal R (R / 2) = -(R / 2) := by
    rintro R hR ⟨q, rfl⟩
    rw [(h1 (q + q) ((q + q) / 2) hR (by omega) (by omega)).2 (by omega)]
    omega
  refine ⟨h1, h2, fun n k hn hb ↦ ?_⟩
  have hpos : (0 : ℤ) < 2 ^ (9 * n) := by positivity
  have he : Even ((2 : ℤ) ^ (9 * n)) := (even_two).pow_of_ne_zero (by omega)
  have h3 := p2L_bal_b n hn k
  rw [hb, h2 _ hpos he] at h3
  have h4 : |exAR_arr n k| < 2 ^ (8 * n) := by
    have h := p2K_height n hn k
    have h5 : |(((exAE_B n).coeff k : ℤ) : ℝ)| < 2 ^ (8 * n) := (h.1.trans_le h.2.1).trans h.2.2
    rw [exAR_arr]
    exact_mod_cast h5
  rw [← h3, abs_neg, abs_of_nonneg (by positivity)] at h4
  have h5 : (2 : ℤ) ^ (9 * n) = 2 ^ (8 * n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
  have h6 : (2 : ℤ) ≤ 2 ^ n := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h7 : (0 : ℤ) < 2 ^ (8 * n) := by positivity
  have h8 : 2 * 2 ^ (8 * n) ≤ (2 : ℤ) ^ (9 * n) := by rw [h5]; nlinarith
  omega

/-- (Appendix B, l.605-607) "For every divisor `d > 1` of `R`, the roots `ζ_R^j` of exact order `d`
run once through the primitive `d`th roots. They form the Galois orbit of `ζ_d` over `ℚ`." -/
theorem p2X_exact_order_roots :
    (∀ {K : Type*} [Field K] {R d : ℕ} (_ : 0 < R) (_ : d ∣ R) (_ : 1 < d) {ζ : K},
      IsPrimitiveRoot ζ R →
        Set.BijOn (fun j : ℕ ↦ ζ ^ j) {j | 1 ≤ j ∧ j < R ∧ orderOf (ζ ^ j) = d}
          (primitiveRoots d K)) ∧
    ∀ {d : ℕ} [NeZero d] {L : Type*} [Field L] [Algebra ℚ L] [IsCyclotomicExtension {d} ℚ L]
      {ζ : L}, IsPrimitiveRoot ζ d →
        Set.range (fun σ : L ≃ₐ[ℚ] L ↦ σ ζ) = (primitiveRoots d L : Set L) := by
  refine ⟨?_, ?_⟩
  · intro K _ R d hR hd hd1 ζ hζ
    refine ⟨fun j hj ↦ ?_, fun i hi j hj hij ↦ hζ.pow_inj hi.2.1 hj.2.1 hij, fun μ hμ ↦ ?_⟩
    · rw [Finset.mem_coe, mem_primitiveRoots (by omega)]
      have h := IsPrimitiveRoot.orderOf (ζ ^ j)
      rwa [hj.2.2] at h
    · rw [Finset.mem_coe, mem_primitiveRoots (by omega)] at hμ
      have : NeZero R := ⟨hR.ne'⟩
      obtain ⟨j, hj, hjμ⟩ := hζ.eq_pow_of_pow_eq_one ((hμ.pow_eq_one_iff_dvd R).2 hd)
      refine ⟨j, ⟨?_, hj, by rw [hjμ]; exact hμ.eq_orderOf.symm⟩, hjμ⟩
      by_contra h
      have h0 : j = 0 := by omega
      rw [h0, pow_zero] at hjμ
      rw [← hjμ] at hμ
      exact hd1.ne' (by rw [hμ.eq_orderOf, orderOf_one])
  · intro d _ L _ _ _ ζ hζ
    have : CharZero L := algebraRat.charZero L
    have hd : 0 < d := NeZero.pos d
    have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {d} ℚ L
    ext μ
    rw [Finset.mem_coe, mem_primitiveRoots hd]
    constructor
    · rintro ⟨σ, rfl⟩
      exact hζ.map_of_injective σ.injective
    · intro hμ
      have h : IsConjRoot ℚ ζ μ := by
        have h1 := (cyclotomic_eq_minpoly_rat hζ hd).symm.trans (cyclotomic_eq_minpoly_rat hμ hd)
        rw [isConjRoot_def]
        convert h1 <;> exact Subsingleton.elim _ _
      obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 h.symm
      exact ⟨σ, hσ⟩

/-- (Appendix B, l.639-641) "Among `r - ℓ` for `0 ≤ ℓ < d/2` there is exactly one multiple of `d/2`.
It is congruent to zero modulo `d` if `r mod d` lies in the lower half of the residues and to
`d/2` otherwise." Here `d = 2q`. -/
theorem p2X_one_multiple (q r : ℤ) (hq : 0 < q) :
    (∃! l : ℤ, 0 ≤ l ∧ l < q ∧ q ∣ r - l) ∧
    ∀ l : ℤ, 0 ≤ l → l < q → q ∣ r - l →
      (r % (2 * q) < q → r - l ≡ 0 [ZMOD 2 * q]) ∧ (q ≤ r % (2 * q) → r - l ≡ q [ZMOD 2 * q]) := by
  have huniq : ∀ l : ℤ, 0 ≤ l → l < q → q ∣ r - l → l = r % q := by
    intro l h0 h1 h2
    have h3 : r % q = l % q :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h2)
    rw [h3, Int.emod_eq_of_lt h0 h1]
  refine ⟨⟨r % q, ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq, Int.dvd_self_sub_emod⟩,
    fun l hl ↦ huniq l hl.1 hl.2.1 hl.2.2⟩, fun l h0 h1 h2 ↦ ?_⟩
  rw [huniq l h0 h1 h2]
  have h3 := p2L_emod_mul_two r q hq
  rw [mul_comm q 2] at h3
  have h4 := Int.emod_nonneg r hq.ne'
  have h5 := Int.emod_lt_of_pos r hq
  have h6 := Int.emod_add_mul_ediv r (2 * q)
  rcases Int.emod_two_eq_zero_or_one (r / q) with h7 | h7
  · rw [h7, mul_zero, add_zero] at h3
    refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
    exact Int.modEq_zero_iff_dvd.2 ⟨r / (2 * q), by linarith⟩
  · rw [h7, mul_one] at h3
    refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
    exact (Int.modEq_iff_dvd.2 ⟨-(r / (2 * q)), by linarith⟩)

/-- (Appendix B, l.773-775) "Its factor `δ^{-2}` precludes a uniform estimate as `δ ↓ 0` from the
pressure bound alone": an error function with the same bound `0 ≤ e ≤ ε` (`ε = 1/√N`) can have a
second difference of modulus `2ε/δ²` for every step `δ`, which is unbounded as `δ ↓ 0`. -/
theorem p2X_no_uniform_estimate (ε x : ℝ) (hε : 0 < ε) :
    ∃ e : ℝ → ℝ, (∀ z, 0 ≤ e z ∧ e z ≤ ε) ∧ (∀ δ : ℝ, δ ≠ 0 → |p2F_D e δ x| = 2 * ε / δ ^ 2) ∧
      Tendsto (fun δ ↦ |p2F_D e δ x|) (𝓝[>] 0) atTop := by
  classical
  have h2 : ∀ δ : ℝ, δ ≠ 0 →
      |p2F_D (fun z ↦ if z = x then ε else 0) δ x| = 2 * ε / δ ^ 2 := by
    intro δ hδ
    have hp : (0 : ℝ) < δ ^ 2 := by positivity
    simp only [p2F_D, add_eq_left, sub_eq_self, hδ, ite_false, ite_true]
    rw [show (0 - 2 * ε + 0) / δ ^ 2 = -(2 * ε / δ ^ 2) by ring, abs_neg,
      abs_of_pos (by positivity)]
  refine ⟨fun z ↦ if z = x then ε else 0, fun z ↦ ?_, h2, ?_⟩
  · dsimp only
    split_ifs <;> constructor <;> linarith
  · have h3 : Tendsto (fun δ : ℝ ↦ 2 * ε * (δ⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      (((tendsto_pow_atTop (two_ne_zero)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
        (by positivity))
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [h2 δ (ne_of_gt hδ), inv_pow, div_eq_mul_inv]

end Ising3D
