import Ising.Shared.Pressure.LeeYang.LeeYangCircle

/-!
# Lee–Yang bound on the coefficients of `log Ξ_Λ`

Since `Ξ_Λ` is monic of degree `|Λ|` with constant term `1` and all its roots have modulus at
least `1`, the coefficient of `zⁿ` in `log Ξ_Λ(z)` is `-(1/n) Σ_j ζ_j^{-n}`, of modulus at most
`|Λ| / n`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The lattice-gas polynomial has constant coefficient `1` (only `S = ∅` contributes). -/
theorem latticeGasPoly_coeff_zero (Λ : Finset Site) (K : ℝ) :
    (latticeGasPoly Λ K).coeff 0 = 1 := by
  classical
  rw [latticeGasPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    refine Polynomial.coeff_monomial_of_ne _ fun h ↦ hS ?_
    exact Finset.card_eq_zero.mp h.symm
  · exact fun h ↦ absurd (Finset.empty_mem_powerset Λ) h

/-- The lattice-gas polynomial has degree at most `|Λ|`. -/
theorem natDegree_latticeGasPoly_le (Λ : Finset Site) (K : ℝ) :
    (latticeGasPoly Λ K).natDegree ≤ Λ.card := by
  rw [latticeGasPoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S hS ↦ ?_
  exact (Polynomial.natDegree_monomial_le _).trans
    (Finset.card_le_card (Finset.mem_powerset.mp hS))

/-- The constant coefficient of `log Ξ_Λ` vanishes. -/
theorem gasLogCoeff_zero (Λ : Finset Site) (K : ℝ) : gasLogCoeff Λ K 0 = 0 := by
  have h : PowerSeries.constantCoeff ((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      latticeGasPoly_coeff_zero]
  rw [gasLogCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.logOf_eq]
  exact PowerSeries.constantCoeff_logOf h

/-- Logarithmic derivative of the formal logarithm: `(log f)' · f = f'`. -/
theorem derivative_logOf_mul_self (f : ℂ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    d⁄dX (PowerSeries.logOf f) * f = d⁄dX f := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have h1 := congrArg (PowerSeries.subst (f - 1))
    (PowerSeries.derivative_log_mul_one_add_X (A := ℂ))
  rw [← PowerSeries.coe_substAlgHom hs, map_mul, map_add, map_one,
    PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs, add_sub_cancel] at h1
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hs, mul_assoc, mul_comm (d⁄dX _),
    ← mul_assoc, h1]
  simp

/-- The formal logarithm turns products into sums (over `ℂ`). -/
theorem logOf_mul_complex (f g : ℂ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f * g) = PowerSeries.logOf f + PowerSeries.logOf g := by
  have hfg : PowerSeries.constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hne : f * g ≠ 0 := fun h ↦ by simp [h] at hfg
  apply PowerSeries.derivative.ext
  · apply mul_right_cancel₀ hne
    rw [derivative_logOf_mul_self _ hfg, map_add, add_mul, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, ← derivative_logOf_mul_self f hf, ← derivative_logOf_mul_self g hg]
    ring
  · rw [map_add, PowerSeries.constantCoeff_logOf hfg, PowerSeries.constantCoeff_logOf hf,
      PowerSeries.constantCoeff_logOf hg, add_zero]

/-- `log (1 - c X) = - Σ_{n ≥ 1} cⁿ Xⁿ / n`. -/
theorem coeff_logOf_one_sub_C_mul_X (c : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.logOf (1 - PowerSeries.C c * PowerSeries.X)) =
      -c ^ n / n := by
  have h : (1 - PowerSeries.C c * PowerSeries.X : ℂ⟦X⟧) - 1 = (-c) • PowerSeries.X := by
    rw [PowerSeries.smul_eq_C_mul, map_neg]
    ring
  rw [PowerSeries.logOf_eq, h, ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale,
    PowerSeries.coeff_log, ite_eq_right (by omega)]
  have h2 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  push_cast
  rw [neg_pow c n, pow_succ]
  linear_combination (-c ^ n / n) * h2

/-- Coefficients of the logarithm of `Π_c (1 - c X)`: power sums of the `c`'s. -/
theorem coeff_logOf_multiset_prod (s : Multiset ℂ) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.logOf
      (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod) =
        -(s.map fun c ↦ c ^ n).sum / n := by
  have h1 : ∀ c : ℂ, PowerSeries.constantCoeff (1 - PowerSeries.C c * PowerSeries.X) = 1 :=
    fun c ↦ by simp
  induction s using Multiset.induction_on with
  | empty =>
    have h := logOf_mul_complex 1 1 (map_one _) (map_one _)
    rw [mul_one, left_eq_add] at h
    simp [h]
  | cons a s ih =>
    have hs : PowerSeries.constantCoeff
        (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod = 1 := by
      rw [map_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_one fun x hx ↦ by
        obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hx
        exact h1 c
    rw [Multiset.map_cons, Multiset.prod_cons, logOf_mul_complex _ _ (h1 a) hs, map_add, ih,
      coeff_logOf_one_sub_C_mul_X a n hn, Multiset.map_cons, Multiset.sum_cons]
    ring

/-- Over `ℂ`, `Ξ_Λ = Π_j (1 - c_j X)` with at most `|Λ|` factors and all `|c_j| ≤ 1`
(`c_j = ζ_j⁻¹` for the roots `ζ_j`, which lie outside the open unit disc by Lee–Yang). -/
theorem exists_multiset_latticeGasPoly_eq_prod (Λ : Finset Site) (K : ℝ) (hK : 0 ≤ K) :
    ∃ s : Multiset ℂ, Multiset.card s ≤ Λ.card ∧ (∀ c ∈ s, ‖c‖ ≤ 1) ∧
      (((latticeGasPoly Λ K).map (algebraMap ℝ ℂ) : ℂ[X]) : ℂ⟦X⟧) =
        (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod := by
  set Q : ℂ[X] := (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) with hQ
  have hroots : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hQ0 : Q.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.coeff_map,
      latticeGasPoly_coeff_zero, map_one]
  have hζ : ∀ ζ ∈ Q.roots, 1 ≤ ‖ζ‖ := by
    intro ζ hζ
    by_contra h
    apply latticeGasPoly_aeval_ne_zero Λ K hK ζ (not_le.mp h)
    have h1 := (Polynomial.mem_roots'.mp hζ).2
    rwa [Polynomial.IsRoot, hQ, Polynomial.eval_map_algebraMap] at h1
  have hfac : ∀ ζ ∈ Q.roots, (Polynomial.X - Polynomial.C ζ : ℂ[X]) =
      Polynomial.C (-ζ) * (1 - Polynomial.C ζ⁻¹ * Polynomial.X) := by
    intro ζ hζ'
    have hne : ζ ≠ 0 := fun h ↦ by
      have := hζ ζ hζ'
      rw [h, norm_zero] at this
      exact absurd this (by norm_num)
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hne]
    simp only [map_neg, map_one]
    ring
  set R : ℂ[X] := (Q.roots.map fun ζ ↦ 1 - Polynomial.C ζ⁻¹ * Polynomial.X).prod with hR
  have hR0 : R.eval 0 = 1 := by
    rw [hR, Polynomial.eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun x hx ↦ by
      obtain ⟨ζ, -, rfl⟩ := Multiset.mem_map.mp hx
      simp
  have hQR : Q = Polynomial.C (Q.leadingCoeff * (Q.roots.map fun ζ ↦ -ζ).prod) * R := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots]
    rw [Multiset.map_congr rfl hfac, Multiset.prod_map_mul, Polynomial.C_mul, mul_assoc,
      map_multiset_prod, Multiset.map_map]
    rfl
  have ha : Q.leadingCoeff * (Q.roots.map fun ζ ↦ -ζ).prod = 1 := by
    have h := congrArg (Polynomial.eval 0) hQR
    rwa [hQ0, Polynomial.eval_mul, Polynomial.eval_C, hR0, mul_one, eq_comm] at h
  rw [ha, Polynomial.C_1, one_mul] at hQR
  refine ⟨Q.roots.map fun ζ ↦ ζ⁻¹, ?_, ?_, ?_⟩
  · rw [Multiset.card_map, hroots]
    exact Polynomial.natDegree_map_le.trans (natDegree_latticeGasPoly_le Λ K)
  · intro c hc
    obtain ⟨ζ, hζ', rfl⟩ := Multiset.mem_map.mp hc
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hζ ζ hζ')
  · have hQR' : (Q : ℂ⟦X⟧) = (R : ℂ⟦X⟧) := congrArg _ hQR
    rw [hQR', hR, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun ζ _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

/-- Lee–Yang coefficient bound. -/
theorem abs_gasLogCoeff_le (Λ : Finset Site) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    |gasLogCoeff Λ K n| ≤ (Λ.card : ℝ) / n := by
  obtain ⟨s, hcard, hnorm, hprod⟩ := exists_multiset_latticeGasPoly_eq_prod Λ K hK
  have hP1 : PowerSeries.HasSubst (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1) := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, latticeGasPoly_coeff_zero, sub_self]
  have hc : PowerSeries.map (algebraMap ℝ ℂ) (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1) =
      (((latticeGasPoly Λ K).map (algebraMap ℝ ℂ) : ℂ[X]) : ℂ⟦X⟧) - 1 := by
    ext m
    simp [Polynomial.coeff_coe, PowerSeries.coeff_map, PowerSeries.coeff_one]
  have hmap : ((gasLogCoeff Λ K n : ℝ) : ℂ) = -(s.map fun c ↦ c ^ n).sum / n := by
    have h1 : PowerSeries.map (algebraMap ℝ ℂ) ((PowerSeries.log ℝ).subst
        (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1)) = (PowerSeries.log ℂ).subst
          (PowerSeries.map (algebraMap ℝ ℂ) (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1)) := by
      rw [← PowerSeries.map_log (algebraMap ℝ ℂ)]
      exact PowerSeries.map_subst hP1 _
    have h2 := congrArg (PowerSeries.coeff n) h1
    rw [PowerSeries.coeff_map, hc] at h2
    rw [← coeff_logOf_multiset_prod s n hn, ← hprod, PowerSeries.logOf_eq, ← h2]
    rfl
  have hsum : ‖(s.map fun c ↦ c ^ n).sum‖ ≤ Multiset.card s := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ 1 fun x hx ↦ ?_).trans (by simp)
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hx
    simpa [norm_pow] using pow_le_one₀ (norm_nonneg c) (hnorm c hc)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hmap, norm_div, norm_neg, Complex.norm_natCast]
  gcongr
  exact hsum.trans (by exact_mod_cast hcard)

end Ising3D
