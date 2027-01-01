import Ising.Shared.HighField.LatticeGas.GasZeroMultiset
import Ising.Shared.HighField.LatticeGas.LatticeGasIdentity
import Ising.Shared.Pressure.BoundarySeries.Bound

/-!
# Boundary series: the zeros of the lattice-gas polynomial

For `K ≥ 0` the lattice-gas polynomial factors as `Ξ_Λ(z) = Π_i (1 - c_i z)` with `|Λ|` points
`c_i` of the unit circle (Lee–Yang). From this factorisation:

* `log Ξ_Λ(1) = Σ_i log ‖1 - c_i‖` and no `c_i` equals `1`;
* the coefficient of `zⁿ` in `log Ξ_Λ` is `-(1/n) Σ_i Re(c_iⁿ)`;
* (radial constraint) `Σ_i (1 - ρ²) / ‖1 - ρ c_i‖² = |Λ| - 2ρ Ξ_Λ'(ρ) / Ξ_Λ(ρ) ≤ |Λ|` for
  `0 < ρ < 1`, because `Ξ_Λ` has nonnegative coefficients;
* (finite-volume boundary series) `|log Ξ_Λ(1) - Σ_{n ≤ N} [zⁿ] log Ξ_Λ| ≤ |Λ| (H_N + log 2) / N`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **Lee–Yang factorisation.** For `K ≥ 0`, `Ξ_Λ = Π_i (1 - c_i X)` over `ℂ` with exactly `|Λ|`
factors and all `c_i` on the unit circle. -/
theorem boundarySeries_exists_roots (Λ : Finset Site) (K : ℝ) (hK : 0 ≤ K) :
    ∃ (v : ℕ) (c : Fin v → ℂ), v = Λ.card ∧ (∀ i, ‖c i‖ = 1) ∧
      (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) =
        ∏ i, (1 - Polynomial.C (c i) * Polynomial.X) := by
  set Q : ℂ[X] := (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) with hQ
  have hpal := reflect_latticeGasPoly Λ K
  have hdeg : (latticeGasPoly Λ K).natDegree = Λ.card := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_latticeGasPoly_le Λ K) ?_
    rw [← hpal, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self,
      latticeGasPoly_coeff_zero]
    exact one_ne_zero
  have hcard : Multiset.card Q.roots = Λ.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ, Polynomial.natDegree_map, hdeg]
  have hQ0 : Q.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.coeff_map,
      latticeGasPoly_coeff_zero, map_one]
  have hroot : ∀ ζ ∈ Q.roots, Polynomial.aeval ζ (latticeGasPoly Λ K) = 0 := fun ζ hζ ↦ by
    have h1 := (Polynomial.mem_roots'.mp hζ).2
    rwa [Polynomial.IsRoot, hQ, Polynomial.eval_map_algebraMap] at h1
  have hne : ∀ ζ ∈ Q.roots, ζ ≠ 0 := fun ζ hζ h ↦ by
    have h1 := (Polynomial.mem_roots'.mp hζ).2
    rw [Polynomial.IsRoot, h, hQ0] at h1
    exact one_ne_zero h1
  have hnorm : ∀ ζ ∈ Q.roots, ‖ζ‖ = 1 := by
    intro ζ hζ
    have h1 : 1 ≤ ‖ζ‖ :=
      not_lt.mp fun h ↦ latticeGasPoly_aeval_ne_zero Λ K hK ζ h (hroot ζ hζ)
    have h2 : Polynomial.aeval ζ⁻¹ (latticeGasPoly Λ K) = 0 := by
      let _ : Invertible ζ := invertibleOfNonzero (hne ζ hζ)
      have h3 := (Polynomial.eval₂_reflect_eq_zero_iff (algebraMap ℝ ℂ) ζ Λ.card
        (latticeGasPoly Λ K) hdeg.le).mpr (by rw [← Polynomial.aeval_def]; exact hroot ζ hζ)
      rwa [hpal, invOf_eq_inv, ← Polynomial.aeval_def] at h3
    have h3 : 1 ≤ ‖ζ⁻¹‖ :=
      not_lt.mp fun h ↦ latticeGasPoly_aeval_ne_zero Λ K hK ζ⁻¹ h h2
    rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr (hne ζ hζ))] at h3
    exact le_antisymm h3 h1
  have hpoly : Q = ((Q.roots.map fun ζ ↦ ζ⁻¹).map
      fun c ↦ (1 - Polynomial.C c * Polynomial.X : ℂ[X])).prod := by
    apply Polynomial.coe_injective
    rw [coe_eq_prod_one_sub_inv_roots Q hQ0, ← Polynomial.coeToPowerSeries.ringHom_apply,
      map_multiset_prod]
    congr 1
    conv_rhs => rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = Q.roots.map fun ζ ↦ ζ⁻¹ :=
    ⟨_, Multiset.coe_toList _⟩
  refine ⟨l.length, fun i ↦ l[i.val], ?_, fun i ↦ ?_, ?_⟩
  · rw [← hcard, ← Multiset.card_map (fun ζ ↦ ζ⁻¹) Q.roots, ← hl, Multiset.coe_card]
  · have hmem : l[i.val] ∈ (l : Multiset ℂ) := by
      rw [Multiset.mem_coe]
      exact List.getElem_mem i.isLt
    rw [hl] at hmem
    obtain ⟨ζ, hζ, h⟩ := Multiset.mem_map.mp hmem
    show ‖l[i.val]‖ = 1
    rw [← h, norm_inv, hnorm ζ hζ, inv_one]
  · rw [hpoly, ← hl, Multiset.map_coe, Multiset.prod_coe]
    exact (Fin.prod_univ_fun_getElem l _).symm

/-- Evaluating the factorisation at a real point: `Ξ_Λ(x) = Π_i (1 - c_i x)`. -/
theorem boundarySeries_eval_eq_prod {Λ : Finset Site} {K : ℝ} {v : ℕ} {c : Fin v → ℂ}
    (hfac : (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) =
      ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) (x : ℝ) :
    (((latticeGasPoly Λ K).eval x : ℝ) : ℂ) = ∏ i, (1 - c i * (x : ℂ)) := by
  have h := congrArg (Polynomial.eval (algebraMap ℝ ℂ x)) hfac
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_prod] at h
  simpa using h

/-- No zero of `Ξ_Λ` sits at `1`: `c_i ≠ 1`, because `Ξ_Λ(1) > 0`. -/
theorem boundarySeries_roots_ne_one {Λ : Finset Site} {K : ℝ} {v : ℕ} {c : Fin v → ℂ}
    (hfac : (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) =
      ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) (i : Fin v) : c i ≠ 1 := by
  intro hi
  have h := boundarySeries_eval_eq_prod hfac 1
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), Complex.ofReal_eq_zero] at h
  exact (eval_latticeGasPoly_pos Λ K 1 zero_le_one).ne' h

/-- `log Ξ_Λ(1) = Σ_i log ‖1 - c_i‖`. -/
theorem boundarySeries_log_eval_one {Λ : Finset Site} {K : ℝ} {v : ℕ} {c : Fin v → ℂ}
    (hfac : (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) =
      ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) :
    Real.log ((latticeGasPoly Λ K).eval 1) = ∑ i, Real.log ‖1 - c i‖ := by
  have h := congrArg norm (boundarySeries_eval_eq_prod hfac 1)
  rw [Complex.norm_real, Real.norm_of_nonneg (eval_latticeGasPoly_pos Λ K 1 zero_le_one).le,
    norm_prod] at h
  rw [h, Real.log_prod fun i _ ↦ ?_]
  · simp
  · simpa [sub_eq_zero] using (boundarySeries_roots_ne_one hfac i).symm

/-- The coefficients of `log Ξ_Λ` are the power sums of the `c_i`:
`[zⁿ] log Ξ_Λ = -(1/n) Σ_i Re(c_iⁿ)` for `n ≥ 1`. -/
theorem boundarySeries_gasLogCoeff_eq {Λ : Finset Site} {K : ℝ} {v : ℕ} {c : Fin v → ℂ}
    (hfac : (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) =
      ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) (n : ℕ) (hn : 1 ≤ n) :
    gasLogCoeff Λ K n = -(∑ i, ((c i) ^ n).re) / n := by
  set Q : ℂ[X] := (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) with hQ
  have hprod : (Q : ℂ⟦X⟧) = ((Finset.univ.val.map c).map
      fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod := by
    rw [hfac, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod,
      Finset.prod_eq_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  have hP1 : PowerSeries.HasSubst (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1) := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, latticeGasPoly_coeff_zero, sub_self]
  have hc : PowerSeries.map (algebraMap ℝ ℂ) (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1) =
      (Q : ℂ⟦X⟧) - 1 := by
    ext m
    simp [hQ, Polynomial.coeff_coe, PowerSeries.coeff_map, PowerSeries.coeff_one]
  have hmap : ((gasLogCoeff Λ K n : ℝ) : ℂ) = -(∑ i, (c i) ^ n) / n := by
    have h1 : PowerSeries.map (algebraMap ℝ ℂ) ((PowerSeries.log ℝ).subst
        (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1)) = (PowerSeries.log ℂ).subst
          (PowerSeries.map (algebraMap ℝ ℂ) (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1)) := by
      rw [← PowerSeries.map_log (algebraMap ℝ ℂ)]
      exact PowerSeries.map_subst hP1 _
    have h2 := congrArg (PowerSeries.coeff n) h1
    rw [PowerSeries.coeff_map, hc] at h2
    have h3 := coeff_logOf_multiset_prod (Finset.univ.val.map c) n hn
    rw [← hprod, PowerSeries.logOf_eq, ← h2, Multiset.map_map] at h3
    rw [Finset.sum_eq_multiset_sum]
    exact h3
  have h := congrArg Complex.re hmap
  rw [Complex.ofReal_re, Complex.div_natCast_re, Complex.neg_re, Complex.re_sum] at h
  exact h

/-- The derivative of `Ξ_Λ` is nonnegative on `[0, ∞)` (nonnegative coefficients). -/
theorem boundarySeries_eval_derivative_nonneg (Λ : Finset Site) (K : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (Polynomial.derivative (latticeGasPoly Λ K)).eval y := by
  rw [latticeGasPoly, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
  positivity

/-- On the unit circle, the Poisson kernel is
`(1 - ρ²) / ‖1 - ρ c‖² = 1 - 2ρ Re(-c / (1 - c ρ))`. -/
theorem boundarySeries_poisson_eq {c : ℂ} (hc : ‖c‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (1 - ρ ^ 2) / ‖1 - (ρ : ℂ) * c‖ ^ 2 = 1 - 2 * ρ * (-c / (1 - c * (ρ : ℂ))).re := by
  have hn : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hc, one_pow]
  have hD : ‖1 - (ρ : ℂ) * c‖ ^ 2 = 1 - 2 * ρ * c.re + ρ ^ 2 := by
    rw [boundarySeries_norm_sq_one_sub_mul hc, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    linear_combination ρ * hn
  have hDpos : 0 < 1 - 2 * ρ * c.re + ρ ^ 2 := by
    have hre : c.re ≤ 1 := by nlinarith [mul_self_nonneg c.im, mul_self_nonneg (c.re - 1)]
    nlinarith [mul_self_nonneg (1 - ρ), mul_nonneg hρ0 (sub_nonneg.2 hre)]
  have hN : Complex.normSq (1 - c * (ρ : ℂ)) = 1 - 2 * ρ * c.re + ρ ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination ρ ^ 2 * hn
  have hre : (-c / (1 - c * (ρ : ℂ))).re = (ρ - c.re) / (1 - 2 * ρ * c.re + ρ ^ 2) := by
    rw [Complex.div_re, hN, ← add_div]
    congr 1
    simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination ρ * hn
  have hD0 := hDpos.ne'
  rw [hD, hre, div_eq_iff hD0]
  have h2 : (ρ - c.re) / (1 - 2 * ρ * c.re + ρ ^ 2) * (1 - 2 * ρ * c.re + ρ ^ 2) = ρ - c.re :=
    div_mul_cancel₀ _ hD0
  linear_combination (2 * ρ) * h2

/-- **Radial constraint.** For `K ≥ 0` and `0 < ρ < 1` the Poisson kernels of the zeros sum to
at most their number: `Σ_i (1 - ρ²) / ‖1 - ρ c_i‖² = v - 2ρ Ξ_Λ'(ρ) / Ξ_Λ(ρ) ≤ v`. -/
theorem boundarySeries_poisson_le {Λ : Finset Site} {K : ℝ} {v : ℕ} {c : Fin v → ℂ}
    (hc : ∀ i, ‖c i‖ = 1)
    (hfac : (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) =
      ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑ i, (1 - ρ ^ 2) / ‖1 - (ρ : ℂ) * c i‖ ^ 2 ≤ (v : ℝ) := by
  set f : Fin v → ℝ → ℂ := fun i x ↦ 1 - c i * (x : ℂ) with hf
  have hfne : ∀ i, f i ρ ≠ 0 := by
    intro i h
    have h1 : c i * (ρ : ℂ) = 1 := (sub_eq_zero.mp h).symm
    have h2 := congrArg norm h1
    rw [norm_mul, hc i, Complex.norm_real, Real.norm_of_nonneg hρ0.le, one_mul, norm_one] at h2
    linarith
  have hfd : ∀ i, HasDerivAt (f i) (-c i) ρ := by
    intro i
    have h1 : HasDerivAt (fun x : ℝ ↦ c i * (x : ℂ)) (c i) ρ := by
      simpa using (hasDerivAt_id ρ).ofReal_comp.const_mul (c i)
    exact h1.const_sub 1
  have hprod : (∏ i, f i) = fun x : ℝ ↦ (((latticeGasPoly Λ K).eval x : ℝ) : ℂ) := by
    funext x
    rw [Finset.prod_apply, boundarySeries_eval_eq_prod hfac x]
  have hlog := logDeriv_prod (s := Finset.univ) (f := f) (x := ρ) (fun i _ ↦ hfne i)
    (fun i _ ↦ (hfd i).differentiableAt)
  have hder : deriv (fun x : ℝ ↦ (((latticeGasPoly Λ K).eval x : ℝ) : ℂ)) ρ =
      (((Polynomial.derivative (latticeGasPoly Λ K)).eval ρ : ℝ) : ℂ) :=
    ((latticeGasPoly Λ K).hasDerivAt ρ).ofReal_comp.deriv
  rw [hprod, logDeriv_apply, hder] at hlog
  have hterm : ∀ i, logDeriv (f i) ρ = -c i / (1 - c i * (ρ : ℂ)) := fun i ↦ by
    rw [logDeriv_apply, (hfd i).deriv]
  simp only [hterm] at hlog
  have hre := congrArg Complex.re hlog
  rw [← Complex.ofReal_div, Complex.ofReal_re, Complex.re_sum] at hre
  have hpos : 0 ≤ (Polynomial.derivative (latticeGasPoly Λ K)).eval ρ /
      (latticeGasPoly Λ K).eval ρ :=
    div_nonneg (boundarySeries_eval_derivative_nonneg Λ K hρ0.le)
      (eval_latticeGasPoly_pos Λ K ρ hρ0.le).le
  rw [Finset.sum_congr rfl fun i _ ↦ boundarySeries_poisson_eq (hc i) hρ0.le hρ1,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← hre]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith

/-- **Boundary series in finite volume.** For a nonempty region `Λ`, `K ≥ 0` and
`N = M + 1 ≥ 1`: `|log Ξ_Λ(1) - Σ_{n=1}^{N} [zⁿ] log Ξ_Λ| ≤ |Λ| (H_N + log 2) / N`. -/
theorem boundarySeries_finite_volume (Λ : Finset Site) (hΛ : Λ.Nonempty) (K : ℝ) (hK : 0 ≤ K)
    (M : ℕ) :
    |Real.log ((latticeGasPoly Λ K).eval 1) -
        ∑ n ∈ Finset.range (M + 1), gasLogCoeff Λ K (n + 1)| ≤
      Λ.card * (((∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1)) + Real.log 2) / (M + 1)) := by
  obtain ⟨v, c, hv, hc, hfac⟩ := boundarySeries_exists_roots Λ K hK
  subst hv
  have : Nonempty (Fin Λ.card) := ⟨⟨0, hΛ.card_pos⟩⟩
  have hcard : (Finset.univ : Finset (Fin Λ.card)).card = Λ.card := by simp
  have hcount : ∀ t : ℝ, 0 < t →
      (((Finset.univ : Finset (Fin Λ.card)).filter fun i ↦ ‖1 - c i‖ ≤ t).card : ℝ) ≤
        (Finset.univ : Finset (Fin Λ.card)).card * t :=
    boundarySeries_count_le Finset.univ c (fun i _ ↦ hc i) fun ρ h0 h1 ↦ by
      rw [hcard]
      exact boundarySeries_poisson_le hc hfac h0 h1
  have hmain := boundarySeries_abs_sum_le Finset.univ Finset.univ_nonempty c (fun i _ ↦ hc i)
    (fun i _ ↦ boundarySeries_roots_ne_one hfac i) hcount M
  rw [hcard] at hmain
  refine le_of_eq_of_le (congrArg abs ?_) hmain
  rw [Finset.sum_add_distrib, ← boundarySeries_log_eval_one hfac, Finset.sum_comm,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [boundarySeries_gasLogCoeff_eq hfac (n + 1) (by omega), ← Finset.sum_div]
  push_cast
  ring

end Ising3D
