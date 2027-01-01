import Ising.Shared.LowTemperature.DifferentialEquations.Lin

/-!
# The low-temperature obstruction: the degree contradiction (`LT-MINIMAL-RELATION` through
`LT-DEGREE-CONTRADICTION`)

Let `G = Σ_{n ≥ 2} b_n(q) uⁿ` with `deg_q b_n ≤ d(n)` and `[q^{d(n)}] b_n ≠ 0`, and suppose a
non-zero `P ∈ ℂ[q, u][y_0, y_1, …]` vanishes on the jets `δ^a G`. Take `P` of least total degree
(`exists_relation_with_nonzero_separants`): the evaluated gradient `G_i = (∂P/∂y_i)(δ^• G)` is not
zero. Let `h` be its least `u`-order and `g_i = [u^h] G_i`, polynomials in `q` (`(h, B_i)`-bounded
by `lowTD_Bd_aeval`). By `lowTD_exists_lead`, `L_N = Σ_i N^i g_i` has a fixed exact `q`-degree
`b` for `N > E`. Let `B` bound the `q`-degrees of the coefficients of `P`, and take
`N = max(h + 3, E + 1, 2(B + d(h + 1) + 1))`. The truncation identity
`L_N b_N = -[u^{N+h}] P(δ^• H_N)` has a non-zero coefficient at `q^{b + d(N)}` on the left, while
the right side has `q`-degree at most `B + d(N - 1) + d(h + 1) < d(N)`
(`lowTD_coeff_eq_zero_of_Bd`, `lowT_quad_diff`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **The differential lemma, proof.** A series `G(q, u)` whose `uⁿ`-coefficients vanish for
`n < 2`, have `q`-degree at most `d(n)`, and have non-zero `q^{d(n)}` coefficient for `n ≥ 2`
satisfies no algebraic differential equation in `u` over `ℂ(q, u)`. -/
theorem lowTD_not_ADEu (G : MvPowerSeries (Fin 2) ℂ)
    (hvan : ∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) G ≠ 0 → 2 ≤ m ∧ a ≤ lowT_d m)
    (htop : ∀ m : ℕ, 2 ≤ m → MvPowerSeries.coeff (lowT_mono (lowT_d m) m) G ≠ 0) :
    ¬ lowT_SatisfiesADEu G := by
  classical
  rintro ⟨P₀, hP₀, hP₀x⟩
  obtain ⟨P, -, hP, ⟨i₀, hi₀⟩, hsep⟩ := exists_relation_with_nonzero_separants
    ade_algebraMap_mvPolynomial_injective (fun a ↦ mixedJet G a 0) ⟨P₀, hP₀, hP₀x⟩
  obtain ⟨h, hh, i₁, hi₁⟩ := exists_least_uLayer_ne_zero
    (fun i ↦ MvPolynomial.aeval (fun a ↦ mixedJet G a 0) (MvPolynomial.pderiv i P))
    ⟨i₀, hsep i₀ hi₀⟩
  set g : ℕ → ℂ⟦X⟧ := fun i ↦
    uLayer h (MvPolynomial.aeval (fun a ↦ mixedJet G a 0) (MvPolynomial.pderiv i P)) with hg
  have hi₁v : i₁ ∈ P.vars := by
    by_contra hni
    exact hi₁ (by rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hni, map_zero, map_zero])
  -- the `g_i` are polynomials in `q`
  have hgD : ∃ D, ∀ i ∈ P.vars, ∀ a, D < a → PowerSeries.coeff a (g i) = 0 := by
    choose Bi hBi using fun i ↦ lowTD_exists_coeffBd (MvPolynomial.pderiv i P)
    refine ⟨P.vars.sup Bi + lowT_d h + lowT_d 0, fun i hi a ha ↦ ?_⟩
    have hBd := lowTD_Bd_aeval (fun a ↦ mixedJet (uTrunc (h + 1) G) a 0)
      (fun a ↦ lowTD_Bd_trunc_jet G hvan (h + 1) a) _ (hBi i)
    simp only [hg]
    rw [← lowTD_uLayer_aeval_uTrunc G _ (Nat.lt_succ_self h)]
    have hle := Finset.le_sup (f := Bi) hi
    refine lowTD_coeff_eq_zero_of_Bd hBd (R := 0) (Nat.zero_le _) (by omega) ?_
    rw [show h + 1 - 1 = h from rfl]
    omega
  obtain ⟨D, hD⟩ := hgD
  obtain ⟨b, E, hbE⟩ := lowTD_exists_lead P.vars g D hD ⟨i₁, hi₁v, hi₁⟩
  obtain ⟨B, hB⟩ := lowTD_exists_coeffBd P
  -- the threshold
  set N := max (h + 3) (max (E + 1) (2 * (B + lowT_d (h + 1) + 1))) with hN
  have hN1 : h + 3 ≤ N := le_max_left _ _
  have hN2 : E + 1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN3 : 2 * (B + lowT_d (h + 1) + 1) ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hLb, hLb0⟩ := hbE N (by omega)
  have hGtop : ∀ a, lowT_d N < a → PowerSeries.coeff a (uLayer N G) = 0 := by
    intro a ha
    by_contra hne
    rw [lowTD_coeff_uLayer] at hne
    have := (hvan a N hne).2
    omega
  have hGd : PowerSeries.coeff (lowT_d N) (uLayer N G) ≠ 0 := by
    rw [lowTD_coeff_uLayer]
    exact htop N (by omega)
  -- the truncation identity at `q^{b + d(N)}`
  have hlin := lowTD_linearised P G hP h N (by omega) hh
  have hc := congrArg (PowerSeries.coeff (b + lowT_d N)) hlin
  rw [lowTD_coeff_mul_top _ _ b (lowT_d N) hLb hGtop, map_neg] at hc
  have hBd := lowTD_Bd_aeval (fun a ↦ mixedJet (uTrunc N G) a 0)
    (fun a ↦ lowTD_Bd_trunc_jet G hvan N a) P hB
  have hdiff := lowT_quad_diff N (by omega)
  have hzero := lowTD_coeff_eq_zero_of_Bd hBd (R := h + 1) (m := N + h) (by omega) (by omega)
    (a := b + lowT_d N) (by omega)
  rw [hzero, neg_zero] at hc
  exact mul_ne_zero hLb0 hGd hc

end Ising3D
