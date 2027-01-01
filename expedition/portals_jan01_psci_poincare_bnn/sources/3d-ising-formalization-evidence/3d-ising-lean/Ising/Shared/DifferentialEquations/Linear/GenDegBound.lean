import Ising.Shared.MagneticField.Isotropic.DifferentialLemma
import Ising.Shared.DifferentialEquations.Linear.GenDegBd

/-!
# A linear degree bound for differentially algebraic series (locked statement)

Let `G = Σ_m a_m(q) u^m` with `a_m ∈ ℂ[q]`. If `G` satisfies an algebraic differential equation
in `u` over `ℂ(q, u)`, then `deg a_m ≤ A m + A₀` for constants `A, A₀`. This is the analogue,
at the place `q = ∞` of the coefficient field, of the bounds of Maillet and of Pólya and Popken
on the growth of coefficients of differentially algebraic power series.

Proof. Take a relation `P` of least total degree `T`, with the notation of `LowTDiffMain`:
`h` the least `u`-order of the evaluated gradient, `L(q, N)` of exact `q`-degree `b` for `N > E`,
`B` a bound for the `q`-degrees of the coefficients of `P`, and the truncation identity
`L(q, N) a_N = -[u^{N+h}] P(δ^• H_N)` for `N ≥ h + 3`. The right side is a sum of products
`c · a_{n_1} ⋯ a_{n_k}` with `k ≤ T`, `n_i < N`, `Σ n_i ≤ N + h` and `deg c ≤ B`. Put
`μ = h + 1`, `N₀ = max (E + 1) (h + 3)`, let `A₀` bound `deg a_n` for `n < N₀`, and `A = B + T A₀`.
Claim: `deg a_n ≤ A · max (n - μ) 0 + A₀` for all `n`, by strong induction. For `N ≥ N₀` and a
list as above, `Σ_i max (n_i - μ) 0 ≤ N - 1 - μ`: if at most one entry is `≥ μ` this is
`n_i ≤ N - 1`; if at least two are, it is at most `Σ n_i - 2μ ≤ N + h - 2μ = N - 1 - μ`. Hence
`b + deg a_N ≤ B + T A₀ + A (N - 1 - μ)`, that is `deg a_N ≤ A (N - μ) + (B + T A₀ - A) ≤
A (N - μ) + A₀`.

The degree count with list lengths and the capped sum are in `GenDegBd`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **Linear degree bound.** A series `G = Σ_m a_m(q) u^m` with polynomial coefficients that
satisfies an algebraic differential equation in `u` over `ℂ(q, u)` has `deg a_m ≤ A m + A₀`. -/
theorem genDeg_linear_bound (G : MvPowerSeries (Fin 2) ℂ)
    (hpoly : ∀ m : ℕ, ∃ D : ℕ, ∀ a : ℕ, D < a → MvPowerSeries.coeff (lowT_mono a m) G = 0)
    (hADE : lowT_SatisfiesADEu G) :
    ∃ A A₀ : ℕ, ∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) G ≠ 0 → a ≤ A * m + A₀ := by
  classical
  choose D hD using hpoly
  obtain ⟨P₀, hP₀, hP₀x⟩ := hADE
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
  -- the layer `n` has `q`-degree at most `D n`
  have hDle : ∀ a n, MvPowerSeries.coeff (lowT_mono a n) G ≠ 0 → a ≤ D n := by
    intro a n hne
    by_contra hlt
    exact hne (hD n a (by omega))
  have hDsum : ∀ K n, n < K → D n ≤ ∑ j ∈ Finset.range K, D j := fun K n hn ↦
    Finset.single_le_sum (f := D) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn)
  -- the `g_i` are polynomials in `q`
  have hgD : ∃ Dg, ∀ i ∈ P.vars, ∀ a, Dg < a → PowerSeries.coeff a (g i) = 0 := by
    choose Bi hBi using fun i ↦ lowTD_exists_coeffBd (MvPolynomial.pderiv i P)
    set M := ∑ j ∈ Finset.range (h + 1), D j
    refine ⟨P.vars.sup Bi + P.vars.sup (fun i ↦ (MvPolynomial.pderiv i P).totalDegree) * M,
      fun i hi a ha ↦ ?_⟩
    have hBd := genDeg_Bd_aeval (fun a ↦ mixedJet (uTrunc (h + 1) G) a 0)
      (genDeg_Bd_trunc_jet G D (h + 1) fun a n _ hne ↦ hDle a n hne) _ (hBi i)
    simp only [hg]
    rw [← lowTD_uLayer_aeval_uTrunc G _ (Nat.lt_succ_self h)]
    by_contra hne
    obtain ⟨l, hl1, -, hlen, hal⟩ := hBd a h hne
    have hsum := genDeg_sum_map_le D M l fun x hx ↦ hDsum (h + 1) x (hl1 x hx)
    have hB1 : Bi i ≤ P.vars.sup Bi := Finset.le_sup (f := Bi) hi
    have hT1 : (MvPolynomial.pderiv i P).totalDegree ≤
        P.vars.sup (fun i ↦ (MvPolynomial.pderiv i P).totalDegree) :=
      Finset.le_sup (f := fun i ↦ (MvPolynomial.pderiv i P).totalDegree) hi
    have hm := Nat.mul_le_mul_right M (hlen.trans hT1)
    omega
  obtain ⟨Dg, hDg⟩ := hgD
  obtain ⟨b, E, hbE⟩ := lowTD_exists_lead P.vars g Dg hDg ⟨i₁, hi₁v, hi₁⟩
  obtain ⟨B, hB⟩ := lowTD_exists_coeffBd P
  set A₀ := ∑ j ∈ Finset.range (E + h + 3), D j with hA₀
  set A := B + P.totalDegree * A₀ with hA
  -- the claim `deg a_n ≤ A (n - μ) + A₀`, by strong induction
  have key : ∀ n a, MvPowerSeries.coeff (lowT_mono a n) G ≠ 0 →
      a ≤ A * (n - (h + 1)) + A₀ := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro N ih a ha
    by_cases hN : N < E + h + 3
    · have h1 := hDle a N ha
      have h2 := hDsum _ N hN
      omega
    push Not at hN
    obtain ⟨hLb, hLb0⟩ := hbE N (by omega)
    have hφN : ∀ a, PowerSeries.coeff a (uLayer N G) ≠ 0 → a ≤ D N := by
      intro a ha
      rw [lowTD_coeff_uLayer] at ha
      exact hDle a N ha
    have haN : PowerSeries.coeff a (uLayer N G) ≠ 0 := by
      rw [lowTD_coeff_uLayer]
      exact ha
    -- the top `q`-degree `a*` of the layer `a_N`
    set ast := Nat.findGreatest (fun a ↦ PowerSeries.coeff a (uLayer N G) ≠ 0) (D N)
    have hGd : PowerSeries.coeff ast (uLayer N G) ≠ 0 :=
      Nat.findGreatest_spec (P := fun a ↦ PowerSeries.coeff a (uLayer N G) ≠ 0)
        (hφN a haN) haN
    have haast : a ≤ ast := Nat.le_findGreatest (hφN a haN) haN
    have hGtop : ∀ a, ast < a → PowerSeries.coeff a (uLayer N G) = 0 := by
      intro a ha
      by_contra hne
      exact Nat.findGreatest_is_greatest ha (hφN a hne) hne
    -- the truncation identity at `q^{b + a*}`
    have hlin := lowTD_linearised P G hP h N (by omega) hh
    have hc := congrArg (PowerSeries.coeff (b + ast)) hlin
    rw [lowTD_coeff_mul_top _ _ b ast hLb hGtop, map_neg] at hc
    have hne : PowerSeries.coeff (b + ast)
        (uLayer (N + h) (MvPolynomial.aeval (fun a ↦ mixedJet (uTrunc N G) a 0) P)) ≠ 0 := by
      intro h0
      rw [h0, neg_zero] at hc
      exact mul_ne_zero hLb0 hGd hc
    have hBd := genDeg_Bd_aeval (fun a ↦ mixedJet (uTrunc N G) a 0)
      (genDeg_Bd_trunc_jet G (fun x ↦ A * (x - (h + 1)) + A₀) N
        fun a n hn hne ↦ ih n hn a hne) P hB
    obtain ⟨l, hl1, hl2, hlen, hal⟩ := hBd _ _ hne
    rw [genDeg_sum_map_affine] at hal
    have hS := genDeg_sum_sub_le N h l hl1 hl2
    have h1 := Nat.mul_le_mul_left A hS
    have h2 := Nat.mul_le_mul_right A₀ hlen
    have h3 : N - (h + 1) = N - 1 - (h + 1) + 1 := by omega
    have h4 : A * (N - (h + 1)) = A * (N - 1 - (h + 1)) + A := by rw [h3, mul_add, mul_one]
    omega
  refine ⟨A, A₀, fun a m hne ↦ ?_⟩
  have h1 := key m a hne
  have h2 := Nat.mul_le_mul_left A (Nat.sub_le m (h + 1))
  omega

end Ising3D
