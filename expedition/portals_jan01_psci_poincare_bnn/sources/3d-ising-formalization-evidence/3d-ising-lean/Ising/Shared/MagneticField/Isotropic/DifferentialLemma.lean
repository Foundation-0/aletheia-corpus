import Ising.Shared.MagneticField.Isotropic.Definitions
import Ising.Shared.LowTemperature.DifferentialEquations.DegreeArgument
import Ising.Shared.MagneticField.Isotropic.DiffBound

/-!
# The differential lemma in gap form (locked statements)

Let `G = Σ_m a_m(q) u^m` with `a_m ∈ ℂ[q]` and `deg a_m ≤ φ(m)`. Suppose that for every constant
`C` and every `h` there is an index `N ≥ C` at which `a_N` has a monomial of degree `a` exceeding
by `C` the degree `Σ_i φ(n_i)` of every product `a_{n_1} ⋯ a_{n_k}` with `n_i < N` and
`Σ_i n_i ≤ N + h`. Then `G` satisfies no algebraic differential equation in `u` over `ℂ(q, u)`.

This is the argument of `lowT_not_ADEu_of_degree` (`LowTDiffMain`) with the degree function
`⌊m²/4⌋`, exact at every `m`, replaced by a bound `φ` that needs to be attained, with a growing
margin, only along a sequence of indices. Along a relation of least degree the truncation
identity `L(q, N) a_N = -[u^{N+h}] P(δ^• H_N)` holds for all large `N`; the left side has
`q`-degree at least `a`, the right side at most `B + Σ_i φ(n_i)`.

Proof: the degree count `isoFldD_Bd` (`IsoFldDiffBound`), the truncation identity and the
eventually fixed leading degree of `L(q, N)` (`LowTDiffLin`). The `q`-degrees of the gradient
layers `g_i = [u^h] G_i` are bounded through the same count, the sums `Σ_j φ(l_j)` over lists
with `l_j ≤ h` and `Σ_j l_j ≤ h` being bounded by the gap hypothesis.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **The differential lemma, gap form.** If every monomial `q^a u^m` of `G` has `a ≤ φ(m)`, and
for every `C` and `h` some `q^a u^N` of `G` with `N ≥ C` has `a > C + Σ_j φ(l_j)` for every list
`l` with entries `l_j < N` and `Σ_j l_j ≤ N + h`, then `G` satisfies no algebraic differential
equation in `u` over `ℂ(q, u)`. -/
theorem isoFld_not_ADEu_of_gap (G : MvPowerSeries (Fin 2) ℂ) (φ : ℕ → ℝ)
    (hφ : ∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) G ≠ 0 → (a : ℝ) ≤ φ m)
    (hgap : ∀ (C : ℝ) (h : ℕ), ∃ N a : ℕ, C ≤ (N : ℝ) ∧
      MvPowerSeries.coeff (lowT_mono a N) G ≠ 0 ∧
      ∀ l : List ℕ, (∀ n ∈ l, n < N) → l.sum ≤ N + h → (l.map φ).sum + C < (a : ℝ)) :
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
  -- the sums `Σ_j φ(l_j)` with `l_j ≤ h`, `Σ_j l_j ≤ h` are bounded
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ l : List ℕ, (∀ x ∈ l, x < h + 1) → l.sum ≤ h →
      (l.map φ).sum < A := by
    obtain ⟨N, a, hN, -, hl⟩ := hgap ((h + 1 : ℕ) : ℝ) 0
    have hN' : h + 1 ≤ N := by exact_mod_cast hN
    refine ⟨a, fun l hl1 hl2 ↦ ?_⟩
    have := hl l (fun x hx ↦ by have := hl1 x hx; omega) (by omega)
    have h0 : (0 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  -- the `g_i` are polynomials in `q`
  have hgD : ∃ D, ∀ i ∈ P.vars, ∀ a, D < a → PowerSeries.coeff a (g i) = 0 := by
    choose Bi hBi using fun i ↦ lowTD_exists_coeffBd (MvPolynomial.pderiv i P)
    refine ⟨P.vars.sup Bi + A, fun i hi a ha ↦ ?_⟩
    have hBd := isoFldD_Bd_aeval (fun a ↦ mixedJet (uTrunc (h + 1) G) a 0)
      (fun a ↦ isoFldD_Bd_trunc_jet G φ hφ (h + 1) a) _ (hBi i)
    simp only [hg]
    rw [← lowTD_uLayer_aeval_uTrunc G _ (Nat.lt_succ_self h)]
    by_contra hne
    obtain ⟨l, hl1, hl2, hal⟩ := hBd a h hne
    have hlA := hA l hl1 hl2
    have hle : Bi i ≤ P.vars.sup Bi := Finset.le_sup (f := Bi) hi
    have hlt : (a : ℝ) < ((Bi i + A : ℕ) : ℝ) := by
      push_cast
      linarith
    have hlt' : a < Bi i + A := by exact_mod_cast hlt
    omega
  obtain ⟨D, hD⟩ := hgD
  obtain ⟨b, E, hbE⟩ := lowTD_exists_lead P.vars g D hD ⟨i₁, hi₁v, hi₁⟩
  obtain ⟨B, hB⟩ := lowTD_exists_coeffBd P
  -- an index with a large gap
  obtain ⟨N, a₀, hNC, ha₀, hgapN⟩ := hgap ((h + 3 + E + B : ℕ) : ℝ) h
  have hN : h + 3 + E + B ≤ N := by exact_mod_cast hNC
  obtain ⟨hLb, hLb0⟩ := hbE N (by omega)
  -- the top `q`-degree `a*` of the layer `[u^N] G`
  have hφN : ∀ a, PowerSeries.coeff a (uLayer N G) ≠ 0 → a ≤ ⌊φ N⌋₊ := by
    intro a ha
    rw [lowTD_coeff_uLayer] at ha
    exact Nat.le_floor (hφ a N ha)
  have ha₀N : PowerSeries.coeff a₀ (uLayer N G) ≠ 0 := by
    rw [lowTD_coeff_uLayer]
    exact ha₀
  set ast := Nat.findGreatest (fun a ↦ PowerSeries.coeff a (uLayer N G) ≠ 0) ⌊φ N⌋₊
  have hGd : PowerSeries.coeff ast (uLayer N G) ≠ 0 :=
    Nat.findGreatest_spec (P := fun a ↦ PowerSeries.coeff a (uLayer N G) ≠ 0)
      (hφN a₀ ha₀N) ha₀N
  have ha₀ast : a₀ ≤ ast := Nat.le_findGreatest (hφN a₀ ha₀N) ha₀N
  have hGtop : ∀ a, ast < a → PowerSeries.coeff a (uLayer N G) = 0 := by
    intro a ha
    by_contra hne
    exact Nat.findGreatest_is_greatest ha (hφN a hne) hne
  -- the truncation identity at `q^{b + a*}`
  have hlin := lowTD_linearised P G hP h N (by omega) hh
  have hc := congrArg (PowerSeries.coeff (b + ast)) hlin
  rw [lowTD_coeff_mul_top _ _ b ast hLb hGtop, map_neg] at hc
  have hBd := isoFldD_Bd_aeval (fun a ↦ mixedJet (uTrunc N G) a 0)
    (fun a ↦ isoFldD_Bd_trunc_jet G φ hφ N a) P hB
  have hzero : PowerSeries.coeff (b + ast)
      (uLayer (N + h) (MvPolynomial.aeval (fun a ↦ mixedJet (uTrunc N G) a 0) P)) = 0 := by
    by_contra hne
    obtain ⟨l, hl1, hl2, hal⟩ := hBd _ _ hne
    have hl := hgapN l hl1 hl2
    have hcast : ((a₀ : ℕ) : ℝ) ≤ ((b + ast : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at hl hcast hal
    have hb0 : (0 : ℝ) ≤ (h : ℝ) + 3 + (E : ℝ) := by positivity
    linarith
  rw [hzero, neg_zero] at hc
  exact mul_ne_zero hLb0 hGd hc

end Ising3D
