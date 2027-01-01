import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Main
import Ising.Shared.DifferentialEquations.Frobenius.Main

/-!
# D-finite G-series: the local expansion of the continued germ at a real point

Glue between the two black boxes of the arithmetic route:

* `ack_rat` (`AckMain.lean`): the minimal annihilator of a G-series over `ℚ` is regular
  singular at every complex point, with rational indicial roots;
* `hasRationalLocalExpansion_of_regularSingular` (`FrobMain.lean`): a real-analytic solution of
  such an equation on `(a - ε, a)` has a rational local expansion to the left of `a`.

Statements:

* `ack_ising_exists_minimalAnnihilator` — a D-finite power series over `ℚ` has a nonzero
  rational annihilator of minimal order;
* `ack_ising_hasRationalLocalExpansion` — **the core lemma**: if `P ∈ ℚ⟦t⟧` is a D-finite
  G-series and `g` is real-analytic near `[0, a)`, `a > 0`, with Taylor series `P` at `0`, then
  `g` has a rational local expansion to the left of `a`;
* `ack_ising_hasRationalLocalExpansion_congr` — the conclusion only depends on the germ of the
  function to the left of `a`.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- A D-finite power series with rational coefficients has a nonzero annihilator with
coefficients in `ℚ[X]` of minimal order. -/
theorem ack_ising_exists_minimalAnnihilator (P : PowerSeries ℚ)
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) P)) :
    ∃ q : ℕ →₀ ℚ[X], AckMinimalAnnihilator q P := by
  classical
  obtain ⟨q₀, hq₀, hq₀P⟩ := exists_rat_annihilator P hD
  have hex : ∃ n : ℕ, ∃ q : ℕ →₀ ℚ[X], q ≠ 0 ∧ ackAnnihilates q P ∧ ackOrd q = n :=
    ⟨ackOrd q₀, q₀, hq₀, hq₀P, rfl⟩
  obtain ⟨q, hq, hqP, hqn⟩ := Nat.find_spec hex
  refine ⟨q, hq, hqP, fun q' hq' hq'P ↦ ?_⟩
  rw [hqn]
  exact Nat.find_min' hex ⟨q', hq', hq'P, rfl⟩

/-- Having a rational local expansion to the left of `a` only depends on the germ of the
function to the left of `a`. -/
theorem ack_ising_hasRationalLocalExpansion_congr {f g : ℝ → ℝ} {a : ℝ}
    (h : f =ᶠ[𝓝[<] a] g) (hg : HasRationalLocalExpansion g a) :
    HasRationalLocalExpansion f a := by
  obtain ⟨I, c, hc, hI⟩ := hg
  refine ⟨I, c, hc, ?_⟩
  filter_upwards [h, hI] with t h1 h2
  rw [h1, h2]

/-- **Core lemma.** Let `P ∈ ℚ⟦t⟧` be a D-finite G-series and let `g` be a real-analytic
continuation of `P` along `[0, a)`, `a > 0` (analytic near `[0, a)`, with Taylor series `P` at
`0`). Then, to the left of `a`, `g` is a finite sum `Σ (a - t)^λ log^k(a - t) h_{λ,k}(t)` with
rational exponents `λ` and functions `h_{λ,k}` analytic at `a`. -/
theorem ack_ising_hasRationalLocalExpansion (P : PowerSeries ℚ) (hP : AckGSeries P)
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) P)) (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ)
    (hg : AnalyticOnNhd ℝ g (Set.Ico 0 a))
    (hgerm : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ ((PowerSeries.coeff n P : ℚ) : ℝ)) 0) :
    HasRationalLocalExpansion g a := by
  obtain ⟨q, hq⟩ := ack_ising_exists_minimalAnnihilator P hD
  obtain ⟨hreg, hrat⟩ := ack_rat P hP q hq (a : ℂ)
  have hsub : Set.Ioo (a - a) a ⊆ Set.Ico 0 a := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  exact hasRationalLocalExpansion_of_regularSingular q a hq.1 hreg hrat g a ha (hg.mono hsub)
    fun t ht ↦ ode_of_formal_annihilator P q hq.2.1 g a hg hgerm t (hsub ht)

end Ising3D
