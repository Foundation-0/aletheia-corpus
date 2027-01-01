import Ising.Shared.Anisotropic.Rays.Core
import Ising.Shared.Anisotropic.Rays.Exceptional

/-!
# Rays `F(q, c q)`: statements C28 and C36 of `Challenge_full.lean`

* `raySeries_no_ADE` (C28): for transcendental `c₀` the ray series `F(q, c₀ q)` satisfies no
  algebraic differential equation over `ℂ(q)`.
* `raySeries_ADE_exceptions` (C36): for each `d` the anisotropy ratios `c` for which `F(q, c q)`
  satisfies an algebraic differential equation of complexity at most `d` are finitely many
  algebraic numbers.

Both are consequences of `rayGeneric_no_ADE`: the generic ray series `F(q, c q) ∈ ℚ(c)⟦q⟧`
satisfies no algebraic differential equation over `ℚ(c)[q]` (a reduction to C23,
`equalTransverse_no_ADE`). For C28, `c ↦ c₀` is a field embedding `ℚ(c) → ℂ` and an equation over
`ℂ[q]` descends along it (`spread_descent_complex`). For C36, the exceptional `c` of complexity
`≤ d` are roots of one non-zero polynomial `D ∈ ℚ[c]` (`ray_exceptional_aux`), and they are
algebraic by C28.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **C28** (Theorem A45 (N3), transcendental anisotropy rays): for transcendental `c₀` the ray
`F(q, c₀ q)` satisfies no algebraic ODE over `ℂ(q)`. -/
theorem raySeries_no_ADE (c₀ : ℂ) (hc₀ : Transcendental ℚ c₀) :
    ¬ SatisfiesADE (raySeries c₀) := by
  intro hADE
  obtain ⟨φ, hφ, -⟩ := spread_exists_embedding c₀ hc₀
  have hmap : raySeries c₀ =
      PowerSeries.map φ (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) rayGeneric) := by
    rw [raySeries_eq_map_rayGeneric]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, hφ]
    rfl
  rw [hmap] at hADE
  obtain ⟨P₀, hP₀, h₀⟩ := spread_descent_complex φ _ hADE
  exact hP₀ (rayGeneric_no_ADE P₀ h₀)

/-- **C36** (Proposition D3). Reading of "complexity `≤ d`": order, jet degree and coefficient
degree all at most `d`. For each `d` the set of anisotropy ratios `c` for which `F(q, c q)`
satisfies an algebraic differential equation of complexity `≤ d` is finite and consists of
algebraic numbers. -/
theorem raySeries_ADE_exceptions (d : ℕ) :
    {c : ℂ | SatisfiesADEOfComplexity d (raySeries c)}.Finite ∧
      ∀ c : ℂ, SatisfiesADEOfComplexity d (raySeries c) → IsAlgebraic ℚ c := by
  constructor
  · obtain ⟨D, hD, hfin⟩ := ray_exceptional_aux (K := RatFunc ℚ) rayGeneric rayGeneric_no_ADE
      (ray_complexityIndex d) ℂ
    refine (Polynomial.rootSet_finite D ℂ).subset fun c hc ↦ ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨hD, ?_⟩
    by_contra hne
    obtain ⟨P, hP0, hv, hdeg, hcoef, hP⟩ := hc
    refine hP0 (hfin (Polynomial.aeval (R := ℚ) c).toRingHom hne P
      (ray_mem_complexityIndex d P hv hdeg hcoef) ?_)
    rw [← raySeries_eq_map_rayGeneric]
    exact hP
  · intro c hc
    by_contra hna
    obtain ⟨P, hP0, -, -, -, hP⟩ := hc
    exact raySeries_no_ADE c hna ⟨P, hP0, hP⟩

end Ising3D
