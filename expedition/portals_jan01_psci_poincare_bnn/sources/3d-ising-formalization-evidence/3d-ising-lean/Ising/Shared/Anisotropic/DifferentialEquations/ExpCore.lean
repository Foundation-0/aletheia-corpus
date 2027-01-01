import Ising.Shared.Anisotropic.DifferentialEquations.Core
import Ising.Shared.Anisotropic.DifferentialEquations.ExpLayers

/-!
# No algebraic differential equation for `exp G` when the layers of `G` have fresh poles

`adeExp_not_satisfiesADE₂_of_fresh_poles`: let `G(q, u) = Σ_n G_n(q) uⁿ` have `G_0 = 0` and
rational layers, and suppose that for infinitely many primes `r` and every primitive `r`-th root
of unity `ζ` the layers `G_m`, `m < 2r - 1`, are regular at `ζ` while `G_{2r-1}` is not. Then
`exp G` satisfies no algebraic differential equation over `ℂ(q, u)`.

Proof. `(exp G)_n - G_n` is a polynomial with rational coefficients in the layers `G_m`, `m < n`
(`adeExp_uLayer_exp_subst_sub_mem`), so the layers of `exp G` are rational, regular at `ζ` below
`2r - 1`, and `(exp G)_{2r-1}` differs from `G_{2r-1}` by a series regular at `ζ`: the hypotheses
of `not_satisfiesADE₂_of_fresh_poles` (file `ADECore.lean`) pass from `G` to `exp G`.

Used for statement C25 of `Challenge_full.lean`; see `ChallengeExpNoADE.lean`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The constants lie in every subring `fracSeries M`, in particular in `ratSeriesC` and in
`regSeries ζ`. -/
theorem adeExp_C_mem_fracSeries (M : Submonoid ℂ[X]) (c : ℂ) :
    PowerSeries.C c ∈ fracSeries M := by
  have h := (isDiffSubring_fracSeries M).1 (Polynomial.C c)
  rwa [Polynomial.coe_C] at h

/-- If the layer `0` of `G` vanishes and the layers of `G` up to `n` lie in `fracSeries M`, so
does the `n`-th layer of `exp G`. -/
theorem adeExp_uLayer_exp_subst_mem_fracSeries (M : Submonoid ℂ[X])
    {G : MvPowerSeries (Fin 2) ℂ} (hG : uLayer 0 G = 0) {n : ℕ}
    (h : ∀ m ≤ n, uLayer m G ∈ fracSeries M) :
    uLayer n ((PowerSeries.exp ℂ).subst G) ∈ fracSeries M := by
  have hsub := adeExp_uLayer_exp_subst_sub_mem (fracSeries M) (adeExp_C_mem_fracSeries M) hG
    (n := n) fun m hm ↦ h m hm.le
  have hadd := (fracSeries M).add_mem hsub (h n le_rfl)
  rwa [sub_add_cancel] at hadd

/-- If the layer `0` of `G` vanishes, the layers of `G` below `n` lie in `fracSeries M` and the
`n`-th layer of `exp G` lies in `fracSeries M`, then so does the `n`-th layer of `G`. -/
theorem adeExp_uLayer_mem_fracSeries_of_exp (M : Submonoid ℂ[X])
    {G : MvPowerSeries (Fin 2) ℂ} (hG : uLayer 0 G = 0) {n : ℕ}
    (h : ∀ m < n, uLayer m G ∈ fracSeries M)
    (hexp : uLayer n ((PowerSeries.exp ℂ).subst G) ∈ fracSeries M) :
    uLayer n G ∈ fracSeries M := by
  have hsub := adeExp_uLayer_exp_subst_sub_mem (fracSeries M) (adeExp_C_mem_fracSeries M) hG h
  have hdiff := (fracSeries M).sub_mem hexp hsub
  rwa [sub_sub_cancel] at hdiff

/-- **No algebraic differential equation for `exp G` from fresh poles of `G`.** Let
`G(q, u) = Σ_n G_n(q) uⁿ` have `G_0 = 0` and rational layers. Suppose that for every bound `r₀`
there is a prime `r ≥ r₀` such that for every primitive `r`-th root of unity `ζ` the layers
`G_m`, `m < 2r - 1`, are regular at `ζ` and the layer `G_{2r-1}` is not. Then `exp G` satisfies
no algebraic differential equation over `ℂ(q, u)`. -/
theorem adeExp_not_satisfiesADE₂_of_fresh_poles (G : MvPowerSeries (Fin 2) ℂ)
    (hG : uLayer 0 G = 0) (hrat : ∀ n, uLayer n G ∈ ratSeriesC)
    (hpole : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∀ m < 2 * r - 1, uLayer m G ∈ regSeries ζ) ∧ uLayer (2 * r - 1) G ∉ regSeries ζ) :
    ¬ SatisfiesADE₂ ((PowerSeries.exp ℂ).subst G) := by
  refine not_satisfiesADE₂_of_fresh_poles _ (fun n ↦ ?_) fun r₀ ↦ ?_
  · exact adeExp_uLayer_exp_subst_mem_fracSeries _ hG fun m _ ↦ hrat m
  · obtain ⟨r, hr₀, hr, hζ⟩ := hpole r₀
    refine ⟨r, hr₀, hr, fun ζ hζr ↦ ⟨fun m hm ↦ ?_, fun hexp ↦ (hζ ζ hζr).2 ?_⟩⟩
    · exact adeExp_uLayer_exp_subst_mem_fracSeries _ hG fun k hk ↦
        (hζ ζ hζr).1 k (lt_of_le_of_lt hk hm)
    · exact adeExp_uLayer_mem_fracSeries_of_exp _ hG (hζ ζ hζr).1 hexp

end Ising3D
