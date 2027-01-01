import Ising.Shared.Arithmetic.MeromorphicFunctions.Definitions
import Ising.Shared.Anisotropic.Rays.Definitions

/-!
# The isotropic and the anisotropic series (eq:defs)

`manuscript/ising_obstructions_combined.tex`, l.143-147 (eq:defs):
`F(z) = lim L^{-3} log D_{[L]^3}(z) = 𝓕(z², z²)`. In the library,

* `htFreeEnergy` is `f(q, u, v)`, `equalTransverse = f(q, u, u)` is `𝓕(q, u)`,
* `isotropicSeries = f(t, t, t)` is `p(t)`,
* `artMerFQ = p(z²) ∈ ℚ⟦z⟧` and `artMerF` (its image in `ℂ⟦z⟧`) are `F(z)`.

This file relates them.

* `combQ2A_iso_isotropicSeries_eq`: `p(t) = 𝓕(t, t)`.
* `combQ2A_iso_FQ_eq`, `combQ2A_iso_F_eq`: `F(z) = 𝓕(z², z²)` over `ℚ` and over `ℂ`.
* `combQ2A_iso_coeff_FQ_even`, `combQ2A_iso_coeff_FQ_odd`: `[z^{2n}] F = Σ_{a + b = n} [q^a u^b] 𝓕`
  and `[z^{2n+1}] F = 0`.
-/

set_option autoImplicit false

namespace Ising3D

/-- **eq:defs** (l.143-147), isotropic specialisation: `p(t) = 𝓕(t, t)`, i.e. the isotropic
series `f(t, t, t)` is the equal-transverse germ `𝓕(q, u) = f(q, u, u)` with both variables set
to `t`. -/
theorem combQ2A_iso_isotropicSeries_eq :
    isotropicSeries = MvPowerSeries.rename (fun _ : Fin 2 ↦ ()) equalTransverse := by
  rw [equalTransverse, MvPowerSeries.rename_rename]
  rfl

/-- **eq:defs** (l.143-147) with rational coefficients: `F(z) = p(z²) = 𝓕(z², z²)`. -/
theorem combQ2A_iso_FQ_eq : artMerFQ =
    MvPowerSeries.subst (fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries ℚ) ^ 2) equalTransverse := by
  have ha : MvPowerSeries.HasSubst
      ((MvPowerSeries.X : Unit → MvPowerSeries Unit ℚ) ∘ fun _ : Fin 2 ↦ ()) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  have hb : PowerSeries.HasSubst ((PowerSeries.X : PowerSeries ℚ) ^ 2) :=
    PowerSeries.HasSubst.X_pow two_ne_zero
  rw [artMerFQ, PowerSeries.expand_apply, combQ2A_iso_isotropicSeries_eq,
    MvPowerSeries.rename_eq_subst, PowerSeries.subst,
    MvPowerSeries.subst_comp_subst_apply ha hb.const]
  congr 1
  funext i
  simp only [Function.comp_apply]
  exact MvPowerSeries.subst_X hb.const ()

/-- **eq:defs** (l.143-147): `F(z) = 𝓕(z², z²)` in `ℂ⟦z⟧`, where `𝓕` is the equal-transverse germ
with its coefficients mapped to `ℂ`. -/
theorem combQ2A_iso_F_eq : artMerF =
    MvPowerSeries.subst (fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries ℂ) ^ 2)
      (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) := by
  have ha : MvPowerSeries.HasSubst (fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries ℚ) ^ 2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by
      show PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℚ) ^ 2) = 0
      simp
  have h1 : artMerF = PowerSeries.map (algebraMap ℚ ℂ) artMerFQ := rfl
  rw [h1, combQ2A_iso_FQ_eq]
  rw [PowerSeries.map, MvPowerSeries.map_subst ha]
  congr 1
  funext i
  rw [map_pow]
  exact congrArg (· ^ 2) (PowerSeries.map_X (algebraMap ℚ ℂ))

/-- Pushing an exponent of `𝓕(q, u)` forward to the single variable `t`: the monomial `q^a u^b`
becomes `t^{a + b}`. -/
theorem combQ2A_iso_mapDomain (x : Fin 2 →₀ ℕ) :
    Finsupp.mapDomain (fun _ : Fin 2 ↦ ()) x = Finsupp.single () (x 0 + x 1) := by
  have hx : x = Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    ← Finsupp.single_add]

/-- **eq:defs** (l.143-147), coefficients of `p(t) = 𝓕(t, t)`:
`[t^n] p = Σ_{a + b = n} [q^a u^b] 𝓕`, where `q^a u^b` has exponent
`Finsupp.equivFunOnFinite.symm ![a, b]`. -/
theorem combQ2A_iso_coeff_isotropicSeries (n : ℕ) :
    PowerSeries.coeff n isotropicSeries =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) equalTransverse := by
  classical
  rw [combQ2A_iso_isotropicSeries_eq, PowerSeries.coeff, MvPowerSeries.coeff_rename]
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ Finsupp.equivFunOnFinite.symm ![p.1, p.2])
      ↑(Finset.HasAntidiagonal.antidiagonal n) := by
    intro p _ p' _ h
    have h0 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h
    have h1 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) h
    simp at h0 h1
    exact Prod.ext h0 h1
  rw [← Finset.sum_image (f := fun x ↦ MvPowerSeries.coeff x equalTransverse) hinj]
  congr 1
  ext x
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_image,
    Finset.HasAntidiagonal.mem_antidiagonal, combQ2A_iso_mapDomain]
  constructor
  · intro h
    refine ⟨(x 0, x 1), Finsupp.single_injective () h, ?_⟩
    ext i
    fin_cases i <;> simp
  · rintro ⟨p, hp, rfl⟩
    simp [hp]

/-- **eq:defs** (l.143-147), even coefficients of `F(z) = 𝓕(z², z²)`:
`[z^{2n}] F = Σ_{a + b = n} [q^a u^b] 𝓕`. -/
theorem combQ2A_iso_coeff_FQ_even (n : ℕ) :
    PowerSeries.coeff (2 * n) artMerFQ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) equalTransverse := by
  rw [artMerFQ, PowerSeries.coeff_expand_mul, combQ2A_iso_coeff_isotropicSeries]

/-- **eq:defs** (l.143-147), odd coefficients of `F(z) = 𝓕(z², z²)` vanish:
`[z^{2n+1}] F = 0`. -/
theorem combQ2A_iso_coeff_FQ_odd (n : ℕ) : PowerSeries.coeff (2 * n + 1) artMerFQ = 0 := by
  rw [artMerFQ, PowerSeries.coeff_expand_of_not_dvd]
  omega

/-- **eq:defs** (l.143-147), coefficient form of `F(z) = 𝓕(z², z²)`: for every `n`,
`[z^{2n}] F = Σ_{a + b = n} [q^a u^b] 𝓕` and `[z^{2n+1}] F = 0`. -/
theorem combQ2A_iso_coeff_FQ (n : ℕ) :
    PowerSeries.coeff (2 * n) artMerFQ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) equalTransverse ∧
    PowerSeries.coeff (2 * n + 1) artMerFQ = 0 :=
  ⟨combQ2A_iso_coeff_FQ_even n, combQ2A_iso_coeff_FQ_odd n⟩

end Ising3D
