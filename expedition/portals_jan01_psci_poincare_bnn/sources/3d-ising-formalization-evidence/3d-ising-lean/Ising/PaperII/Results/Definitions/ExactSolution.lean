import Ising.PaperII.Results.Definitions.Model

/-!
# Challenge, Part I, section 22: the exact solution and the cubic droplets

A verbatim copy of section 22 of Part I of `IsingGaloisPressure/Challenge.lean` (checked by
`IsingGaloisPressure/compare.py`), used by C82 and C90.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ## 22. The exact solution and the cubic droplets (revision 84385d0; C82, C90)

The notion of an exact solution of the title (defined in the introduction of revision `84385d0`,
01:16-19; revision `7431775a` asserts its three properties separately: main.tex:50-54, 01:48-49,
01:58-60, 01:118-126), the terms of the series
(eq:intro-pressure), and the boundary of finite sets of sites of `ℤ³`. -/

/-- **(01:16-19 of 84385d0; the definition is removed in 7431775a, which asserts the three
properties separately)** "By an exact solution we mean a convergent series for the free energy per
spin in the thermodynamic limit, with a finite formula for every coefficient and an explicit bound
on the error after any number of terms." The terms `T n y h` and the bound `E N y h` are functions
of `y = e^{-4K} ∈ (0, 1]` and `h ∈ ℝ`; the series converges absolutely to the pressure, the error
after the terms `0, …, N` is at most `E N y h`, and `E N y h → 0`. ("Finite formula" is not a
proposition; for the series of `exact_solution` each term is `B_n`, which Part I computes by
finitely many operations on the cube of side `2m + 1`, `m ≤ n`: definitions `G`, `Cpoly`, `Bpoly`.)
-/
def IsExactSolution (T : ℕ → ℝ → ℝ → ℝ) (E : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
    Summable (fun n ↦ |T n y h|) ∧ HasSum (fun n ↦ T n y h) (pressure3D y h)) ∧
  (∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
    |∑ n ∈ Finset.range (N + 1), T n y h - pressure3D y h| ≤ E N y h) ∧
  ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ, Tendsto (fun N ↦ E N y h) atTop (𝓝 0)

/-- The terms of (eq:intro-pressure): `log(2 cosh h) + 3K`, then `-B_n(y) ξ^n/n`. -/
def pressureTerm (n : ℕ) (y h : ℝ) : ℝ :=
  if n = 0 then Real.log (2 * Real.cosh h) + 3 * couplingOf y
  else -(Bval n y / n * xiOf y h ^ n)

/-- The neighbour `x ± e_d` of `x ∈ ℤ³` (`p = (d, true)` for `+`). -/
def cubicNbr (x : CubicSite) (p : Fin 3 × Bool) : CubicSite :=
  if p.2 then x + cubicUnit p.1 else x - cubicUnit p.1

/-- The number of boundary bonds of a finite set `S ⊂ ℤ³` (bonds with one end in `S`). -/
def boundaryBonds (S : Finset CubicSite) : ℕ :=
  ∑ x ∈ S, (Finset.univ.filter fun p : Fin 3 × Bool ↦ cubicNbr x p ∉ S).card

/-- The cube `{0, …, ℓ - 1}³`. -/
def cubeSet (ℓ : ℕ) : Finset CubicSite := Fintype.piFinset fun _ ↦ Finset.Ico (0 : ℤ) ℓ

end IsingGalois
