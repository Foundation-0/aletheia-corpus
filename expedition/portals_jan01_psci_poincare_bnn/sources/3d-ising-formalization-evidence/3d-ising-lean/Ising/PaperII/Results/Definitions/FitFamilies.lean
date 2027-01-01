import Ising.PaperII.Results.Definitions.Model

/-!
# Challenge, Part I, section 20: the families of fits of appendix D.2

A verbatim copy of section 20 of Part I of `IsingGaloisPressure/Challenge.lean` (checked by
`IsingGaloisPressure/compare.py`): the families of fits behind the ranges of `α` (C76, C77).
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ## 20. The families of fits of appendix D.2 (C76, C77)

The fits of ref. [DataSet] behind the two ranges of `α` of appendix D.2. The specific-heat family
is the full product of its parameters; the Padé family is the list of fits that the dataset
reports (its selection rule is described, not re-derived). -/

/-- The correction sets of the specific-heat family of ref. [DataSet]: `δ ∈ {0}`, `{0, 1}`,
`{0, d}` and `{0, d, 1}` for `d ∈ {0.4, 0.5, 0.6, 0.65, 0.75}` (twelve sets). -/
def heatCorrections : List (List ℝ) :=
  [[0], [0, 1]] ++ (([0.4, 0.5, 0.6, 0.65, 0.75] : List ℝ).map fun d ↦ [0, d]) ++
    (([0.4, 0.5, 0.6, 0.65, 0.75] : List ℝ).map fun d ↦ [0, d, 1])

/-- A fit of the specific-heat family: the value of `tanh K_c`, the correction exponents, the
number of fitted coefficients (orders `z^{17 - window}, …, z^16`) and the residuals (relative if
`rel`, absolute otherwise). -/
structure HeatFit where
  /-- The value used for `tanh K_c`. -/
  vc : ℝ
  /-- The correction exponents (the leading term is `δ = 0`). -/
  δs : List ℝ
  /-- The number of fitted coefficients, ending at `z^16`. -/
  window : ℕ
  /-- Relative (`true`) or absolute (`false`) residuals. -/
  rel : Bool

/-- The 144 fits of ref. [DataSet] (`order32-review/tables/alpha_heat_models.csv`; every fit of
the product is reported there, all with a positive leading amplitude): two couplings, three
windows `6, 8, 10`, twelve correction sets, two kinds of residuals. -/
def heatFits : List HeatFit :=
  ([0.2180942730, 0.2180978294] : List ℝ).flatMap fun vc ↦ ([6, 8, 10] : List ℕ).flatMap fun w ↦
    heatCorrections.flatMap fun δs ↦ [true, false].map fun rel ↦ ⟨vc, δs, w, rel⟩

/-- The profile `L(α)` of a fit (least residual over the amplitudes). -/
def HeatFit.profile (f : HeatFit) : ℝ → ℝ :=
  heatProfile f.vc f.δs (Finset.Icc (17 - f.window) 16) f.rel

/-- The exponents scanned by ref. [DataSet], `-0.25 ≤ α ≤ 0.42`. -/
def heatScan : Set ℝ := Set.Icc (-0.25) 0.42

/-- `α` is an exponent of the fit `f`: a minimiser of its profile over the scanned exponents (as
in C59; the dataset's grid search refined between grid neighbours finds it). -/
def HeatFit.IsExponent (f : HeatFit) (α : ℝ) : Prop :=
  α ∈ heatScan ∧ IsMinOn f.profile heatScan α

/-- The exponents of all fits of the family. -/
def heatExponents : Set ℝ := {α | ∃ f ∈ heatFits, f.IsExponent α}

/-- A fit of the Padé family: the higher (`true`) or the selected `K_c`, the Euler amount `a`, the
exponent `θ` of the variable `w`, and the offset `o` of the denominator degree at cutoff 32
(`[L/M] = [16 - o / 15 + o]`). -/
structure YFit where
  /-- The higher (`true`) or the selected (`false`) critical coupling. -/
  higher : Bool
  /-- The Euler amount `a` of `x = z/(1 + a - a z)`. -/
  a : ℚ
  /-- The exponent `θ`. -/
  θ : ℚ
  /-- The offset of the denominator degree. -/
  off : ℤ

/-- The value of `tanh K_c` used by the fit. -/
def YFit.vc (p : YFit) : ℚ := if p.higher then 0.2180978293792 else 0.2180942730

/-- The denominator degree `M = 15 + o` at cutoff 32. -/
def YFit.M (p : YFit) : ℕ := (15 + p.off).toNat

/-- The numerator degree `L = 31 - M`. -/
def YFit.L (p : YFit) : ℕ := 31 - p.M

/-- The series that is continued. -/
def YFit.series (p : YFit) : ℚ⟦X⟧ := roskiesSeries p.vc p.θ p.a

/-- The fits reported in ref. [DataSet] (`order32-review/tables/alpha_magnetic_models.csv`, the
291 rows with `observable = Y`), grouped as `(higher, a, θ, offsets)`. The dataset reports a fit
of the grid `a ∈ {0, 0.3, 0.5, 0.7, 1, 1.35, 2}`, `θ ∈ {0.4, 0.45, …, 0.8, 1}`, `o ∈ {-2, …, 2}`
when, at its floating-point `K_c`, the cutoff-32 approximant exists with every pole at distance
at least `0.025` from `[0, 1]` and at least three of the cutoffs `20, 22, 24, 26` pass the same
test. That selection is the dataset's; the list is its output, not re-derived here. -/
def yFitGroups : List (Bool × ℚ × ℚ × List ℤ) := [
  (false, 0, 0.4, [-1]), (false, 0, 0.45, [-1]), (false, 0, 0.5, [-1]), (false, 0, 0.55, [-1]),
  (false, 0, 0.6, [0]), (false, 0, 0.65, [0]), (false, 0, 0.7, [0]), (false, 0, 0.75, [0]),
  (false, 0, 0.8, [0]), (false, 0.3, 0.4, [-2, -1]), (false, 0.3, 0.45, [-2, -1]),
  (false, 0.3, 0.5, [-2, -1]), (false, 0.3, 0.55, [-2, -1, 0]), (false, 0.3, 0.6, [-2, 0]),
  (false, 0.3, 0.65, [-2, 0]), (false, 0.3, 0.7, [-2, -1, 0]), (false, 0.3, 0.75, [-2, -1, 0]),
  (false, 0.3, 0.8, [-2, -1]), (false, 0.5, 0.4, [-2, -1, 1, 2]), (false, 0.5, 0.45, [-1, 1]),
  (false, 0.5, 0.5, [-2, -1]), (false, 0.5, 0.55, [-2, -1, 0, 2]),
  (false, 0.5, 0.6, [-2, -1, 0, 2]), (false, 0.5, 0.65, [-2, -1, 0, 2]),
  (false, 0.5, 0.7, [-2, -1, 0, 1, 2]), (false, 0.5, 0.75, [-2, -1, 1, 2]),
  (false, 0.5, 0.8, [-2, -1, 1, 2]), (false, 0.5, 1, [-2]), (false, 0.7, 0.4, [-1, 1, 2]),
  (false, 0.7, 0.45, [-2, -1, 1, 2]), (false, 0.7, 0.5, [-2, 0, 1, 2]), (false, 0.7, 0.55, [-2, 2]),
  (false, 0.7, 0.6, [-2, 2]), (false, 0.7, 0.65, [1, 2]), (false, 0.7, 0.7, [-2, 1, 2]),
  (false, 0.7, 0.75, [-1, 1]), (false, 0.7, 0.8, [-1, 1]), (false, 0.7, 1, [-2]),
  (false, 1, 0.65, [-2, 2]), (false, 1, 0.7, [-2, -1, 0, 1, 2]),
  (false, 1, 0.75, [-2, -1, 0, 1, 2]), (false, 1, 0.8, [-2, -1, 0, 1, 2]), (false, 1, 1, [2]),
  (false, 1.35, 0.45, [-1]), (false, 1.35, 0.6, [0, 1]), (false, 1.35, 0.65, [0, 1]),
  (false, 1.35, 0.7, [-2, 0, 1]), (false, 1.35, 0.75, [-2, 0, 1]), (false, 1.35, 0.8, [-2, 0, 1]),
  (false, 1.35, 1, [-2]), (false, 2, 0.4, [-1]), (false, 2, 0.45, [-1, 2]), (false, 2, 0.5, [0, 1]),
  (false, 2, 0.55, [-2, 0, 1]), (false, 2, 0.6, [-2, -1, 0, 1, 2]),
  (false, 2, 0.65, [-2, -1, 0, 1, 2]), (false, 2, 0.7, [-2, -1, 0, 1, 2]),
  (false, 2, 0.75, [-2, -1, 0, 1, 2]), (false, 2, 0.8, [-2, -1, 0, 1, 2]), (true, 0, 0.4, [-1]),
  (true, 0, 0.45, [-1]), (true, 0, 0.5, [-1]), (true, 0, 0.6, [0]), (true, 0, 0.65, [0]),
  (true, 0, 0.7, [0]), (true, 0, 0.75, [0]), (true, 0, 0.8, [0]), (true, 0.3, 0.4, [-2, -1]),
  (true, 0.3, 0.45, [-2, -1]), (true, 0.3, 0.5, [-2, -1]), (true, 0.3, 0.55, [-2, -1]),
  (true, 0.3, 0.6, [-2, 0]), (true, 0.3, 0.65, [-2, 0]), (true, 0.3, 0.7, [-2, -1, 0]),
  (true, 0.3, 0.75, [-2, -1, 0]), (true, 0.3, 0.8, [-2, -1]), (true, 0.5, 0.4, [-2, 1]),
  (true, 0.5, 0.45, [-1]), (true, 0.5, 0.5, [-2, -1]), (true, 0.5, 0.55, [-2, -1, 0, 2]),
  (true, 0.5, 0.6, [-2, -1, 0, 2]), (true, 0.5, 0.65, [-2, -1, 0, 2]),
  (true, 0.5, 0.7, [-2, -1, 1, 2]), (true, 0.5, 0.75, [-2, -1, 1, 2]), (true, 0.5, 0.8, [-1, 1, 2]),
  (true, 0.5, 1, [-2]), (true, 0.7, 0.4, [-1, 1, 2]), (true, 0.7, 0.45, [-2, -1, 1, 2]),
  (true, 0.7, 0.5, [-2, 1]), (true, 0.7, 0.55, [-2]), (true, 0.7, 0.6, [-2, 2]),
  (true, 0.7, 0.65, [2]), (true, 0.7, 0.7, [-2, 1, 2]), (true, 0.7, 0.75, [-1, 1]),
  (true, 0.7, 0.8, [-1, 1]), (true, 0.7, 1, [-2]), (true, 1, 0.65, [-2, -1, 0, 1, 2]),
  (true, 1, 0.7, [-2, -1, 0, 1, 2]), (true, 1, 0.75, [-2, -1, 0, 1, 2]),
  (true, 1, 0.8, [-2, -1, 0, 1, 2]), (true, 1, 1, [2]), (true, 1.35, 0.45, [-1]),
  (true, 1.35, 0.6, [0, 1]), (true, 1.35, 0.65, [0, 1]), (true, 1.35, 0.7, [-2, 0, 1]),
  (true, 1.35, 0.75, [-2, 0, 1]), (true, 1.35, 0.8, [0, 1]), (true, 2, 0.4, [-1]),
  (true, 2, 0.45, [-1, 2]), (true, 2, 0.55, [-2, -1, 0, 1, 2]), (true, 2, 0.6, [-2, -1, 0, 1, 2]),
  (true, 2, 0.65, [-2, -1, 0, 1, 2]), (true, 2, 0.7, [-2, -1, 0, 1, 2]), (true, 2, 0.75, [-2])]

/-- The 291 reported fits. -/
def yFits : List YFit :=
  yFitGroups.flatMap fun g ↦ g.2.2.2.map fun o ↦ ⟨g.1, g.2.1, g.2.2.1, o⟩

/-- The estimates `α = 2 - P(1)/Q(1)` of the reported fits (each fit has at most one, since all
Padé pairs with `Q(1) ≠ 0` have the same value). -/
def yExponents : Set ℝ := {α | ∃ p ∈ yFits, PadeAtOne p.series p.L p.M fun t ↦ α = 2 - t}

end IsingGalois
