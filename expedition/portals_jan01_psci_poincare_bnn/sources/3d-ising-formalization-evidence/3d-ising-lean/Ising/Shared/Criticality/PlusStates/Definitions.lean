import Ising.Shared.Foundations.GibbsModel

/-!
# The spontaneous magnetization

Definitions of `Challenge_full.lean`, verbatim: the spontaneous magnetization `M(β)` of the
isotropic nearest-neighbour Ising model on `ℤ³` is the right derivative at `h = 0` of the
pressure `h ↦ pressure (fun _ ↦ β) h` in the magnetic field, and `magnetizationOfActivity` is
the same function of the low-temperature variable `u = e^{-4β}`.

The right derivative is taken with `derivWithin`, whose value is `0` when the pressure is not
differentiable within `[0, ∞)` at `0`. For `β ≥ 0` the derivative exists and equals the
infimum (and limit) of the plus-boundary magnetizations `adcsPlusMag β M`; see `PlusMagMain`.
-/

noncomputable section

open Filter Topology

namespace Ising3D

/-- The spontaneous magnetization `M(β)`: the right derivative of the pressure in the field at
`h = 0`. -/
def spontaneousMagnetization (β : ℝ) : ℝ :=
  derivWithin (fun h : ℝ ↦ pressure (fun _ ↦ β) h) (Set.Ici 0) 0

/-- The spontaneous magnetization as a function of the low-temperature variable
`u = e^{-4β}`. -/
def magnetizationOfActivity (u : ℝ) : ℝ := spontaneousMagnetization (-Real.log u / 4)

end Ising3D
