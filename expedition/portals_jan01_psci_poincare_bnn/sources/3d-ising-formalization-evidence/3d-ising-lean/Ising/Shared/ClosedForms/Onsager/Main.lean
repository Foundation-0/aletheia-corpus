import Ising.Shared.ClosedForms.Onsager.ViaADE
import Ising.Shared.ClosedForms.Onsager.ViaRay
import Ising.Shared.ClosedForms.Onsager.Isotropic

/-!
# No Onsager-type closed form for the three-dimensional Ising model

`isingPressure_not_onsagerType`: the high-temperature expansion of the zero-field pressure of
the nearest-neighbour Ising model on `ℤ³` with couplings `K_0, K_1, K_2`, as a power series in
`t_d = tanh K_d`, is not of Onsager type: it is not a constant plus a finite `ℂ`-linear
combination of torus means `(2π)^{-m} ∫ log P(t, e^{iθ}) dθ` of logarithms of polynomials in the
couplings with Laurent-polynomial coefficients in any number `m` of angles, normalised by
`P(0, z) = 1`. Such formulas include those of Onsager, Kaufman, Kac–Ward and free-fermion type.

For the isotropic model, `onsager_isDFinite_of_isoType` reduces the corresponding statement to
the open non-D-finiteness of `p`.
-/

namespace Ising3D

/-- **No Onsager-type closed form.** The high-temperature expansion of the pressure of the
anisotropic nearest-neighbour Ising model on `ℤ³`, in the variables `t_d = tanh K_d`, is not of
Onsager type. -/
theorem isingPressure_not_onsagerType : ¬ OnsagerType onsager_pressureSeries :=
  onsager_notType_viaADE

end Ising3D
