import Ising.PaperI.LowTemperature.Uniform
import Ising.PaperI.LowTemperature.Planar
import Ising.PaperI.Isotropic.Series.PrimeSupport
import Ising.PaperI.Isotropic.Series.Necklace
import Ising.PaperI.Isotropic.Series.TwoAdic
import Ising.PaperI.Arithmetic.Ramification.FinitePlaces
import Ising.PaperI.Arithmetic.MahlerMeasure.BertinFormula
import Ising.PaperI.Anisotropic.Resolvent.Main
import Ising.PaperI.Isotropic.Independence.IndependenceAndTranscendence
import Ising.PaperI.Arithmetic.Algebraization.Main
import Ising.Shared.LowTemperature.PolymerExpansion.Main
import Ising.PaperI.Anisotropic.Transfer.Main
import Ising.PaperI.Anisotropic.Transfer.OrdFun
import Ising.PaperI.ComplexAnalysis.Symmetry.Main
import Ising.PaperI.Anisotropic.ComparisonTrees.Main
import Ising.PaperI.LowTemperature.Main
import Ising.PaperI.Arithmetic.Algebraization.Applications
import Ising.PaperI.Anisotropic.Functions.CyclotomicPole
import Ising.PaperI.LowTemperature.ThermodynamicFunctions

/-! # Paper I · Differential transcendence and non-holonomicity (arXiv:2612.02396v1) -/

open scoped PowerSeries Polynomial

namespace Ising3D

/-- **The exponential of the pressure series is not D-finite.** The series `e^{p(t)}`,
`p` the isotropic reduced high-temperature pressure series in `t = tanh² K`, satisfies no
nonzero linear differential equation with polynomial coefficients. (Main theorem of the report
`partition_nonholonomicity_proved.tex`, in the variable `t`.) This does not decide whether `p`
itself is D-finite (`IsotropicSeriesNotDFinite`, open). -/
theorem exp_isotropicSeries_not_isDFinite :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ)
      ((PowerSeries.exp ℚ).subst isotropicSeries)) := by
  obtain ⟨E, -, hE, hnot, -, -⟩ := modTwo_ising_not_isDFinite_closed
  have hmap : PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.map (Int.castRingHom ℚ) E) =
      PowerSeries.map (Int.castRingHom ℂ) E := by
    ext n
    simp
  rw [hE, hmap]
  exact hnot

/-- **The partition function per site is not D-finite.** Let `G(z)` be the bulk unit
`e^{p(z²)}` (`z = tanh K`), given by an integral series `E = e^{p}` as `G = E(z²)`. Then `G` is
not D-finite, and neither is any power series `𝒵` with `𝒵² (1 - z²)³ = 4 G²`, in particular the
partition function per site `𝒵 = 2 (1 - z²)^{-3/2} G = e^{ψ}`. -/
theorem ising_partition_not_isDFinite (E : PowerSeries ℤ) (hE1 : PowerSeries.constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E) :
    ¬ IsDFinite (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.expand 2 two_ne_zero E)) ∧
      ∀ Zs : PowerSeries ℂ,
        Zs ^ 2 * (1 - PowerSeries.X ^ 2) ^ 3 =
            4 * PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.expand 2 two_ne_zero E) ^ 2 →
          ¬ IsDFinite Zs :=
  (modTwo_ising_not_isDFinite_unconditional E hE1 hE).2

end Ising3D
