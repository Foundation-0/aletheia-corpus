import GaussianModel.Foundations.CodesAndCurves.Divisors.Refinement
import GaussianModel.Foundations.CodesAndCurves.Divisors.MeasurableOffsets

namespace GaussianFoundations.Probe

instance : HasCuts where
  out L := ⟨_, _, ⟨Parts.cuts L⟩⟩
  windows c _ _ _ _ f S := Parts.windows f S c

end GaussianFoundations.Probe
