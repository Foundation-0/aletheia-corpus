import GaussianModel.Foundations.CodesAndCurves.Symmetry.RichCodes
import GaussianModel.Foundations.CodesAndCurves.Symmetry.ReducedFamily
import GaussianModel.Foundations.CodesAndCurves.Divisors.Main

namespace GaussianFoundations.Integers.Symmetry

instance [PrimeNumbers] : CodeSymmetries := codeSymmetries
instance : CodesHaveTestExtension := codesHaveTestExtension_holds
instance [PrimeNumbers] : ReducedFamilies := reducedFamilies

end GaussianFoundations.Integers.Symmetry
