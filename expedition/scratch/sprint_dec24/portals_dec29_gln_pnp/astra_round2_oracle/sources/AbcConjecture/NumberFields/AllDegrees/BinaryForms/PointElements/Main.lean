import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Assembly
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.CoveringRadiusBounds
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.LogNorm
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.ShiftBound
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.BalancedPoint
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.NearUnitBalanced
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.PartsBalanced
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.NearUnitSplit
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.SmallBezout
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.ScaledShearedPoint
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Existence
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.ElementErrorBounds
import AbcConjecture.NumberFields.BinaryForm.NumberField.PairHeight
import AbcConjecture.NumberFields.BinaryForm.NumberField.ShearChoice
import AbcConjecture.NumberFields.BinaryForm.NumberField.ShearAlgebra
import AbcConjecture.NumberFields.BinaryForm.NumberField.ShearCoefficients
import AbcConjecture.NumberFields.BinaryForm.NumberField.FormValueSize
import AbcConjecture.NumberFields.BinaryForm.NumberField.TruncatedRadical
import AbcConjecture.NumberFields.BinaryForm.NumberField.TruncatedRadicalScaling
import AbcConjecture.NumberFields.BinaryForm.NumberField.TruncatedRadicalShear
import AbcConjecture.NumberFields.FieldSide.FractionHeight
import AbcConjecture.NumberFields.FieldSide.PrimesByOrder

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open AbcNumberFields.DegreeFree

theorem formDataExists (hBE : BalancedElement) (hSR : SmallRemainder) : FormDataExists :=
  formDataExists_of (shiftLeError coverFacts)
    (rawDataExists coverFacts logNormLaws
      (pointStep (balancedPoint hBE (AbcNumberFields.BinaryForm.pairHeightOf AbcNumberFields.F.heightFraction) coverFacts) coverFacts
        AbcNumberFields.BinaryForm.shearChoice AbcNumberFields.BinaryForm.shearAlgebra AbcNumberFields.BinaryForm.shearCoeff
        AbcNumberFields.BinaryForm.formValueSize AbcNumberFields.BinaryForm.radicalTruncated AbcNumberFields.BinaryForm.truncatedScale
        (AbcNumberFields.BinaryForm.truncatedShearOf AbcNumberFields.BinaryForm.shearAlgebra))
      (nearUnitBalanced hBE coverFacts logNormLaws) (partsBalanced hBE AbcNumberFields.F.sorting coverFacts logNormLaws)
      (nearUnitSplit hSR coverFacts) (smallBezout hBE hSR coverFacts))
    (formDataOfRaw coverFacts logNormLaws)

end AbcNumberFields.DegreeFree.Form.Data
