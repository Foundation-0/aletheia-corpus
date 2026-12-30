import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Assembly
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.RelationMap
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.RelationSize
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.HousesAndNorms
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.BarPowerNonvanishing
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.ShearDiscriminant
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Roots
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Main
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.Main
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Bounds
import AbcConjecture.NumberFields.BinaryForm.Certificate.Main

noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open AbcNumberFields.BinaryForm AbcNumberFields.BinaryForm.Cert

theorem formOf (hT : ThresholdLaws) (hBE : BalancedElement) (hSR : SmallRemainder) : FormOf formBoundOfCertificate :=
  fun B hB q n hq => formGlueOf relationMap relationSize houseFacts barPowerNe shearDiscData rootsOne
    (Data.formDataExists hBE hSR) FormLocalAlgebra.oneCopyAlg hT B _ _ _ q n hq (rootCertificateWith_holds q) hB

end AbcNumberFields.DegreeFree.Form
