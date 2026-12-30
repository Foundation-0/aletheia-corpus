import PCurvature.Conditional
import PCurvature.Units.Main

namespace PCurvatureTheory

theorem grothendieck : Grothendieck := units.grothendieck

theorem fieldForm : FieldForm := grothendieck.fieldForm

theorem reductionForm : ReductionForm := grothendieck.reductionForm

theorem scalarForm : ScalarForm := grothendieck.scalarForm

end PCurvatureTheory
