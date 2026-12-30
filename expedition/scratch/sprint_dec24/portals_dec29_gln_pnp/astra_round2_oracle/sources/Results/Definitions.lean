import GaussianModel.Foundations.Defs.TensorSubobjectAxioms
import GaussianModel.Foundations.Defs.Code
import GaussianModel.Foundations.Defs.GeneralCode
import GaussianModel.Foundations.Defs.FactorExchange
import GaussianModel.Foundations.Statement.FullGaloisGroup
import GaussianModel.Foundations.Statement.FieldOfIntegers
import GaussianModel.Foundations.Integers.Defs
import GaussianModel.LanglandsGroup.Statement
import GaussianModel.FormsAsCovers.Statement
import Reciprocity.LocalLanglands.Compatibility.Interface
import GaussianModel.Cohomology.Statement
import GaussianModel.Varieties.Statement
import GaussianModel.Varieties.Pascal.Field
import GaussianModel.RationalPoints.Main
import Results.Clauses.RuledForms.IndexInequality
import Results.Clauses.RuledForms.PairingOfGraphs
import Results.Clauses.Shtukas.OverIntegers
import Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.Shtukas
import Results.Clauses.PadicHodgeTheory.PeriodRings.Main
import AnabelianGeometry.ReciprocityLaw.Statement
import AnabelianGeometry.ReciprocityLaw.EntirenessStatement
import AnabelianGeometry.ReciprocityLaw.LObjectArtinStatement
import AnabelianGeometry.TeichmullerForms.LGroup.Statement
import AnabelianGeometry.TeichmullerForms.Ihara.Statement
import AnabelianGeometry.TeichmullerForms.Statement
import AnabelianGeometry.ReciprocityLaw.ComplementsStatement
import AnabelianGeometry.ReciprocityLaw.LObjectEntirenessStatement
import Results.AllFields.Covers.ExistenceOfData
import AnabelianGeometry.SectionConjecture.OpenCurves.Statement
import AnabelianGeometry.ReciprocityLaw.LocalStatement
import AnabelianGeometry.ReciprocityLaw.StrongStatement
import AnabelianGeometry.TeichmullerForms.Complements.MultiplicityStatement
import AnabelianGeometry.TeichmullerForms.Complements.ParametersStatement
import PCurvature.EquivalentForms.Variants
import PCurvature.GrothendieckKatz.Statement
import PCurvature.GrothendieckKatz.StatementFields
import PCurvature.GrothendieckKatz.StatementLine
import AnabelianGeometry.ProPReciprocityLaw.Statement
import PCurvature.GrothendieckKatz.StatementIndependence
import AnabelianGeometry.ProPReciprocityLaw.Cusps.Statement
import AnabelianGeometry.CoveringTowers.Surface.OuterStatement
import AnabelianGeometry.CoveringTowers.Forms.Statement
import AnabelianGeometry.CoveringTowers.Forms.DeRhamStatement
import AnabelianGeometry.CoveringTowers.Example.Statement
import AnabelianGeometry.CoveringTowers.Exact.Forms.Statement
import AnabelianGeometry.CoveringTowers.Exact.Example.Statement
import AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.Statement
import AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AsymmetricStatement
import AnabelianGeometry.ProPReciprocityLaw.PuncturedCurves.Statement
import AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Statement
import AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.UniqueIsomorphism.Statement
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Statement
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Cusps.Statement

set_option autoImplicit false

namespace Results

theorem points_are_zeros_definition : GaussianFoundations.Points.PointsAreZeros ∧ GaussianFoundations.Points.ZerosArePoints ∧ GaussianFoundations.Points.HardExampleExists ∧ MainClauses.ArithmeticGeometry.Zeros.PresentationsExist :=
  ⟨GaussianFoundations.Points.main.1, GaussianFoundations.Points.main.2.1, GaussianFoundations.Points.main.2.2, MainClauses.ArithmeticGeometry.Zeros.presentationsExist_holds⟩

theorem shtukas_definition : AbelianMotives.Shtukas ∧ ∀ B : AbelianMotives.Base, (type_of% (GaussianFoundations.Crossings.κ_spec B.R.curve)) ∧ B.R.curve.square.thin.NeBot :=
  ⟨AbelianMotives.shtukas, fun B => ⟨GaussianFoundations.Crossings.κ_spec B.R.curve, inferInstance⟩⟩

theorem periodRings : MainClauses.ArithmeticGeometry.Ring.Rings ∧ MainClauses.ArithmeticGeometry.Ring.Functors := ⟨MainClauses.ArithmeticGeometry.Ring.rings, MainClauses.ArithmeticGeometry.Ring.functors⟩

end Results
