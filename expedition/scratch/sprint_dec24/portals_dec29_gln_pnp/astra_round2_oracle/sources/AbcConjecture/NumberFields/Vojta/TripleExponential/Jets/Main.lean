module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.GrowthFunctions
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.DoublyExponentialMassTail
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.TorusDimensionCount
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.InverseJets
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.TorusAuxiliaryPolynomial
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.InitialForm
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.LinearTerms
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.EtaleDeformation
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.GenericZeroDeformation
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.InitialFormInvariance
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.NormalOrder
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.TriangularSubstitutions
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.ChartCoefficient
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.TensorSection
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Assembly
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.NormalizedMass
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.MassUpperTail
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.MassLowerTail
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.JetCharts
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.NormalisedWittPowers
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.HomogeneousEvaluation
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.IdentityChartForm
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.FineForm
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.TeichmullerLocalForm

@[expose] public section

namespace AbcNumberFields.V.Four

theorem polyDominatingIterateLaws₂ : PolyDominatingIterateLaws := polyDominatingIterateLaws_holds

theorem massTailDouble : MassTailDouble := massTailDouble_holds

theorem torusCount : TorusCount :=
  torusCountOf_holds
    (fun p _ => AbcNumberFields.SharpDiscriminant.Aux.massTails_of p (AbcNumberFields.SharpDiscriminant.Aux.massNormalized p)
      (AbcNumberFields.SharpDiscriminant.Aux.massTailUpper p) (AbcNumberFields.SharpDiscriminant.Aux.massTailLower p))
    massTailDouble

theorem inverseJets : InverseJets := inverseJets_holds

theorem torusAuxiliary : TorusAuxiliary :=
  torusAuxiliaryOf_holds
    (fun p _ K _ _ => ⟨AbcNumberFields.SharpDiscriminant.Aux.chartSubst p K,
      AbcNumberFields.SharpDiscriminant.Forms.chartFormZeroOf p K AbcNumberFields.SharpDiscriminant.Forms.homogEval,
      AbcNumberFields.SharpDiscriminant.Forms.chartFormFineOf p K (AbcNumberFields.SharpDiscriminant.Forms.normPow p) AbcNumberFields.SharpDiscriminant.Forms.homogEval,
      AbcNumberFields.SharpDiscriminant.Forms.chartFormDoubleWeightOf_holds p K (AbcNumberFields.SharpDiscriminant.Forms.normPow p) AbcNumberFields.SharpDiscriminant.Forms.homogEval⟩)
    torusCount inverseJets

theorem initialForm : InitialForm := initialForm_holds

theorem linearLaws : LinearLaws := linearLaws_holds

theorem etaleDeformation : EtaleDeformation := etaleDeformationOf_holds linearLaws

theorem genericSlides : GenericSlides := genericSlidesOf_holds etaleDeformation

theorem invariance : Invariance := invarianceOf_holds linearLaws initialForm

theorem normalOrder : NormalOrder := normalOrderOf_holds linearLaws initialForm etaleDeformation

theorem triangular : Triangular := triangular_holds

theorem chartCoefficient : ChartCoefficient := chartCoefficientOf_holds linearLaws initialForm

theorem tensorSection : TensorSection :=
  tensorSectionOf_holds invariance normalOrder triangular chartCoefficient

end AbcNumberFields.V.Four
