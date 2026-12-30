import AbcConjecture.NumberFields.Effective.Fiber.StatementImplications

namespace AbcNumberFields.E.Fiber
open AbcNumberFields.E.Rep

theorem fibreClassLaws_of (hV : VarTop) (hW : SetupLemmas) (hR : RepresentativeLaws)
    (hExistsDatumOfLaw : ExistsDatumOfLaw_of)
    (hTotalVariationShearOfFresh : TotalVariationShearOfFreshOf)
    (hExistsDatum : ExistsDatum_of)
    (hOffNodesOfAdmissible : OffNodesOfAdmissibleOf)
    (hMassSub : MassSub_of)
    (hFibFin : FibFin_of)
    (hNrmFibEq : NrmFibEq_of)
    (hStepFib : StepFib_of)
    (hCurveAt : CurveAt_of)
    (hRedFib : RedFib_of)
    (hFibRep : FibRep_of) :
    FibreClassLaws := by
  have existsDatumOfLaw : ExistsDatumOfLaw := hExistsDatumOfLaw hV hW hR
  have htotalVarShear : TotalVariationShearOfFresh := hTotalVariationShearOfFresh hV hW hR
  have existsDatum : ExistsDatum := hExistsDatum hV hW hR
  have offNodesOfAdmissible_holds : OffNodesOfAdmissible := hOffNodesOfAdmissible hV hW hR
  have massSub : MassSub := hMassSub hV hW hR
  have fibFin : FibFin := hFibFin hV hW hR offNodesOfAdmissible_holds
  have nrmFibEq : NrmFibEq := hNrmFibEq hV hW hR offNodesOfAdmissible_holds
  have stepFib : StepFib := hStepFib hV hW hR offNodesOfAdmissible_holds fibFin nrmFibEq
  have curveAt : CurveAt := hCurveAt hV hW hR
  have redFib : RedFib := hRedFib hV hW hR offNodesOfAdmissible_holds fibFin
  have fibRep : FibRep := hFibRep hV hW hR offNodesOfAdmissible_holds fibFin nrmFibEq massSub curveAt redFib
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem fibNum_of (hV : VarTop) (hW : SetupLemmas) (hR : RepresentativeLaws) (hF : FibreClassLaws) (hNumFib : NumFib_of) : FibNum :=
  hNumFib hV hW hR hF

theorem fiberLemmas_of (hV : VarTop) (hW : SetupLemmas) (hR : RepresentativeLaws)
    (hExistsDatum : ExistsDatum_of)
    (hOffNodesOfAdmissible : OffNodesOfAdmissibleOf)
    (hMassSub : MassSub_of)
    (hFibFin : FibFin_of)
    (hNrmFibEq : NrmFibEq_of)
    (hStepFib : StepFib_of)
    (hCurveAt : CurveAt_of)
    (hRedFib : RedFib_of)
    (hFibRep : FibRep_of) :
    FiberLemmas := by
  have existsDatum : ExistsDatum := hExistsDatum hV hW hR
  have offNodesOfAdmissible_holds : OffNodesOfAdmissible := hOffNodesOfAdmissible hV hW hR
  have massSub : MassSub := hMassSub hV hW hR
  have fibFin : FibFin := hFibFin hV hW hR offNodesOfAdmissible_holds
  have nrmFibEq : NrmFibEq := hNrmFibEq hV hW hR offNodesOfAdmissible_holds
  have stepFib : StepFib := hStepFib hV hW hR offNodesOfAdmissible_holds fibFin nrmFibEq
  have curveAt : CurveAt := hCurveAt hV hW hR
  have redFib : RedFib := hRedFib hV hW hR offNodesOfAdmissible_holds fibFin
  have fibRep : FibRep := hFibRep hV hW hR offNodesOfAdmissible_holds fibFin nrmFibEq massSub curveAt redFib
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem fibNum_of_fiberLemmas (hV : VarTop) (hW : SetupLemmas) (hR : RepresentativeLaws) (hF : FiberLemmas)
    (hNumFib : NumFibFromLemmas) : FibNum :=
  hNumFib hV hW hR hF

end AbcNumberFields.E.Fiber
