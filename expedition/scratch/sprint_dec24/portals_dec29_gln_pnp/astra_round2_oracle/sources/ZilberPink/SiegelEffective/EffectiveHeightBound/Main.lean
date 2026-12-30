import ZilberPink.Siegel.Assembly.Main
import ZilberPink.SiegelEffective.EffectiveHeightGeometry.Main
import ZilberPink.SiegelEffective.EffectiveHeightBound.Part01
import ZilberPink.SiegelEffective.EffectiveHeightBound.Part02
import ZilberPink.SiegelEffective.EffectiveHeightBound.Part03
set_option autoImplicit false
namespace SiegelEffective
open SiegelZilberPink SiegelZilberPink.SiegelHeightBound SiegelZilberPinkAssembly

theorem ax_closed : ScaleAuxiliaryFunction.AXn := ScaleAuxiliaryFunction.ax_n ScaleAuxiliaryFunction.AuxiliaryCoeffBounds.p1 ScaleAuxiliaryFunction.AuxiliaryCoeffBounds.p3 ScaleAuxiliaryFunction.siegel_holds ScaleAuxiliaryFunction.refl_holds ScaleAuxiliaryFunction.ScalePreliminaries.ext ScaleAuxiliaryFunction.AuxiliaryFunctionMain.h4 ScaleAuxiliaryFunction.AuxiliaryFunctionMain.h6
  ScaleAuxiliaryFunction.ScalePreliminaries.prim ScaleAuxiliaryFunction.AuxiliaryFunctionMain.disc ScaleAuxiliaryFunction.ScalePreliminaries.aux_existence_result (ThetaNullArithmetic.effectiveDerivationSizeBound_of_parts ScaleAuxiliaryFunction.AuxiliaryCoeffBounds.p3 ScaleAuxiliaryFunction.AuxiliaryFunctionMain.h3)

theorem effectiveAlgebraicBoundFirst_holds : ScaleAuxiliaryFunction.EffectiveAlgebraicBoundFirst := ScaleAuxiliaryFunction.ScaleShear.effectiveAlgebraicBoundFirst_of ScaleAuxiliaryFunction.AuxiliaryCoeffBounds.p1 ScaleAuxiliaryFunction.AuxiliaryFunctionMain.shear ScaleAuxiliaryFunction.ScalePreliminaries.h0 ScaleAuxiliaryFunction.AuxiliaryFunctionMain.h4
theorem effectiveAlgebraicBoundSecond_holds : ScaleAuxiliaryFunction.EffectiveAlgebraicBoundSecond := ScaleAuxiliaryFunction.effectiveAlgebraicBoundSecond_of ScaleAuxiliaryFunction.AuxiliaryCoeffBounds.p1 ScaleAuxiliaryFunction.AuxiliaryFunctionMain.shear ScaleAuxiliaryFunction.AuxiliaryFunctionMain.h3 ScaleAuxiliaryFunction.AuxiliaryFunctionMain.h6 effectiveAlgebraicBoundFirst_holds

theorem effectiveHeightBound_of (idl : EffectiveIdealBound) (g5 : G5n) : HTn :=
  have o : Open := ⟨⟩
  have geo := geo_open_n (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_3 o) (lieAlgebra_lemma_4 o) (lieAlgebra_lemma_5 o) (lieAlgebra_lemma_9 o) (lieAlgebra_lemma_10 o) (specialDomainsAdmissible_of_open o) (transportOfStructure_of_open o) idl
    (axSchanuel_lemma_11 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_2 o) (axSchanuel_lemma_3 o) (axSchanuel_adjointHodgeRep o) (axSchanuel_lemma_70 o) (axSchanuel_lemma_42 o)
    (axSchanuel_lemma_44 o) (axSchanuel_lemma_68 o) (axSchanuel_lemma_33 o) (mon_of_open o) (axSchanuel_lemma_6 o)
  have rel := I.rel_n (auxiliaryFunction_lemma_3 o) (minpolyConstantTermBound_of_open o)
  have cov := I.cov_n (rational_symplectic_action_properties_of_open o) (theta_properties_at_good_level o) (axSchanuel_lemma_2 o) (axSchanuel_symplecticAction o) (axSchanuel_lemma_35 o) (axSchanuel_lemma_37 o) (axSchanuel_lemma_41 o) (axSchanuel_lemma_16 o)
    (auxiliaryFunction_lemma_3 o) (ext_of_open o) (heightBound_lemma_3 o) (heightBound_doublingSiegelSpace o) (doublingPair_of_open o) rel
    (HeightFractionEquations.effectiveEquationsBound_of (auxiliaryFunction_lemma_4 o) (auxiliaryFunction_lemma_5 o) (disc_of_open o)) (opn_of_open o)
  have lv := effective_height_intermediate_implication geo cov (R.effectiveArithmeticBound_of_parts (rational_symplectic_action_properties_of_open o) (auxiliaryFunction_lemma_3 o) (auxiliaryFunction_lemma_5 o) (mumfordTateComplexity_lemma_4 o) g5) (thetaSystemHouseBound_of_open o) (spc_of_open o)
    (stb_of_open o) (decompositionGroupFraction_of_open o) (heightBound_lemma_5 o) (heightBound_lemma_6 o) (deg_of_open o) (autFixesOfCongruent_of_open o) (branchCoordinates_of_open o)
    (lim_of_open o) (finiteOrbitAverage_of_open o) (unn_of_open o) (act_of_open o) (plc_of_open o) (placeAtBranch_of_open o) (axSchanuel_lemma_2 o)
    (axSchanuel_symplecticAction o) (axSchanuel_lemma_42 o)
  have cls := OneClassEstimate.cls_n effectiveAlgebraicBoundSecond_holds ax_closed (minpolyConstantTermBound_of_open o) (I.effectiveThetaRelationBound_of_effectiveRelationBound rel) lv (R.effectiveRelationSystemBound_of_system (sys_of_open o))
    (MarkingGaloisAction.deg_n (smk_of_open o) (complexAutExtension_of_open o) (siegelSpace_lemma_11 o)) (locp_of_open o) (div_of_open o) (val_of_open o) (normProductFormula_of_open o)
    OneClassEstimate.effectiveAuxiliaryPrime_holds
  ht_n ThetaNullArithmetic.effectiveDiscriminantBound_holds (ram_of_open o) (OneClassEstimate.rad_n cls (heightBound_lemma_7 o) (heightBound_lemma_8 o) (cnj_of_open o) (big_of_open o)
    (hgt_of_open o) (modularForm_lemma_0 o) (lieAlgebra_lemma_5 o) (sys_of_open o)) (x_AG3_F3 o) (lieAlgebra_lemma_10 o)
end SiegelEffective
