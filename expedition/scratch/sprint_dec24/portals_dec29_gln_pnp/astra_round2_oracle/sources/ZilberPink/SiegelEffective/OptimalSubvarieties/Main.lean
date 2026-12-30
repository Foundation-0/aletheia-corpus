import ZilberPink.Siegel.Assembly.Main
import ZilberPink.SiegelEffective.OptimalSubvarieties.UniformBound

set_option autoImplicit false
namespace SiegelEffective
open SiegelZilberPinkAssembly

theorem fx : SiegelBackgroundResults :=
  ⟨rational_symplectic_action_properties_of_open ⟨⟩, lieAlgebra_lemma_5 ⟨⟩, lieAlgebra_lemma_9 ⟨⟩, specialDomainsAdmissible_of_open ⟨⟩, transportOfStructure_of_open ⟨⟩, lieAlgebra_lemma_13 ⟨⟩,
   reducedIntegralTensorBound_of_open ⟨⟩, theta_properties_at_good_level ⟨⟩, goodLevelExists_of_open ⟨⟩, homomorphismExtension_of_open ⟨⟩, commutativeAlgebra_lemma_1 ⟨⟩, commutativeAlgebra_lemma_2 ⟨⟩,
   commutativeAlgebra_lemma_3 ⟨⟩, commutativeAlgebra_lemma_4 ⟨⟩, abstractSpace_lemma_7 ⟨⟩, abstractSpace_lemma_2 ⟨⟩, abstractSpace_lemma_3 ⟨⟩, abstractSpace_lemma_6 ⟨⟩,
   complexAutExtension_of_open ⟨⟩, complexAutOfAlgIndependent_of_open ⟨⟩, mod_of_open ⟨⟩, modularForm_aux_lemma_0 ⟨⟩, modularForm_lemma_2 ⟨⟩, modularForm_lemma_3 ⟨⟩,
   siegelSpace_lemma_16 ⟨⟩, cmPointsDenseAlgebraic_holds ⟨⟩⟩
theorem frame_holds : EffectiveFrameStatement := frame fx
theorem uniform : Uniform := uniform_of fx (red_of_open ⟨⟩) (galoisMarkingExists_of_open ⟨⟩) (axSchanuelOnArc_holds ⟨⟩) (complexity_bound_of_open ⟨⟩)

end SiegelEffective
