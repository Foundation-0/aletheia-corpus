/- Reading edition
Derives Lie correspondence equations from orbit equations and proves a size bound for grid
sets at tower level nine from imported inputs.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.MixedShimura.P.PairedLieAlgebraGeneratorBounds
import P.SpecialSubvarieties.C.ConjugateCountAndSpanSizeBounds

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem pair2 (h : BoundedLieOrbitEquations) : BoundedLieCorrespondenceEquations := S.paired_lie_bounds_of_inputs (optimal_lie_block_assembly ⟨⟩) (optimal_infinitesimal_action_minors ⟨⟩) (optimal_component_count ⟨⟩) uniformThetaBounds_holds h

theorem size (g M r : ℕ) (𝔲 : MixedShimura2.Sub r) (D : MixedShimura2.AsympMonotone g r M 𝔲) (R : ℕ) (l : logT 9 g M) (f : layeredSizeAtMost g r M R) :
    D.KernelTestBounds (MixedShimura2.siegelBlockMatrices g r) (GrowthBounds.E 9 R) :=
  MixedShimura2.ParabolicLieAlgebraBounds.kernel_test_bounds_grid (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) D (f.hundred_le_lam l).1 (f.hundred_le_lam l).2.1 (f.hundred_le_lam l).2.2.1

end ZilberPink3.J
