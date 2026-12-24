/- Reading edition
Constructs extended grid points from a monic polynomial bound over a transcendence basis,
building a top path and verifying membership through intertwining conditions on
submodules.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.G.GridEvaluationComponentExtraction
set_option autoImplicit false

namespace ProjectiveVarieties2.E

theorem extended_grid_point_exists : DirectionsIncluded → ArithmeticToolkit → ExtendedGridPoint := fun _ _ _ _ _ _ _ _ hd h =>
  ⟨GridCoefficientExtraction.eq_zero_of_eval_grid hd (GridCoefficientExtraction.le h), fun β => GridCoefficientExtraction.mem_hom_iff_intertwines hd h β fun z => Submodule.subset_span ⟨z, rfl⟩⟩

end ProjectiveVarieties2.E
