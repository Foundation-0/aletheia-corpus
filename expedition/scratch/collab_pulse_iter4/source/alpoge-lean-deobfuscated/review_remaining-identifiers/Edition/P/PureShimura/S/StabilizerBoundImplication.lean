/- Reading edition
Establishes the main implication for geometric point stabilizer bounds by applying an
assembly lemma to a helper predicate under the algebra projection hypotheses.
-/

import P.PureShimura.D.DenominatorAndRationalSpanFacts
import P.PureShimura.G.GaloisFieldCompositumLemmas

set_option autoImplicit false
namespace PureShimura2.PadicLevelBounds.CellAssignment
theorem stabilizer_bound_implication : GeometricPointStabilizers.SimpleStabilizerAssembly := stabilizers_of_galois_fixed fun _ _ _ => CayleyChart.hPartitionFixed
end PureShimura2.PadicLevelBounds.CellAssignment
