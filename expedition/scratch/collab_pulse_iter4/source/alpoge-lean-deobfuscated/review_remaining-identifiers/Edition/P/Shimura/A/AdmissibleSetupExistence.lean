/- Reading edition
Proves that admissible Lie embedding setups exist for every symmetric family of matrices.
It does this by unpacking the general Lie-algebra model construction together with
auxiliary generator inputs.
-/

import P.Shimura.H.HermitianDomainModelStatements
import P.Shimura.L.LieAlgebraModelConstruction
import P.Shimura.M.MixedShimuraInputPackages

set_option autoImplicit false
namespace MixedShimura3.FinalAssembly.LieAlgebraModels
theorem chartData2 (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) : HasRationalLieModels := fun g r 𝔲 s =>
  let ⟨n, D, ρ, h1, h2, h3, h4, h5, h6⟩ := exists_lie_algebra_model a.l.hML2 a.l.hMatrixInput y.exists_representation_and_projection g r 𝔲
  ⟨n, D, ρ, h1, h2, h3, h4, h5, s, h6⟩
end MixedShimura3.FinalAssembly.LieAlgebraModels
