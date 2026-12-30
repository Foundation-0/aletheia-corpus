import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.WithLatticeTheorem
import AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Main

namespace UnramifiedPlaces
open GeneralLinearForms

theorem automorphy_second (t : AdelicTransferComparison.Transfers) : NoTransfers.AutomorphyOverRat := PotentialAutomorphy.automorphy PotentialAutomorphy.lattice PotentialAutomorphy.CuspFormRigidity.s_rigid t

theorem potential_second (t : AdelicTransferComparison.Transfers) : Descent.Potential := potential_of_rigid PotentialAutomorphy.CuspFormRigidity.s_rigid t

theorem existence_second (t : AdelicTransferComparison.Transfers) (F : Type) [Field F] [NumberField F] : ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F :=
  existence_of_rigid PotentialAutomorphy.CuspFormRigidity.s_rigid t F

end UnramifiedPlaces
