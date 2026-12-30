import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.FromGeometry
import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Main

theorem GeneralLinearForms.Descent.conclusionsOfTransfersAndPotential₂ : GeneralLinearForms.Descent.ConclusionsOfTransfersAndPotential :=
  GeneralLinearForms.Descent.conclusionsOfTransfersAndPotential_of_geometry fun _ _ _ _ _ f h a => by apply FormsAsCovers.Summit.Main.geometry <;> assumption
