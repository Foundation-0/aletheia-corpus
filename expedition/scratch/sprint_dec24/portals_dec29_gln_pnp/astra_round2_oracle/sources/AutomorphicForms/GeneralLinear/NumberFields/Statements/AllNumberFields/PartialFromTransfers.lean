import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromLocalConstants
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Main

theorem GeneralLinearForms.MainTheorems₃.potential (t : GeneralLinearForms.AdelicTransferComparison.Transfers) : GeneralLinearForms.Descent.Potential := UnramifiedPlaces.potential_second t

theorem GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers : GeneralLinearForms.AdelicTransferComparison.Transfers → GeneralLinearForms.MainTheorems₃.PartialAllNumberFieldsTheorem := fun t => GeneralLinearForms.MainTheorems₃.result₀ t (GeneralLinearForms.MainTheorems₃.potential t)
