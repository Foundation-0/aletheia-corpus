import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromLocalConstants
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Theorem

theorem GeneralLinearForms.MainTheorems₃.result (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (pot : GeneralLinearForms.Descent.Potential) : GeneralLinearForms.MainTheorems₃.Result :=
  GeneralLinearForms.MainTheorems₃.result_of t pot (GeneralLinearForms.EpsilonFactors₂.equal (GeneralLinearForms.AdelicTransferComparison.toBoth t).2 (GeneralLinearForms.MainTheorems₃.base t pot))
