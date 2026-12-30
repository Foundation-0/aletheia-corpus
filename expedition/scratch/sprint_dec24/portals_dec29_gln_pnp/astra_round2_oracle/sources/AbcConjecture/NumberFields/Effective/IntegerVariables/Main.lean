import AbcConjecture.NumberFields.Effective.IntegerVariables.Assembly
import AbcConjecture.NumberFields.Effective.IntegerVariables.AddBoundedFunction
import AbcConjecture.NumberFields.Effective.IntegerVariables.Basic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Fano
import AbcConjecture.NumberFields.Effective.IntegerVariables.IndependentConfiguration
import AbcConjecture.NumberFields.Effective.IntegerVariables.IndependentBoxVariables
import AbcConjecture.NumberFields.Effective.IntegerVariables.UniformApproximationExistence
import AbcConjecture.NumberFields.Effective.IntegerVariables.UniformApproximationStability
import AbcConjecture.NumberFields.Effective.IntegerVariables.MatchingByRenaming
import AbcConjecture.NumberFields.Effective.IntegerVariables.RenamingKeepsAgreement
import AbcConjecture.NumberFields.Effective.IntegerVariables.Residues
import AbcConjecture.NumberFields.Effective.IntegerVariables.SmallProbability

namespace AbcNumberFields.E

theorem varTop : VarTop :=
  varTop_of AbcNumberFields.E.Var.confComp
    AbcNumberFields.E.Var.confSized
    AbcNumberFields.E.Var.confMv
    AbcNumberFields.E.Var.confOfOff
    AbcNumberFields.E.Var.offMap
    AbcNumberFields.E.Var.sizedPrLt
    AbcNumberFields.E.Var.confAdd
    AbcNumberFields.E.Var.freshExists
    AbcNumberFields.E.Var.freshConf
    AbcNumberFields.E.Var.offMv
    AbcNumberFields.E.Var.matchOn
    AbcNumberFields.E.Var.matchLaw
    AbcNumberFields.E.Var.sizedExistsMv
    AbcNumberFields.E.Var.confRes
    AbcNumberFields.E.Var.existsHat
    AbcNumberFields.E.Var.existsHatOn
    AbcNumberFields.E.Var.hatOff
    AbcNumberFields.E.Var.hatMv
    AbcNumberFields.E.Var.hatHom
    AbcNumberFields.E.Var.hatShr
    AbcNumberFields.E.Var.hatUnshr
    AbcNumberFields.E.Var.hatHLe
    AbcNumberFields.E.Var.offSymm
    AbcNumberFields.E.Var.offTrans
    AbcNumberFields.E.Var.hatMono
    AbcNumberFields.E.Var.hatComp
    AbcNumberFields.E.Var.confExistsMv

end AbcNumberFields.E
