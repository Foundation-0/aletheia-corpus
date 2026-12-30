import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Steps
import AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields
import AutomorphicForms.GeneralLinear.EveryPlace.Theorem

open RamanujanSelberg

namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

theorem auxiliary_assembly_step_holds : Mns := dirichletMeanRulesImplication_holds s_chr
theorem degs : Degs := s_deg auxiliary_assembly_step_holds
theorem allFieldsUnramifiedCharacterRules_holds : AllFieldsUnramifiedCharacterRules := s_chr
theorem was : Was := cuspidalSumRulesImplication_holds auxiliary_assembly_step_holds s_chr
theorem indM : InducedDirichletMeans := inducedMeansImplication_holds auxiliary_assembly_step_holds degs
theorem waP : WaP := distinctTwistsImplication_holds auxiliary_assembly_step_holds s_chr was
theorem chi : Chi := s_chi degs s_chr was
theorem mem : Mem := s_mem auxiliary_assembly_step_holds
theorem uqA : SystemUniquenessAllFields := uniquenessAllFieldsImplication_holds s_chr indM waP (separationAllFieldsImplication_holds degs s_chr (separatingFamilyImplication_holds s_fg))
theorem spl : TemperedAndSplit := s_split s_uni auxiliary_assembly_step_holds degs s_dec.2 (s_ad s_dec.1 s_dec.2) (s_abel auxiliary_assembly_step_holds degs)
theorem unr (k : Type) [Field k] [NumberField k] : Main.Unramified k := (GeneralLinearForms.main.1.2 k).1
theorem fl (k : Type) [Field k] [NumberField k] : AllRanksTemperedAE k := (GeneralLinearForms.main.1.2 k).2.1
theorem wbc {K : Type} [Field K] [NumberField K] (h : BaseChangeExists ℚ K) : WeakBaseChange ℚ K := fun f _ =>
  (h f).imp fun _ hY => .of_forall hY.2.2.1

end GeneralLinearForms.Descent
