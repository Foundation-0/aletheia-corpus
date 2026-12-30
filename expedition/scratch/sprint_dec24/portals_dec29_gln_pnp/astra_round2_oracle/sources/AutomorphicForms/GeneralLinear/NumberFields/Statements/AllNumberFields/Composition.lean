import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Main
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Corollaries.EveryNumberField
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Main
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Main
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.AsaiPoles

open NumberField RamanujanSelberg

namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent

variable (t : AdelicTransferComparison.Transfers) (pot : Potential)
include t pot

theorem core : Core := by
  have w := (AdelicTransferComparison.toBoth t).2
  obtain ⟨-, bare⟩ := seamedBare t
  have cy := FormsAsCovers.Close.cyclotomic
  have I2 : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  have : IsTotallyComplex GaussianRationalField := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) GaussianRationalField (by norm_num)
  have hG : A.Geo := fun _ _ _ _ _ f h a => by apply FormsAsCovers.Summit.Main.geometry <;> assumption
  exact toCore (fun K _ _ => ⟨(w ℚ K).1, ((bare ℚ).2.2.2.2 K).2⟩)
    (fun n hn f => hG GaussianRationalField n f hn (allowedExponents_of_halfIntegral_exponents GaussianRationalField I2.degree (G.tI (bare GaussianRationalField).1) n (by omega) f)) pot

theorem frame : Nonempty Frame4 := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  exact ⟨frame4 (core t pot) hE hA (fun E _ _ => (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some) hι.choose_spec.1 hι.choose_spec.2⟩

theorem base (K : Type) [Field K] [NumberField K] : Main.Everywhere K ∧
    ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α :=
  have e := ((conclusionsOfTransfersAndPotential₂ t pot).2.2.2 K).1
  ⟨e.2.2.1.1, e.2.1⟩

theorem model : ∃ M, Nonempty (RealPlace M) :=
  s_real s_usual s_mean (AdelicTransferComparison.toBoth t).2 (base t pot) fun K _ _ _ _ _ _ _ _ _ hE hA hι Λ => (((conclusionsOfTransfersAndPotential₂ t pot).2.2.2 K).2.1.1 hE hA hι Λ).1

theorem endRec : EndRec := (model t pot).elim fun M _ => Local.endRec M

theorem endTwisted : EndTwisted := (model t pot).elim fun M _ => (frame t pot).elim fun G =>
  glue wreathRulesAndCycleRepresentatives_holds tensorPower_ten_holds s_dec s_par s_cls s_sat Twisted.s_fac Twisted.s_inf s_cyc tensorInductionOfFunctorial_holds s_asai G M (liftingCondition M)

theorem asaiPoles : AsaiPoles := (model t pot).elim fun M _ => s_poles M (liftingCondition M)

theorem corollaries (K : Type) [Field K] [NumberField K] : Link.Corollaries K :=
  have h := ((conclusionsOfTransfersAndPotential₂ t pot).2.2.2 K).1
  AllFieldCorollaries.corollaries h.1 (AllFieldCorollaries.converse h.2.1)

theorem law (K : Type) [Field K] [NumberField K] : ST.AllRanks K ∧ ST.Exponents K :=
  have e := (conclusionsOfTransfersAndPotential₂ t pot).2.2.2 K
  ⟨ST.allRanks K e.1.1, (ST.steps K).2.2 e.1.1 fun _ _ _ _ _ _ _ h a j Λ => (e.2.1.1 h a j Λ).1⟩

theorem families : ArchUnique ∧ ∃ (M : Model) (A : ArchFamily), (∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) ∧
    Functorial M.fam ∧ FunctorialInf A ∧ TensorInf M.fam A ∧ AsaiInf M.fam A := by
  obtain ⟨M, ⟨P⟩⟩ := model t pot
  obtain ⟨G⟩ := frame t pot
  have h := liftingCondition M
  have fu : Functorial M.fam := functorial_of wreathRulesAndCycleRepresentatives_holds s_dec s_par s_cls s_sat Twisted.s_fac Twisted.s_inf G M
  have n := s_nat s_weil M P h
  obtain ⟨A, g, a⟩ := s_arch s_shifts (fun K _ _ => ((conclusionsOfTransfersAndPotential₂ t pot).2.2.2 K).2.2.2.1) M P h n
  have e : FunctorialInf A := s_exInf_of wreathRulesAndCycleRepresentatives_holds s_dec s_cls s_sat M P A h n g
  exact ⟨archimedeanParameterUniqueness_holds s_weil s_shifts fun K _ _ => (h.rules K).1, M, A, a, fu, e,
    s_signs_of wreathRulesAndCycleRepresentatives_holds (tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds) s_cyc (fun k _ _ g => ((M.ev k).1 g).2.2.2.1) M.fam A fu e⟩

theorem endArch : EndArch :=
  have ⟨u, M, A, h⟩ := families t pot
  ⟨u, M.fam, A, (liftingCondition M).isRec, h⟩

end GeneralLinearForms.MainTheorems₃
