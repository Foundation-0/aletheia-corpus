import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.ArtinFunctoriality
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.ArtinCuspidality
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.LocalBaseChange
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.LocalInduction
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.IntegralConductorEquations
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem
import AutomorphicForms.GeneralLinear.EveryPlace.Theorem

open NumberField RamanujanSelberg

namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent

theorem analytic (t : AdelicTransferComparison.Transfers) : Analytic :=
  have w := (AdelicTransferComparison.toBoth t).2
  have ⟨lap, b⟩ := seamedBare t
  ⟨fun K _ _ => s_lr K (G.ur (b K).1), lap, fun K _ _ => ⟨(b K).1, (b K).2.1⟩, fun K _ _ => have y := whole (b ℚ).1 K (G.ur (b K).1) (w ℚ K).1; ⟨(b K).2.2.1, y.1, y.2.1, y.2.2.1 (b K).1.2.2.1⟩,
    fun K E _ _ _ _ _ => (b K).2.2.2.2 E⟩

theorem parametric (t : AdelicTransferComparison.Transfers) (pot : Potential) : ∃ (R : Family) (A : ArchFamily), Parametric R A := by
  have o := analytic t
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  obtain ⟨M, ⟨P⟩⟩ := model t pot
  obtain ⟨G⟩ := frame t pot
  have e := (conclusionsOfTransfersAndPotential₂ t pot).2.2.2
  have h := liftingCondition M
  have fu : Functorial M.fam := functorial_of wreathRulesAndCycleRepresentatives_holds s_dec s_par s_cls s_sat Twisted.s_fac Twisted.s_inf G M
  have n := s_nat s_weil M P h
  obtain ⟨A, g, a⟩ := s_arch s_shifts (fun K _ _ => (o.riemann K).2.1) M P h n
  have fi : FunctorialInf A := s_exInf_of wreathRulesAndCycleRepresentatives_holds s_dec s_cls s_sat M P A h n g
  have sg := s_signs_of wreathRulesAndCycleRepresentatives_holds (tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds) s_cyc (fun k _ _ g => ((M.ev k).1 g).2.2.2.1) M.fam A fu fi
  obtain ⟨R₀, -, u⟩ := Local.endRec M
  exact ⟨M.fam, A, {
    parameters := ⟨h.isRec, archimedeanParameterUniqueness_holds s_weil s_shifts fun K _ _ => (h.rules K).1, fun K _ _ => ⟨a K, h.sph K, fun R' i p s γ w x hx =>
      ((u K).2.2.2 R' i p s γ w x hx).trans ((u K).2.2.2 _ h.isRec p s γ w x hx).symm⟩⟩
    conductor := EpsilonFactors₂.conductor (AdelicTransferComparison.toBoth t).2 (base t pot) _ h.isRec
    group := ⟨L, _, ‹_›, Θ, Z, N, ι, hE, hA, hι⟩
    localTransfers := fun K E _ _ _ _ _ => ⟨localInduction M P A h n g a fu fi K E, localBaseChange M P A h n g a fu fi K E⟩
    strongArtin := fun K _ _ => strongArtin fu fi (o.riemann K).2.1 (o.riemann K).2.2.1 fun N _ _ _ _ => cuspidal t pot K N
    quarter := quarter fu fi (fun E _ _ _ => (o.transfers ℚ E).2) (e ℚ).2.1.2.2.1 (e ℚ).1.1
    covers := fun K _ _ => ⟨(e K).1.1, (e K).1.2.1, (e K).2.1.1, corollaries t pot K⟩
    functoriality := ⟨fu, fi, fun K _ _ => ⟨(e K).2.2.1, (e K).2.1.2.1, s_liftsRec M h.rules h.named h.well h.good K (h.sph K), lGroupLifts_exact_at_finite_places M h.rules h.well K⟩⟩
    asai := ⟨sg.1, sg.2, s_poles M h⟩
    grandRiemann := fun K _ _ => ⟨(e K).1.2.2.2.1.2.1, (e K).2.2.2.2.2.2⟩
    satoTate := law t pot
    artinType := fun K _ _ => artinType fu fi (fun E _ _ _ => (o.transfers K E).2) (e K).2.1.2.2.1 (e K).2.1.2.2.2 }⟩

theorem result₀ (t : AdelicTransferComparison.Transfers) (pot : Potential) : PartialAllNumberFieldsTheorem := ⟨GeneralLinearForms.main.1, ST.joinTwo, analytic t, parametric t pot⟩

theorem result_of (t : AdelicTransferComparison.Transfers) (pot : Potential) (eq : ∀ R : Family, IsRec R → ∀ (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K],
    EpsilonFactors₂.Local K ∧ EpsilonFactors₂.Iwahori K ∧ EpsilonFactors₂.Product K ∧ EpsilonFactors₂.Equal K R) : Result := by
  obtain ⟨M, -⟩ := model t pot
  have e := eq _ (liftingCondition M).isRec
  refine ⟨result₀ t pot, fun K _ _ _ => ⟨(e K).1, (e K).2.1, (e K).2.2.1⟩, fun R K _ _ _ i => (eq R i K).2.2.2, fun K _ _ => (corollaries t pot K).claims fun L _ _ Θ hE α r => ?_⟩
  have := Main.Top.s_Ra_adelesLocallyCompact K
  exact hasEquation M ((analytic t).riemann K).2.1 (e K).2.2.1 (e K).2.2.2 (((base t pot K).2 L Θ hE α).1 r)

end GeneralLinearForms.MainTheorems₃
