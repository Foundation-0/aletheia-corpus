import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.VarietiesStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers
import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Algebraicity
import AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.NumberFields
import AutomorphicForms.GeneralLinear.NumberFields.Motives.GammaFactors.Main
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.CohomologySignTheorem
import AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.Main02

namespace GeneralLinearForms.MainTheorems₃
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local

theorem isMotivicForm (r : Result) {K : Type} [Field K] [NumberField K] (c : ∀ R : Family, IsRec R → EpsilonFactors₂.Conductor K R) {j} {a : Sys K} : IsOfWeight j a → IsMotivicForm j a := by
  rintro ⟨Y, u, s, i⟩
  obtain ⟨⟨-, -, an, R₀, A, pa⟩, -⟩ := r
  choose L i using i
  obtain ⟨wa, e⟩ := (an.systems K).sat Y a ⟨u, s⟩
  obtain ⟨T, w⟩ := (an.riemann K).2.1 a L wa ⟨Y, s, fun τ => (i τ).1⟩
  obtain ⟨-, sph, uq⟩ := pa.parameters.2.2 K
  obtain ⟨Y', h', k⟩ := sph a wa
  refine ⟨Y, L, T, ⟨u, s⟩, i, s.mono fun v => e v _, w, fun R h => ⟨fun p t => ⟨h.char K p t Y a ⟨u, s⟩, fun v => h.factor K p t v a wa⟩,
    h'.2.mono fun v m p t o g x n d => (uq R h p t a wa g x).trans ((k p t v o _).1 m g x n d), ?_⟩⟩
  obtain ⟨b, b0, b1, μ, ε, q, m⟩ := c R h a Y ⟨u, s⟩
  exact ⟨b, b0, fun p t v o => (b1 p t v o).2, μ, ε, m _ T w, q⟩

theorem varieties (t : AdelicTransferComparison.Transfers) : Varieties where
  parameter := varietiesAreParameters
  algebraic := varietiesAreAlgebraic
  automorphic K _ _ := (joinVarietiesPotential t (potential t) K).imp_right fun h d c S s α x j l =>
    isMotivicForm (all_number_fields_of_transfers t) (fun R i => EpsilonFactors₂.conductor (AdelicTransferComparison.toBoth t).2 (base t (potential t)) R i K) (h d c S s α x j l)
  zeros := ⟨varietiesComplete, varietiesCompleteOver⟩
  gamma := hodgeFactors
  sign := EpsilonFactors₂.joinSign
  satoTate := ⟨ST.joinLawVarieties, ST.joinLawAt⟩

theorem all : AdelicTransferComparison.Transfers → Result ∧ Varieties := fun t => ⟨all_number_fields_of_transfers t, varieties t⟩

end GeneralLinearForms.MainTheorems₃
