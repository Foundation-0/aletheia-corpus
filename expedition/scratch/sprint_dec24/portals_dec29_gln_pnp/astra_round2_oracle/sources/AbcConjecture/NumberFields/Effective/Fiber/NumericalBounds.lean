import AbcConjecture.NumberFields.Effective.Fiber.StatementImplications
import AbcConjecture.NumberFields.Effective.Fiber.PolynomialBounds

open scoped NNReal BigOperators
namespace AbcNumberFields.E.Fiber.FiberCurveBound.NumFromLemmas
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Fiber

theorem numFib_of_fiberLemmas : NumFibFromLemmas := by
  intro _hV _hW _hR hF
  obtain ⟨-, -, -, -, hFin, -, hRep, -, hJetProductMassStatement⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ hD hs hts
  obtain ⟨hk0, hkt⟩ := hk
  have ht0 : (0 : ℝ) ≤ t := by
    have h1 := hB.t_ge.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact NumAux2.core F S b C J t t a e p m s hN hB ht0 le_rfl ha hk0 hkt hH hρ hD hts
    (hJetProductMassStatement n S.κ _ _ S.κ_nonneg hI).2
    (hFin F S s hy hs).2.2.2
    (fun T hT hp => (hRep F S s a e p m T hn hαγ hL hy hR hI hk0 hp hs hT).1)

end AbcNumberFields.E.Fiber.FiberCurveBound.NumFromLemmas
