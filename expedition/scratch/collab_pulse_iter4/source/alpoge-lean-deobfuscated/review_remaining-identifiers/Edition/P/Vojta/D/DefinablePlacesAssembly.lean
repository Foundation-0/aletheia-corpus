/- Reading edition
Combines curve, logic, function, place, and representation hypotheses to show that places
attached to definable curve families can be uniformly defined, with zero and valuation
conditions handled case by case.
-/

import P.Vojta.D.DefinablePlaceFamilyExtensions
noncomputable section
namespace ArithmeticCore.Vojta
open ValuedFunctionFields PlaceFamilyExtensions

theorem definable_places_holds : DefinablePlacesStatement := by
  intro L dl auxL pl fd rep rel kl
  constructor
  · intro Γ C Q φ hc hQ hφ
    obtain ⟨n, hnPos11, hn⟩ := hc.1
    obtain ⟨e, hePoly, he⟩ := hφ.1
    have hShiftChain8 : ShiftChainCondition fun π => e π + (n π + 1) ^ 2 := hePoly.add ((hnPos11.add (.const 1)).pow (.const 2))
    refine UniformlyDefinable.congr (R := fun π x => ∃ y : Bool × ℕ × ℕ → ℂ,
        φ π x = (C π x).rationalEval (e π + (n π + 1) ^ 2) y ∧ (Q π x).OrderAtLeast3 1 ((C π x).rationalEval (e π + (n π + 1) ^ 2) y))
      (dl.forallFunction fun Γ' ρ a ha => ?_) fun π x => ⟨fun h => ?_, fun ⟨y, hy, h⟩ => hy ▸ h⟩
    · exact dl.and (kl.eq (hc.pull ρ) (hφ.pull ρ) (kl.el (hc.pull ρ) (hShiftChain8.comp ρ.components2) ha))
        (dl.subst (R := fun π x y => (Q (ρ.par π) (ρ.pt x)).OrderAtLeast3 1
          ((C (ρ.par π) (ρ.pt x)).rationalEval (e (ρ.par π) + (n (ρ.par π) + 1) ^ 2) y))
          (UniformlyDefinable.pull hQ ((ρ.liftWithNat (hShiftChain8.comp ρ.components2)).adjoinCoordinates fun _ => Bool × ℕ × ℕ)) ha)
    · obtain ⟨y, hy⟩ := (rep (C π x) (n π) (hn π x)).2 (φ π x) _ (Nat.add_le_add_right (he π x) _)
      exact ⟨y, hy, hy ▸ h⟩
  · intro Γ C W R hc hW hR
    obtain ⟨n, hnPos11, hn⟩ := hc.1
    obtain ⟨g, tg, hg⟩ := kl.inverse4 hc
    have hShiftChain8 : ShiftChainCondition fun π => rationalTestDegree (g π) (n π) :=
      (tg.add (.const 1)).add ((hnPos11.add (.const 1)).pow (.const 2))
    have h := exists_place_family_coefficients (W := W) fd rep hn hg
    refine UniformlyDefinable.congr (dl.existsFiber (Y := liftedPlaceFamily Γ C W) (W := placeCoefficientIndex Γ W) (r := prob Γ C W _) (h := h)
      (R := fun π x a => R π x (ULift.down a)) ?_ ?_)
      fun π x => ⟨fun ⟨Q, hQ⟩ => ⟨⟨Q⟩, hQ⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
    · refine UniformlyDefinable.congr (Γ := Γ.adjoinCoordinates (placeCoefficientIndex Γ W)) (R := fun π x => ∀ w : W π, ∃ P : Place5 ℂ (C π x.1).K, ∀ Q,
          Q.OrderAtLeast3 1 ((C π x.1).rationalEval (rationalTestDegree (g π) (n π)) fun m => x.2 (w, m)) ↔ Q = P)
        (dl.forallIndex hW fun Γ' ρ j => ?_) fun π x => ⟨fun ⟨a, ha⟩ w => ⟨_, ha w⟩, fun hx => ?_⟩
      · exact definable_unique_zero_place L dl auxL fd rep rel kl ((hc.pull (Hom.adjoinProj Γ _)).pull ρ)
          (kl.el ((hc.pull (Hom.adjoinProj Γ _)).pull ρ) (hShiftChain8.comp ρ.components2)
            (definableFamily_reindex ((dl.var (placeCoefficientIndex Γ W)).pull ρ) fun π m => (j π, m)))
      · choose P hP using hx
        exact ⟨⟨P⟩, hP⟩
    · exact hR _ (Hom.extProj Γ _ _ _ h) _ (definable_extended_place_family dl auxL rel kl hc hShiftChain8 h)

end ArithmeticCore.Vojta
