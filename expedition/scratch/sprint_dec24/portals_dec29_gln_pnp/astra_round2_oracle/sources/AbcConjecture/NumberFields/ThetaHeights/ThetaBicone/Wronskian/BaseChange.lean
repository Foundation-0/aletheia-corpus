module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.BracketIntegral

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def wedgeAlternatingMap : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def wedgeMap : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (wedgeAlternatingMap L K L' K')

private lemma wedgeMap_ιMulti (v : Fin g → Ω[K⁄L]) :
    wedgeMap L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [wedgeMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma wedgeMap_smul (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    wedgeMap L K L' K' (k • x) = algebraMap K K' k • wedgeMap L K L' K' x := by
  rw [map_smul, algebraMap_smul]

private lemma wedgeMap_kaehlerWronskian (f : Fin (g + 1) → K) :
    wedgeMap L K L' K' (kaehlerWronskian L f) =
      kaehlerWronskian L' (fun j => algebraMap K K' (f j)) := by
  simp only [kaehlerWronskian, map_sum, wedgeMap_smul, wedgeMap_ιMulti, KaehlerDifferential.map_D,
    map_mul, map_pow, map_neg, map_one]

private lemma wedgeMap_formIn [NumberField L] (m : TopFormModel L K g) :
    wedgeMap L K L' K' (m.formIn L K) = m.formIn L' K' := by
  rw [TopFormModel.formIn, TopFormModel.formIn, wedgeMap_smul, wedgeMap_ιMulti]
  simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

end Transport

theorem wronskianBaseChange_holds : WronskianBaseChange := by
  intro g L K _ _ _ _ m L' _ _ _ K' _ _ _ _ _ _ f e h
  rw [← wedgeMap_kaehlerWronskian L K L' K', h, wedgeMap_smul, wedgeMap_formIn]

end AbcNumberFields.ThetaHeights
