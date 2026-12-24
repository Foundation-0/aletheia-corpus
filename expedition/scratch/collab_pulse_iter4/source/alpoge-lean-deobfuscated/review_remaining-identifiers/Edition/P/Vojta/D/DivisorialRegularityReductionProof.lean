/- Reading edition
Fix generators at a prime q. At each height-one prime below q, divisorial regularity gives a coefficient
for the same tensor. If the tensor is nonzero, uniqueness lets the intersection criterion put the
coefficient in the localization at q. If there is no such prime, any global representation suffices.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

theorem divisorial_regularity_reduction : DivisorialRegularityReduction := by
  intro hHeightOneIntersection hDiv hCriterion hRepresentation11 k K _ _ _ _ n m A hA hBound ω hω q
  obtain ⟨y, hyMem, hgen⟩ := hA.2.2.2 q
  by_cases hex : ∃ p : PrimeSpectrum A, p ≤ q ∧ p.asIdeal.height = 1
  · have key : ∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 →
        ∃ h ∈ localizationSet A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD2 k n y : PluriForm2 k K n m) := by
      intro p hpq hp
      obtain ⟨O, hO, hODiv⟩ := hDiv k K n A hA hBound p hp
      have hreg := hω O hO
      rw [hODiv] at hreg
      exact hCriterion k K n m A q y hyMem hgen p hpq ω hreg
    obtain ⟨p₀, hp0LeQ, hp₀⟩ := hex
    obtain ⟨h, -, hh⟩ := key p₀ hp0LeQ hp₀
    by_cases hW : (PiTensorProduct.tprod K fun _ => wedgeD2 k n y : PluriForm2 k K n m) = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
      rw [hh, hW, smul_zero, Finset.univ_eq_empty, Finset.sum_empty]
    · have hmem : h ∈ localizationSet A q := by
        refine hHeightOneIntersection k K n A hA q h fun p hpq hp => ?_
        obtain ⟨h', hh', hSmulEq⟩ := key p hpq hp
        have heq : h' = h := smul_left_injective K hW (hSmulEq.symm.trans hh)
        exact heq ▸ hh'
      refine ⟨1, fun _ => h, fun _ _ => y, fun _ => hmem, fun _ _ i => hyMem i, ?_⟩
      rw [hh, Fin.sum_univ_one]
  · have hAllMem : ∀ z : K, z ∈ localizationSet A q := fun z =>
      hHeightOneIntersection k K n A hA q z fun p hpq hp => absurd ⟨p, hpq, hp⟩ hex
    obtain ⟨t, c, z, -, -, hrep⟩ := hRepresentation11 k K n m ω
    exact ⟨t, c, z, fun _ => hAllMem _, fun _ _ _ => hAllMem _, hrep⟩

end ArithmeticCore.V.SchemeSetting2
