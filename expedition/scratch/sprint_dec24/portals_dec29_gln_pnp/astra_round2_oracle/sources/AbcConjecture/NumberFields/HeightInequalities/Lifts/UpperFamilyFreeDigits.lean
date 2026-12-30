import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone

variable {p : ℕ} [Fact p.Prime] {W : ResData p}

private theorem uniform_digit_higherDigits_indep {j : ℕ} {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    Unif (dig p 0 ∘ L) ∧ Unif (hiD p j ∘ L) ∧ Indep (dig p 0 ∘ L) (hiD p j ∘ L) :=
  unif_pair_iff.1 (GradedStructure.unif_bij hL (bijective_digit_hiD j))

private theorem FZ_eq_box_lowDigit_highDigits {j : ℕ} {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    FZ W L = FZ W (dig p 0 ∘ L) ⊞₂ FZ W (hiD p j ∘ L) := by
  rw [← (varFiltration_pair (uniform_digit_higherDigits_indep hL).2.2).1]
  exact varFiltration_congr (fun _ _ e => (bijective_digit_hiD j).1 e) fun _ _ e => by simp only [pair, Function.comp, e]

private theorem upper_self {D : Digits W} {η l : ℝ} (L : Levels D η l) :
    ∀ j (E : NameSampleSpace → ZMod (p ^ j)), Unif E → upper L j j E = FZ W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show upper L 0 0 = L.G 0 from rfl, L.zero]
    exact ((varFiltration_congr (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (varFiltration_const ())).symm
  | j + 1, E, hE => by
    rw [FZ_eq_box_lowDigit_highDigits hE, ← upper_self L j _ (uniform_digit_higherDigits_indep hE).2.1]
    rfl

theorem upperSelf : UpperSelf := by
  intro p _ _ W _ j l η D L E hE
  exact upper_self L j E hE

end AbcNumberFields.E.LiftsP
