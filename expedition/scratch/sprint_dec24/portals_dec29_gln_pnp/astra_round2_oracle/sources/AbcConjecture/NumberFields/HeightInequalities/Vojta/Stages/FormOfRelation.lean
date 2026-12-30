module
public import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.LemmaStatements

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Stages
open MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)

namespace FormOfRelation

theorem logHouse_zero_eq_zero₃ {F : Type} [Field F] [NumberField F] : lh (0 : 𝓞 F) = 0 := by
  simp [lh, NumberField.house]

theorem coeff_sum_mon {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (hmon : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hmon.ne hi]
  · simp

theorem coeff_sum_mon_of_ne {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ) (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end FormOfRelation

open FormOfRelation in
theorem formOfRelation : FormOfRelation := by
  intro σ μ _ κ mon hmon hdeg F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← coeff_sum_mon mon hmon c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (hdeg b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [coeff_sum_mon mon hmon c b]
      exact hc b
    · push Not at ha
      rw [coeff_sum_mon_of_ne mon c a ha, logHouse_zero_eq_zero₃]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end AbcNumberFields.Extra.Vojta.Stages
