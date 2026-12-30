module
public import AbcConjecture.NumberFields.IntegralCoordinates.ChangeOfTowers

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
namespace DLeWeightShiftAux
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

theorem deg_shift (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : Mon dep) :
    deg p (fun l => τ l + δ) a = deg p τ a + δ * deg p 1 a := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

end DLeWeightShiftAux

open AbcFoundations.WittJets.WittPolynomials in
theorem dLe_weight_shift : DLeWeightShift := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [mem_dLe] at h1 h2 ⊢
  intro a ha
  have e1 : deg p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : deg p τ a ≤ γ := h2 a ha
  rw [DLeWeightShiftAux.deg_shift]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]

end AbcNumberFields
