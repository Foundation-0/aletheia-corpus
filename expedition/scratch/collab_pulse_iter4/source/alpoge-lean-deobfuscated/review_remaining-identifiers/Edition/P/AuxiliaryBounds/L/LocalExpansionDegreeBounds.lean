/- Reading edition
Shows that the integral basis has as many elements as the field degree and that several
cover and degree conditions hold for all sufficiently large parameters by summing
Galois-conjugate constants.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.ZeroEstimates.S.SmallIdealGeneratorsAndRepresentatives
public import P.ZeroEstimates.I.IntegralBasisHouseBounds
public import P.ZeroEstimates.B.BalancedIdealElementsInNumberFields

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open NumberField
namespace ZeroEstimates.Field

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem card_index_eq_finrank3 : (Fintype.card h.D : ℝ) = (Module.finrank ℚ L : ℝ) := by
  rw [Module.finrank_eq_card_basis h.b]

theorem exists_idealCoverBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.idealCoverBound supportedSet := by
  classical
  choose C hCPos11 hC using fun τ : L ≃ₐ[ℚ] L => exists_small_coord_rep_mod_ideal L (h.galoisConjugateBasis τ)
  refine ⟨∑ τ, C τ, fun supportedSet hOneLeScale12 τ 𝔞 hNeBot4 x => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hC τ 𝔞 hNeBot4 x
  refine ⟨y, hy, fun j => (hyb j).trans ?_⟩
  rw [card_index_eq_finrank3]
  gcongr
  exact (Finset.single_le_sum (fun τ _ => (hCPos11 τ).le) (Finset.mem_univ τ)).trans hOneLeScale12

theorem exists_houseCoordComparable : ∃ c : ℝ, ∀ supportedSet ≥ c, h.houseCoordComparable supportedSet := by
  classical
  choose c hc0 hc using fun τ : L ≃ₐ[ℚ] L => exists_basis_coord_le_mul_house (L := L) (h.galoisConjugateBasis τ)
  set K : (L ≃ₐ[ℚ] L) → ℝ := fun τ => c τ + ∑ j, house ((h.galoisConjugateBasis τ j : 𝓞 L) : L) with hK
  have hHouseSumNonneg : ∀ τ, 0 ≤ ∑ j, house ((h.galoisConjugateBasis τ j : 𝓞 L) : L) := fun τ =>
    Finset.sum_nonneg fun j _ => house_nonneg _
  have hK0 : ∀ τ, 0 ≤ K τ := fun τ => add_nonneg (hc0 τ) (hHouseSumNonneg τ)
  refine ⟨∑ τ, K τ, fun supportedSet hOneLeScale12 τ a => ⟨fun j => ?_, ?_⟩⟩
  · have hKc : K τ ≤ supportedSet := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans hOneLeScale12
    have hcc : c τ ≤ supportedSet := le_trans (by simp only [hK]; linarith [hHouseSumNonneg τ]) hKc
    exact (hc τ a j).trans (mul_le_mul_of_nonneg_right hcc (house_nonneg _))
  · have hKc : K τ ≤ supportedSet := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans hOneLeScale12
    have hHouseSumLe : ∑ j, house ((h.galoisConjugateBasis τ j : 𝓞 L) : L) ≤ supportedSet :=
      le_trans (by simp only [hK]; linarith [hc0 τ]) hKc
    have ha : (h.galoisConjugateBasis τ).equivFun.symm (fun j => (h.galoisConjugateBasis τ).repr a j) = a :=
      (h.galoisConjugateBasis τ).equivFun.symm_apply_apply a
    have h1 := house_basis_equivFun_symm_le (L := L) (h.galoisConjugateBasis τ) (fun j => (h.galoisConjugateBasis τ).repr a j)
    rw [ha] at h1
    refine h1.trans ?_
    calc ∑ j, |((h.galoisConjugateBasis τ).repr a j : ℝ)| * house ((h.galoisConjugateBasis τ j : 𝓞 L) : L)
        ≤ ∑ j, |((h.galoisConjugateBasis τ).repr a j : ℝ)| * supportedSet := by
          gcongr with j
          exact (Finset.single_le_sum (fun i _ => house_nonneg ((h.galoisConjugateBasis τ i : 𝓞 L) : L))
            (Finset.mem_univ j)).trans hHouseSumLe
      _ = supportedSet * ∑ j, (|(h.galoisConjugateBasis τ).repr a j| : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem exists_shortGeneratorBound : ∃ (m0 : ℕ) (c : ℝ), 0 < m0 ∧ ∀ supportedSet ≥ c, h.shortGeneratorBound supportedSet m0 := by
  obtain ⟨c, C, hc, hC, hS⟩ := exists_balanced_ideal_element L
  refine ⟨Nat.factorial ⌈C⌉₊, C + c⁻¹, Nat.factorial_pos _, fun supportedSet hOneLeScale12 𝔞 hNeBot4 => ?_⟩
  obtain ⟨π, hπ, -, hb, 𝔪, hIdealSpec, -, hdvd⟩ := hS 𝔞 hNeBot4
  refine ⟨π, hπ, 𝔪, hIdealSpec, Ideal.le_of_dvd hdvd, fun φ => ?_⟩
  obtain ⟨h1, h2⟩ := hb φ
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  rw [card_index_eq_finrank3]
  refine ⟨h2.trans ?_, ?_⟩
  · gcongr; linarith
  · have h3 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ c⁻¹ * ‖φ (π : L)‖ := by
      rw [le_inv_mul_iff₀ hc]; exact h1
    exact h3.trans (by gcongr; linarith)

end LocalExpansionData

end ZeroEstimates.Field
