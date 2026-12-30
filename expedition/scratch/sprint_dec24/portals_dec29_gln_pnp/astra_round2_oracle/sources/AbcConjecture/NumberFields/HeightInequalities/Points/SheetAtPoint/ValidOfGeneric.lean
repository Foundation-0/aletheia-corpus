import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.Generic
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointGeneric

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointGeneric

theorem validOfGeneric (hg : GenericVanishes) : ValidOfGeneric := by
  intro F γ σ K _ _ _ _ s r _ _ 𝒮 ρ c e x' ϑ' hT hmin hW0 hB hA hρ S' _ _ t ϑ hreg
  obtain ⟨hW, -, hne⟩ := hreg
  have hBs : ∀ l : σ ⊕ Fin r, evalRoot (algebraMap F S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    hne l (by rw [Sheet.coord, h, div_zero])
  have hx' : (fun l => evalRoot (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) ϑ' (𝒮.A l) /
      evalRoot (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : evalRoot (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) ϑ' (cleared 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [evalRoot_cleared _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := hg F γ (Fin s) K S' c _ ϑ' 𝒮.W _ hT 𝒮.monic hmin hW0 hgen t ϑ hW
    rw [evalRoot_cleared _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : evalRoot (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) ϑ'
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [evalRoot, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [evalAt]
    have h := hg F γ (Fin s) K S' c _ ϑ' 𝒮.W _ hT 𝒮.monic hmin hW0 hgen t ϑ hW
    simp only [evalRoot, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [Sheet.coord, div_eq_iff (hBs (.inl (e j))), evalRoot, evalRoot, sub_eq_zero.1 h]
    simp [evalAt, mul_comm]
end AbcNumberFields.Extra.Points.ComponentAtPointOf
