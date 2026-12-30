import AbcConjecture.NumberFields.GridTemplates.Stages
import AbcConjecture.NumberFields.SizeFunction.GridTerms

noncomputable section
namespace AbcNumberFields.BlockC.Gridded
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord)

theorem mem_wordSpace_sups_iff {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : PolynomialsDegreeLT p dep (JetTheory.Kb p) N} (x₀ : LatticeWord (Letter ι V)) (l : List (LatticeWord (Letter ι V))) :
    q ∈ WordSpace₂ p dep N y (LatticeWord.sups x₀ l) ↔ q ∈ WordSpace₂ p dep N y x₀ ∧ ∀ w ∈ l, q ∈ WordSpace₂ p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ WordSpace₂ p dep N y a ⊓ WordSpace₂ p dep N y (LatticeWord.sups x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [Size]

theorem Aw_largeGrid_le_Aw_grid {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ} (i : Fin s) :
    WordSpace₂ p (templateDepth ι κ φ n s) N y (BlockC.Gam κ n i) ≤ WordSpace₂ p (templateDepth ι κ φ n s) N y (Gam κ n i) := by
  intro q hq
  unfold BlockC.Gam at hq
  unfold Gam
  rw [mem_wordSpace_sups_iff] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨toLarge g, by simp, rfl⟩)

theorem c9y : C9Y := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3 c4 c5 c6 z ρ u p _ N y' hρ hy i B A DA h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized.c9y h ι κ φ n s k c1 c2 c3 c4 c5 c6 z ρ u p N y' hρ hy i B A DA h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (Aw_largeGrid_le_Aw_grid i) _ hA⟩

theorem uniformizerPowMem_holds₂ : UniformizerPowMem := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3 c4 c5 c6 z ρ u p _ N y' hu hy i f gg E A DA h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized.uniformizerPowMem_holds₃ h ι κ φ n s k c1 c2 c3 c4 c5 c6 z ρ u p N y' hu hy i f gg E A DA h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (Aw_largeGrid_le_Aw_grid i) _ hA⟩

theorem taylorExpansionAtCopy_holds₂ : TaylorExpansionAtCopy := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3 c4 c5 c6 z ρ u p _ N y' hy i C A DC DA h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ := Sized.taylorExpansionAtCopy_holds₃ h ι κ φ n s k c1 c2 c3 c4 c5 c6 z ρ u p N y' hy i C A DC DA h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, Aw_largeGrid_le_Aw_grid i hA⟩

end AbcNumberFields.BlockC.Gridded
