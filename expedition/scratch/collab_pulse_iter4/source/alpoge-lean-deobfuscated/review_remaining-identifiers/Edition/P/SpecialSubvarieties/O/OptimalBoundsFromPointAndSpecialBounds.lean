/- Reading edition
Proves monotonicity of model and Lie algebra size bounds and combines pointwise complexity
estimates with special set counting and degree bounds to control optimal subvarieties.
-/

import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs

set_option autoImplicit false
noncomputable section
namespace ZilberPink3
open Siegel2 MixedShimura2 GrowthBounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem HasBoundedPresentation.mono {g r M R R' : ℕ} {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲} (h : HasBoundedPresentation D R) (l : R ≤ R') : HasBoundedPresentation D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
theorem size_at_most_mono2 {g r N N' : ℕ} {𝔥 : Lie (g + r)} (h : SizeAtMost2 𝔥 N) (l : N ≤ N') : SizeAtMost2 𝔥 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩

def LevelReductionAndKernelBounds : Prop := ∀ g M, logT 9 g M → ScaleAtLeast65536 M ∧ logT 7 g M ∧ ∀ r 𝔲 (D : AsympMonotone g r M 𝔲),
  F.Spec (siegelBlockMatrices g r) D.θ D.SpecialSet2 D.toFamily2 D.KernelTestBounds (seq2 M) ∧ ∀ R, layeredSizeAtMost g r M R → D.KernelTestBounds (siegelBlockMatrices g r) (E 9 R)

theorem optimal_bounds_of_point_and_special (hHeightAux28 : SquareMatrix3) (auxInput4 : LevelReductionAndKernelBounds) (pt : FinitenessFromHeightBounds) (dg : SpecialCountAndDegreeBounds) (all : BoundedFormProperty) : LiftedFinitenessCount := by
  intro g M lv r 𝔲 D R hAssumptions
  obtain ⟨bM, hModelSpec, s⟩ := auxInput4 g M lv
  have hContainsSpecialLinear : ScaleAtLeast65536 R := (bM.E 95).mono hAssumptions.1.1
  have hKernelBoundsMono : ∀ S N N', N ≤ N' → D.KernelTestBounds S N → D.KernelTestBounds S N' := fun S N N' l ⟨𝔥, T, a, b, c⟩ => ⟨𝔥, T, a, size_at_most_mono2 b l, c⟩
  have p := pt g M lv r 𝔲 D _ (hAssumptions.mono (le_E 1 R))
  beta_reduce at p
  rw [E_comp] at p
  have l : ∀ {k}, k ≤ 30 → E k R ≤ E (600 * ((g + r) ^ 2 + 2) + 1) R := fun h => E_mono_index (by omega) R
  have h := all _ _ _ _ _ _ _ _ _ R _ D.model (s r 𝔲 D).1 hContainsSpecialLinear (by simpa using hAssumptions.2.1) (le_E _ R)
    (hKernelBoundsMono _ _ _ (l (by norm_num)) ((s r 𝔲 D).2 R hAssumptions.1))
    (fun S ⟨𝔥, T, a, _, c⟩ => let ⟨N, b⟩ := (hHeightAux28 g r).1 𝔥; ⟨N, 𝔥, T, a, b, c⟩) hKernelBoundsMono (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) (l le_rfl)
      obtain ⟨a, b⟩ := dg g M hModelSpec r 𝔲 D R hAssumptions N
      refine ⟨a.trans u, fun S x y c => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, hKMem, hKSpec⟩, p2⟩, hPSpec⟩ := b S x y c
      exact ⟨P, p1, ⟨⟨k, hKMem.trans u, hKSpec⟩, p2⟩, hPSpec⟩) p
  rw [E_comp] at h
  intro μ hμ 𝒢 h𝒢 a d H ha
  obtain ⟨ω, a1, a2⟩ := h μ hμ 𝒢 h𝒢 a d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ ?_ (E_mono_index (by omega) R)), a2⟩
  obtain ⟨k, _, y, -, -, h⟩ := ha
  have : 0 ≤ Special2.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]

end ZilberPink3
