/- Reading edition
Shows two complex points of an integrally closed extension that agree on the smaller
algebra and lie above β coincide, provided branch data stay uniformly separated across
distinct local components.
-/

import P.GeometricBounds.B.BranchMultiplicityAndNormalization

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem alg_hom_eq_of_branch_separation (dl : DiscriminantFacts) (hBranchSep : LocalBranchSeparation) {k d γ : ℕ} {A B : Subalgebra ℂ ℂ⸨X⸩} (i : A ≤ B)
    (hB : HasGapCount B γ) (hn : IsIntegrallyClosed B) (hk : 0 < k) {φ f : A} {u : WeightedPlaneAndMonicCoefficients k d} (hu : IsPlaneModel2 φ f u) {β : ℂ}
    (b : ℂ × ℂ → Fin k → ℂ) (h : Fin k → A)
    (hb : ∀ w : A →ₐ[ℂ] ℂ, (u.F (w φ)).Separable → ∀ a, b (w φ, w f) a = w (h a)) {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ u.separableRootLocus (ball β r \ {β}), ∀ z' ∈ u.separableRootLocus (ball β r \ {β}), z'.1 = z.1 →
      z' ∉ connectedComponentIn (u.separableRootLocus (ball β r \ {β})) z → c ≤ ‖b z' - b z‖)
    {x x' : B →ₐ[ℂ] ℂ} (hx : x (Subalgebra.inclusion i φ) = β)
    (he : x.comp (Subalgebra.inclusion i) = x'.comp (Subalgebra.inclusion i)) : x = x' := by
  by_contra hNonzero
  set ι := Subalgebra.inclusion i
  have hφ : IsMonicPole k (ι φ).1 := hu.1
  have hf : IsMonicPole (k + 1) (ι f).1 := hu.2.1
  have hq : residualTerm u.1 (ι φ) (ι f) = 0 := plane_relation_of_inclusion i hu.2.2.1
  obtain ⟨D, ⟨-, hD⟩, -⟩ := (dl B γ k _ _ hB hk hφ hf).1
  have hA : ∀ y : A, x (ι y) = x' (ι y) := fun y => DFunLike.congr_fun he y
  have hx' : x' (ι φ) = β := (hA φ).symm.trans hx
  have h₁ := (hBranchSep B γ k d _ _ u D β hB hk hφ hf hq hn hD).2.2 x hx x' hx' hNonzero (fun a => ι (h a)) (c / 2) (half_pos hc)
  obtain ⟨r, hr, w, w', h₀, hw, hw', hcc, hε⟩ := (hs.and h₁).exists
  have h₂ := hr _ hw _ hw' h₀ hcc
  refine absurd h₂ (not_le.2 ((pi_norm_lt_iff hc).2 fun a => ?_))
  have e : b (w (ι φ), w (ι f)) a = w (ι (h a)) := hb (w.comp ι) hw.2.1 a
  have e' : b (w' (ι φ), w' (ι f)) a = w' (ι (h a)) := hb (w'.comp ι) hw'.2.1 a
  rw [Pi.sub_apply, e, e']
  calc ‖w' (ι (h a)) - w (ι (h a))‖ = ‖(w' (ι (h a)) - x' (ι (h a))) - (w (ι (h a)) - x (ι (h a)))‖ := by
        rw [hA, sub_sub_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ < c / 2 + c / 2 := add_lt_add (hε a).2 (hε a).1
    _ = c := add_halves c

end ArithmeticCore.MilnorWood2.LaurentBasics
