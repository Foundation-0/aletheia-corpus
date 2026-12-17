/- Reading edition
Provides frame combinators that raise levels, conjoin statements, and push through
iteration. It also proves that several bound statements are monotone and subadditive in
the growth function.
-/

import P.SpecialSubvarieties.D.DiscriminantAndHeightComparisons
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialPoints.A.AckermannIterationScaleCalculus
import P.SpecialSubvarieties.H.HeightsDegreesAndHomogenization

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 MixedShimura3
open PureShimuraBounds2 (MonotoneWithAckermannLowerBound StrongGrowth hxPolar)
open PureShimuraBounds2.J (MonotoneInScale B)
abbrev AtIteratedScale := PureShimuraBounds2.J.AtIteratedScale
variable {m i : ℕ} {S : Scheme2} {X Y : (ℕ → ℕ) → Prop}
theorem up (h : AtIteratedScale m i X) (m' i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : AtIteratedScale m' i' X := fun _ g l => PureShimuraBounds2.J.AtIteratedScale.at h g l i' a b
theorem hAnalytic2 (h : AtIteratedScale m i X) (h' : AtIteratedScale m i Y) : AtIteratedScale m i fun F => X F ∧ Y F := fun F g l => ⟨h F g l, h' F g l⟩
theorem intStep (j : ∀ F, MonotoneWithAckermannLowerBound F → X F → Y (hxPolar F)) (h : AtIteratedScale m i X) : AtIteratedScale m (1 + i) Y := PureShimuraBounds2.J.AtIteratedScale.of_one_more_iteration fun F g l => j _ (PureShimuraBounds2.J.ground_iterated_scale g i) (h F g l)
theorem hJT {X Y : (ℕ → ℕ) → Scheme2 → Prop} (j : ZilberPinkAssembly X Y) (p : AtIteratedScale m i (TenVarPoly · S)) (h : AtIteratedScale m i (X · S)) : AtIteratedScale m (1 + i) (Y · S) :=
  PureShimuraBounds2.J.AtIteratedScale.of_one_more_iteration fun F g l => j _ S (p F g l) (h F g l)
theorem lo (M : MonotoneInScale Y) (k n : ℕ) (j : ∀ F, MonotoneWithAckermannLowerBound F → X F → Y (hxPolar^[k] (PureShimuraBounds2.integerLogHeight (hxPolar^[n] F)))) (h : AtIteratedScale m i X) (a : 6 ≤ m := by decide)
    (b : n + i ≤ 999 := by decide) : AtIteratedScale (m + 1) k Y :=
  PureShimuraBounds2.J.AtIteratedScale.integerLogHeight M k (i := n + i) (fun g => by rw [Function.iterate_add_apply]; exact j _ (PureShimuraBounds2.J.ground_iterated_scale g i) (h _ g le_rfl)) a b
theorem holds_of_height_nonneg : MonotoneInScale (uniformIntegralSizeFromHeight · S) := fun F G l h D R s y k _ ξ t p w => by
  have := h D R s y k ξ t p w
  have z : 0 ≤ MixedShimura2.Special2.ht ξ := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by simpa using w ∅ (by simp)) (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := k)))
  have hLogDiscrRatioNonneg : 0 ≤ MixedShimura2.Special2.logRootDiscriminant2 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l R)) (by positivity))
theorem monotone_subdatum_bound : MonotoneInScale (FieldExtensionHeightGap · S) := fun F G l h D R s A a y y' k₀ k _ _ b c d => (h D R s A a y y' k₀ k b c d).imp
  (fun ⟨U, N, u1, hLeMul3, hMemCover2, u4, hSz⟩ => ⟨U, N, u1, hLeMul3, hMemCover2, u4.trans (pow_le_pow_right₀ (by linarith) (l R)), hSz⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]) (l R)) _) (Nat.cast_nonneg _))
theorem monotone_level_bound : MonotoneInScale (HeightGapAlternative · S) := fun F G l h D R s A a y y' k _ ξ b c => (h D R s A a y y' k ξ b c).imp
  (fun ⟨U, N, u1, hLeMul3, hMemCover2, u4, hSz⟩ => ⟨U, N, u1, hLeMul3, hMemCover2, u4, hSz.trans (pow_le_pow_right₀ (by linarith) (l R))⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀ (by linarith) (l R)) _) (Nat.cast_nonneg _))
theorem parameter_poly_bound_mono (h0 : MixedShimura2.Special2.GlobalSections2) : MonotoneInScale (LiftedFinitenessCount · S) := fun F G l h g M lv a f R hLevel19 μ b 𝒢 c x d H e =>
  let ⟨ω, u, v⟩ := h g M lv a f R hLevel19 μ b 𝒢 c x d H e
  ⟨ω, u.trans (pow_le_pow_right₀ (by linarith [(ZilberPink3.P.degree_height_of_input h0 e).2.2, Nat.cast_nonneg (α := ℝ) d]) (l R)), v⟩
theorem monotone_parameter_bound : MonotoneInScale (boundedOptimalBounds · S) := fun F G l h g r M R b lv hLevel19 s δ V c =>
  let ⟨u, v, w⟩ := h g r M R b lv hLevel19 s δ V c
  ⟨u, v.trans (l _), fun W o i => let ⟨P, p1, ⟨⟨k, k1_2, k2⟩, p2⟩, hStep16⟩ := w W o i; ⟨P, p1, ⟨⟨k, k1_2.trans (l _), k2⟩, p2⟩, hStep16⟩⟩
end ShimuraComponentBounds.J
