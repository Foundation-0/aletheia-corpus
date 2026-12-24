/- Reading edition
Proves invariance of a weighted combination under a coordinate shear by splitting off two
lines and applying the shifted weight inequalities.
-/

import P.NumberFields.T.TaggedBasisAndOrbitLineTransportPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace DigitShearCompatibility

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem box_translation_interchange {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.coneGenerators n E) x) (hx' : Cone (S.coneGenerators n E) x') (hy : Cone (S.coneGenerators n E') y)
    (hy' : Cone (S.coneGenerators n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := nondegenerate_pair_iff.1 hE
  have sub := (S.generator_cone_flat_polar_fixed h₁).2
  have sub' := (S.generator_cone_flat_polar_fixed h₂).2
  exact (indep_product_formulas ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem shift_shift_equiv_shift_add (hγ : isWindowWeight p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : DigitCombination.TaggedSlotIndex κ (S.joinedRays γ n a) (S.joinedRays γ n b)) (s' : DigitCombination.TaggedSlotIndex κ (S.joinedRays γ n a') (S.joinedRays γ n b')) :
    DigitCombination.TaggedSlotIndex κ (S.joinedRays γ n (a + a')) (S.joinedRays γ n (b + b')) := fun E E' hE => by
  have hScaled := DigitCombination.nondegenerate_shear2 hE κ
  obtain ⟨h₁, h₂, -⟩ := nondegenerate_pair_iff.1 hE
  have h₃ := (nondegenerate_pair_iff.1 hScaled).1
  have m := fun {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) => S.line_family_mem_cone hγ hE
  rw [S.line_family_add hγ h₃, S.line_family_add hγ h₁, S.line_family_add hγ h₂, box_translation_interchange S hScaled (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    box_translation_interchange S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem joinedRays_shift_of_tail_le (hγ : isWindowWeight p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, level2 a (k + i) ≤ level2 b k) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ i * χ) (S.joinedRays γ n a) (S.joinedRays γ n b) := by
  have single : ∀ (j : Fin n) t E, Uniform2 E →
      S.joinedRays γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.line_family_single_support hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine DigitCombination.tail_dominance_induction (ι := Unit) i
    (P := fun A B => DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ i * χ) (S.joinedRays γ n fun k => A ((), k))
      (S.joinedRays γ n fun k => B ((), k)))
    (fun A B A' B' s s' => shift_shift_equiv_shift_add S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.line_family_zero γ _).trans (S.line_family_zero γ _).symm)
  · have gen := (S.generator_digit_relation_pow_mul hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.generator_zero_level hγ hE]
    exact (S.line_family_zero γ E).trans (MetricCone.smul_zero2 t).symm
  · exact ((S.generator_digit_relation_pow_mul hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem combination_eq_two_joined_rays_box_sum (hγ : isWindowWeight p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.primePowerCombination γ n E a = (S.joinedRays γ n (fun j => a (α, j)) (E α) ⊞₂ S.joinedRays γ n (fun j => a (β, j)) (E β)) ⊞₂
      coneSum ((Finset.univ.erase α).erase β) fun δ => S.joinedRays γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.exists_common_flat_orthogonal_cone hE
  flat.finsetBoxSum_split_pair (u := fun δ => S.joinedRays γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.line_family_mem_cone hγ ((nondegenerate_family_iff.1 hE).1 δ) _)

end DigitShearCompatibility

theorem digit_shear_compatibility : DigitShearCompatibility := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := isWindowWeight_identityIndicator (p := p) hU.measurableSet hI
  have hNondegUpdate : Uniform2 fun ω δ => Function.update E α (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using DigitCombination.nondegenerate_update_of_injective hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [DigitShearCompatibility.combination_eq_two_joined_rays_box_sum S hγ hNondegUpdate e, DigitShearCompatibility.combination_eq_two_joined_rays_box_sum S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, DigitShearCompatibility.joinedRays_shift_of_tail_le S hγ i χ hl _ _ (DigitCombination.nondegenerate_fin_two_iff_pair hE e)]
  refine congrArg _ (finsetBoxSum_congr fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end ArithmeticCore.NumberFields.AuxiliaryEstimates
