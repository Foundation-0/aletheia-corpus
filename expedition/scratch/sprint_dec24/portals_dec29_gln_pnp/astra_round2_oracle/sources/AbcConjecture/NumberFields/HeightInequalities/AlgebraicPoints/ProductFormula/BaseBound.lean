import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Descent

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcNumberFields.V AbcNumberFields.DegreeFree NumberField

namespace BaseOf

theorem calcOne_mono {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : CalcOne F ι κ n s k Q J) (hQ : Q ≤ Q₁) : CalcOne F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (UniformInequality.logHouse_nonneg₆ _)).trans ((h2 i).1.2 a)

theorem good_baseBound (B : ℕ → ℕ) : EffectiveHeightInequalities.Good (baseBound B) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold baseBound
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem le_baseBound (B : ℕ → ℕ) (k : ℕ) : B k ≤ baseBound B k := by
  unfold baseBound
  exact (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ k)).trans
    (Nat.le_add_left _ _)

end BaseOf

open BaseOf in
theorem baseOf : BaseOf := by
  intro hL B hB
  refine ⟨good_baseBound B, ?_⟩
  intro F _ _ ι κ _ _ n s k J h1 h2 h3 h4 h5 hJ
  have hk := le_baseBound B k
  exact calcOne_mono (hB F ι κ n s k J h1 h2 h3 h4 h5 (((hL F).2.1 _ _ hk).trans hJ)) hk

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
