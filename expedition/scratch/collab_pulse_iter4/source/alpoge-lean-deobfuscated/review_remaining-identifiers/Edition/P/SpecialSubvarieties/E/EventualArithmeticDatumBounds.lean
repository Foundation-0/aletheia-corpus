/- Reading edition
Establishes eventual bounds on rational heights, datum size and arithmetic subgroup index,
then combines embedding and auxiliary hypotheses to obtain the stated arithmetic
conclusion.
-/

import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds
import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas

set_option autoImplicit false
namespace ShimuraComponentBounds.OptimalSubvarietyBounds
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum Filter
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {Γ : Subgroup (IntGL n)}

theorem eventually_height_at_most (x : Vec2 n ℚ) : ∀ᶠ s in atTop, HeightAtMost2 s x := eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
theorem eventually_small_datum (D : ActionCompatibilityData n) : ∀ᶠ s in atTop, Small2 D s := by
  obtain ⟨T, e⟩ := IsNoetherian.noetherian D.u
  exact (eventually_ge_atTop n).and ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((eventually_height_at_most _).and ((T.eventually_all.2 fun x _ => eventually_height_at_most x).mono fun s h =>
      e.ge.trans (Submodule.span_mono fun x m => ⟨e.le (Submodule.subset_span m), h x m⟩))))
theorem eventually_index_of_arithmetic (h : MixedShimura3.IsArithmeticSubgroup D μ₀ Γ) : ∀ᶠ s in atTop, Index2 D μ₀ Γ s :=
  let ⟨_, f, t⟩ := h.2
  (eventually_ge_atTop _).mono fun _ l => ⟨h.1, f.toFinset, l, fun γ m => (t γ m).imp fun _ i => ⟨f.mem_toFinset.2 i.1, i.2⟩⟩
theorem index_set_mono_delta {δ δ' : ℕ} {V} (h : CutOutInWeight2 D μ₀ Γ δ V) (l : δ ≤ δ') : CutOutInWeight2 D μ₀ Γ δ' V := h.imp fun _ h => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := h.1 m
  ⟨k, a.trans l, s, f, fun χ i => ⟨fun j => ((b χ i).1 j).imp l.trans' l.trans', (b χ i).2⟩, c⟩, h.2⟩
theorem arithmetic_result_of_auxiliary_inputs : QualitativeGrowthReduction := fun _ em graphSubgroup lm pa mp hSubAddSingle finiteIndex coeffDerivation S al n D μ₀ Γ h₀ ar => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨M₀, m0, z⟩ := MixedShimura2.EventuallyOnPositiveMultiples.conj2 (graphSubgroup n D μ₀ h₀ g r B 𝔲 e) (lm g)
  have m := Nat.mul_pos three_pos m0
  obtain ⟨⟨Λ, gp⟩, h⟩ := z (3 * M₀) m (dvd_mul_left _ _)
  replace h := h (dvd_mul_right _ _) r B _ _ _ ((S.C B.D).base _ m (dvd_mul_right _ _)).1
  obtain ⟨c, c1, d⟩ := coeffDerivation n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨c', c2, f⟩ := al g r _ B h
  obtain ⟨s1, s2, hMpSpec⟩ := mp n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨𝒯, hModSpec⟩ := h.mod
  obtain ⟨d1, d2⟩ := hMpSpec (fun x => c x + x) fun δ => ⟨fun V v => ((d δ).1 V v).imp fun _ i => ⟨fun P j =>
    ⟨(i.1 P j).1.imp fun _ k => ⟨k.1.trans le_self_add, k.2⟩, (i.1 P j).2⟩, i.2⟩, fun Z v => index_set_mono_delta ((d δ).2 Z v) le_self_add⟩
  have hMonoAdd : Monotone fun x => c x + x := c1.add monotone_id
  obtain ⟨R, r1, r2, hGpBound, hArBound⟩ := ((eventually_ge_atTop 65536).and ((eventually_small_datum D).and ((eventually_index_of_arithmetic gp.1).and (eventually_index_of_arithmetic ar)))).exists
  exact ⟨_, finiteIndex n D μ₀ h₀ Λ Γ R _ r1 r2 hGpBound hArBound (fun x z l => hMonoAdd ((ack_mono_right 6).iterate 1 (Nat.add_le_add_right (c2 (hMonoAdd l)) _)))
    (hSubAddSingle n D μ₀ h₀ Λ _ gp.1 (pa n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ c' gp.1 hModSpec s1 s2 le_add_self le_self_add hMonoAdd
      (fun _ => le_add_self) d1 d2 f))⟩
end ShimuraComponentBounds.OptimalSubvarietyBounds
