/- Reading edition
Combines height estimates and quadratic form comparison to bound j times one canonical
height by k times another when jH1 + H2 = kH.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.AdditionalResults.A.AlgebraicDefinabilityOfProjectiveImages
import P.Heights.S.SpanningSubgroupsAndProjectiveDescent
import P.Heights.Q.QuasiperiodicCoordinateProducts
set_option autoImplicit false

namespace CanonicalHeights2.P
open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K
theorem canonical_height_le_of_form_relation (hk : CanonicalHeights2.ProjectiveHeightLaws) (ql : CanonicalHeights2.QuadraticHeightLaws) (cmp : CanonicalHeights2.HolomorphicCoordinateHeightComparison) (theta_height_consequence_of_comparison : CanonicalHeights2.ThetaCanonicalHeightApproximation) : CanonicalHeights2.CanonicalHeightComparisonOfForms := by
  intro g G _ e Λ u B I₁ I₂ I _ _ _ H₁ H₂ H y₁ y₂ y j k s₁ s₂ s h a
  obtain ⟨q₁, C₁, b₁⟩ := theta_height_consequence_of_comparison g G e Λ u B I₁ H₁ y₁ s₁
  obtain ⟨q, C₀, b⟩ := theta_height_consequence_of_comparison g G e Λ u B I H y s
  obtain ⟨thetaOne, t₁, n₁, v₁⟩ := s₁.ex
  obtain ⟨thetaTwo, t₂, n₂, v₂⟩ := s₂.ex
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  have f₁ := (QuasiperiodicProducts.sym (QuasiperiodicProducts.hermitianPairingHom H₁) t₁.diff n₁ t₁.remaining_condition v₁).degree_le_of_bounded_shear j
  have f₂ := QuasiperiodicProducts.sym (QuasiperiodicProducts.hermitianPairingHom H₂) t₂.diff n₂ t₂.remaining_condition v₂
  have α := f₁.toTensor2 f₂
  have β := (QuasiperiodicProducts.sym (QuasiperiodicProducts.hermitianPairingHom H) t.diff n t.remaining_condition v).degree_le_of_bounded_shear k
  rw [QuasiperiodicProducts.ratio_scalar_descends h] at α
  obtain ⟨m, Λ', F, le, T⟩ := B.consequence_of_common_and_shared
  obtain ⟨⟨C, cp, hC⟩, -⟩ := ThetaRelation.localShiftPoint B.localShiftPoint.2
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  obtain ⟨K, hK⟩ := cmp _ _ _ _ e _ _ F C α.diff β.diff (fun z => ⟨α.ne z, β.ne z⟩) ⟨isOpen_univ, isPreconnected_univ, analyticOnNhd_of_differentiableOn2 isOpen_univ T.diff.differentiableOn,
    fun z _ => T.ne z, ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, pr z w h.2⟩⟩, fun z _ => T.hFderivInj z⟩ cp fun z => (hC z).imp fun w h => ⟨h.1, (pr z w h.2).elim fun c r => by
      have p := α.remaining_condition _ h.2 w
      have p' := β.remaining_condition _ h.2 w
      rw [add_sub_cancel] at p p'
      exact ⟨_, c, p, p', r⟩⟩
  have key : ∀ a, j * canonicalHeight3 (ht ∘ y₁) a ≤ k * canonicalHeight3 (ht ∘ y) a + (K + j * C₁ + k * C₀) / 2 := fun a => by
    obtain ⟨z, m⟩ := B.jet_block_map_eq_top a
    obtain ⟨c, p⟩ := α.val z a m
    obtain ⟨c', p'⟩ := β.val z a m
    have w : |ht (toTensor2 (tensorPower j (toTensor2 (y₁ a) (y₁ (-a)))) (toTensor2 (y₂ a) (y₂ (-a)))) - ht (tensorPower k (toTensor2 (y a) (y (-a))))| ≤ K := hK z _ _ c c' p p'
    have m' : (-z, -a) ∈ u := neg_mem m
    rw [(hk _ _ (tensorPower j (toTensor2 (y₁ a) (y₁ (-a)))) (toTensor2 (y₂ a) (y₂ (-a)))).2.2.2.1 ((f₁.val z a m).elim fun _ r => QuasiperiodicProducts.coords_ne_zero_of_lift_ne_zero (f₁.ne z) r) ((f₂.val z a m).elim fun _ r => QuasiperiodicProducts.coords_ne_zero_of_lift_ne_zero (f₂.ne z) r),
      (hk _ I (toTensor2 (y₁ a) (y₁ (-a))) 0).2.2.2.2.1, (hk _ I (toTensor2 (y a) (y (-a))) 0).2.2.2.2.1,
      (hk _ _ (y₁ a) (y₁ (-a))).2.2.2.1 ((v₁ z a m).elim fun _ r => QuasiperiodicProducts.coords_ne_zero_of_lift_ne_zero (n₁ z) r) ((v₁ _ _ m').elim fun _ r => QuasiperiodicProducts.coords_ne_zero_of_lift_ne_zero (n₁ _) r),
      (hk _ _ (y a) (y (-a))).2.2.2.1 ((v z a m).elim fun _ r => QuasiperiodicProducts.coords_ne_zero_of_lift_ne_zero (n z) r) ((v _ _ m').elim fun _ r => QuasiperiodicProducts.coords_ne_zero_of_lift_ne_zero (n _) r)] at w
    linarith [(abs_le.1 w).2, (hk _ I (toTensor2 (y₂ a) (y₂ (-a))) 0).1, mul_le_mul_of_nonneg_left (abs_le.1 (b₁ a)).1 j.cast_nonneg, mul_le_mul_of_nonneg_left (abs_le.1 (b a)).2 k.cast_nonneg]
  refine QuasiperiodicProducts.fin (K := (K + j * C₁ + k * C₀) / 2) fun n => ?_
  have w := key (n • a)
  rwa [(ql G _ q₁.2).1, (ql G _ q.2).1, mul_left_comm, mul_left_comm (k : ℝ)] at w
end CanonicalHeights2.P
