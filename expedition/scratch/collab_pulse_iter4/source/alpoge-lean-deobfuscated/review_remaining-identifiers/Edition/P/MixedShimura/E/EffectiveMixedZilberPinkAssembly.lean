/- Reading edition
Combines finiteness, function field, analytic, counting and special-set hypotheses to
prove the effective mixed Zilber–Pink statement.
-/

import P.SpecialSubvarieties.P.ProjectiveTransferTowerBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Siegel2 Matrix MvPolynomial ZilberPink3 ZilberPink3.ProjectiveTransfer
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le E_comp E_mono E_mono_index le_E le_E_of_le le_E_one_of_Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem effective_mixed_zilber_pink (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (hSpecial3 : ClosedZeroLocusOfGrowthBound) (go : UniformThetaBoundsAndRelations) (sp : LevelThreeSpecialSetSpec) (z : LiftedFinitenessCount) : EffectiveMixedZilberPink := by
  intro g r M hM hd Γ h1 hN V hV
  classical
  have H : FiniteCoords := ⟨G.f.hLTwo, G.f.hSecondAux2, l.hML2, l.hOptimalInput, l.hSymmetricInput, l.hMFourth⟩
  have lv := level_condition_of_dvd hM hd
  have hLv6 : logT 6 g M := lv.mono (by norm_num) le_rfl
  have hGood := (go g M hLv6).good
  have hDetProd2 := b.hMLeB2 g r M _ _ hGood
  obtain ⟨⟨hHeightCondition, md'⟩, -⟩ := b.hDefMatrix g r M _ _ hGood
  obtain ⟨D, e, d1, d2⟩ := exists_linear_coordinate_family l.hMatrixInput hDetProd2 md'
  obtain ⟨hConstructionLeft, hMain25⟩ := pure_transfer_compatible G.f l.hML2 l.hOptimalInput l.hSymmetricInput l.hMFourth l.hMatrixInput l.subvar l.faithfulEmb k.projTransport b.hB1 b.hMLeB2 b.hDefMatrix b.hBoundInput3 hSpecial3 hGood hM
    dvd_rfl D (sp g M hLv6 r ⊥ D) h1 hN
  obtain ⟨⟨𝒮, s1, s2⟩, hMain25⟩ := hMain25 V hV
  obtain ⟨e1, e2⟩ := dim_optimal_eq_of_closed_eq hConstructionLeft D.SpecialSet2
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨⟨{P | (∃ k, P.IsHomogeneous k) ∧ (fun T => eval (ZilberPink3.residue_partition_sum_mem M T) P) ∈ 𝒮}, fun P h => h.1, s2.trans (Set.ext fun T =>
    and_congr_right fun _ => ⟨fun h P x => h _ x.2, fun h f x => ?_⟩)⟩, ?_⟩
  · obtain ⟨j, P, p1, -, rfl⟩ := s1 x
    simpa only [coordinates_eq_co_scaled] using h P ⟨⟨j, p1⟩, by simpa only [coordinates_eq_co_scaled] using x⟩
  rintro δ Dg hHeight h0 ⟨K, _, 𝒢, hAdjoint, hkAddTwo, hEq⟩
  obtain ⟨ω, ⟨n1, hIndexCondition, hIndexRelation⟩, hOmegaWidthBound, hOmegaEstimate, hOmegaCondition⟩ := optimal_subvarieties_count z lv D e d1 d2 h0 hAdjoint hkAddTwo
    (Z := up (siegelBlockMatrices g r) (co M) (blockDilation (M : ℚ)⁻¹) V) (Set.ext fun T => and_congr_right fun t => by
      rw [hEq]
      refine ⟨fun ⟨p, hp, hpMem⟩ P x => ?_, fun h => ⟨blockDilation (M : ℚ) T, ⟨(H.rescale_properties _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := (hkAddTwo P x).1
        exact homogeneous_vanishing_proportional y hpMem (coordinates_eq_co_scaled M p ▸ hp.2 P x)
      · rwa [coordinates_eq_co_scaled, block_dilation_cancel (inv_mul_cancel₀ n)]
      · rw [block_dilation_cancel (inv_mul_cancel₀ n)]; exact proportional_refl _)
  rw [e2] at hOmegaWidthBound hOmegaEstimate hOmegaCondition
  have sub : {W | MixedShimura2.Optimal2 (siegelBlockMatrices g r) (fourierJacobiSums Γ) (IsMixedSpecial Γ) V W} ⊆ (fun W' => hull2 (mixedOrbitRel Γ)
      {p ∈ siegelBlockMatrices g r | blockDilation (M : ℚ)⁻¹ p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := hMain25 W o; ⟨W', x, y.symm⟩
  refine ⟨(hOmegaWidthBound.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (hOmegaWidthBound.image _)).trans (Set.ncard_image_le hOmegaWidthBound)).trans hOmegaEstimate) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, hWSpec⟩, hRest⟩ := hMain25 W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, P, p1, p2, hPRelation, hPConclusion⟩ := exists_homogeneous_vanishing_union (x := fun T => co M T ∘ c) (hOmegaWidthBound.subset (Set.sep_subset _ fun W' =>
      F.dim (siegelBlockMatrices g r) (F.coordForm (co M)) W' = MixedShimura2.dim (siegelBlockMatrices g r) (fourierJacobiSums Γ) W))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) hOmegaWidthBound).trans hOmegaEstimate) fun W' h => by
        have := (hOmegaCondition W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, P, le_trans (by exact_mod_cast p1) hIndexCondition, p2, hPRelation, fun T t => ?_⟩
    obtain ⟨W', theta_mem_projective_cone, y2, hDimSplit⟩ := hRest T t
    rw [coordinates_eq_co_scaled]; exact hPConclusion _ ⟨W', ⟨theta_mem_projective_cone, hDimSplit⟩, y2⟩
  · obtain ⟨_, theta_mem_projective_cone, 𝔥, T, y2, hDimSplit, rfl⟩ := (hOmegaCondition W' x1).2
    obtain ⟨hModelCondition, hModelRelation, hModelAux⟩ := exists_admissible_scale_image H l.hMatrixInput l.faithfulEmb M y2
    refine ⟨_, hWSpec _ ⟨hModelCondition, _, hModelRelation, hModelAux⟩ ?_, rational_hull_bound G l hM Γ y2 hDimSplit hIndexRelation⟩
    rw [upperSet_eq_closure_image H hDetProd2 (by rintro _ ⟨T, t, rfl⟩; rw [block_dilation_cancel (inv_mul_cancel₀ n)]; exact t.1), Set.image_image]
    simpa only [block_dilation_cancel (inv_mul_cancel₀ n), Set.image_id'] using theta_mem_projective_cone
end MixedShimura2.ProjectiveTransfer
