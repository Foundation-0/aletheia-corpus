/- Reading edition
Embeds the countable ground field in ℂ and extends the chart by base change. The
complex level bound then gives the general field bound with the same function c.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.H.HeightBoundsUnderFieldExtension

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.HeightBaseChange.W
open MvPolynomial IntermediateField Set Module UniformBounds2
open Coordinates4 (Qbar)
theorem general_field_level_bound_of_complex (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hBaseChange : UniformBounds2.BaseChangeProperties2) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (hLift69 : UniformPoints2.sectionsImplyWeightedSections) (hComplexLevelBound : UniformPoints2.W.complexLevelBound) : UniformPoints2.W.generalFieldLevelBound := by
  obtain ⟨c, cc, h⟩ := hComplexLevelBound
  refine ⟨c, fun s => UniformPoints2.W.Control.mono (cc s), fun s k _ _ hFgOverQbar K _ _ ge n hn z D l u n0 f top ⟨P, P0, hPolyDegBound, hPolyVanishes⟩ ⟨relativeMass, u0, hMassEq, volume⟩ _ => ?_⟩
  have := charZero_of_algebra Qbar k
  have : Countable Qbar := FieldDescent.countable_of_algebraic_extension ℚ Qbar
  have : Countable k := by
    obtain ⟨T, hT⟩ := id hFgOverQbar
    have := FieldDescent.countable_adjoin_of_countable (F := Qbar) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := Qbar) (E := k)).surjective.countable
  obtain ⟨e⟩ := FieldDescent.copyIndex k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := hBaseChange.2 k K f.fg ℂ
  have top' := adjoin_comp_eq_top_of_range_generates j fr.1 top
  obtain ⟨D', f', -⟩ := (hDualDerivations ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (ValuationDescent2.vertexProduct fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => height_conductor_bound_map (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (ValuationDescent2.composeLeft j f.tb f.dual f'.dual) z a
  refine h s L (hBaseChange.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans hPolyDegBound, ?_⟩ ⟨relativeMass, (map_ne_zero j).2 u0, fun O d => ?_, fun b hMem => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [hPolyVanishes, map_zero])
  · exact (up (-1) l u (fun O d => (hMassEq O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [hDerivationBaseChange k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (finrank_span_image_le j _ (derivation_space_properties_proof k K f.fg (Fin n) _ D f _).1).trans (volume b hMem)
  · obtain ⟨g, hgMem, hg⟩ := hLift69 k K f.fg (Fin n) _ D f hFgOverQbar l relativeMass ((Submodule.ne_bot_iff _).2 ⟨u, mem_weightedDerivationSpace_iff.2 fun O d => (hMassEq O d).mono (inv_le_one_of_one_le₀ (one_le_height7 _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 hgMem, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (ht_mono_of_range_subset (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end UniformPoints2.HeightBaseChange.W
