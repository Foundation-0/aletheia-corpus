/- Reading edition
Shows proportionality of coordinate vectors is reflexive and compares closedness for pairs
of points under tensor coordinates with closedness under the doubled theta coordinates.
-/

import P.Shimura.C.ClosednessUnderTensorAndThetaChange
import P.Shimura.D.DiagonalProductOfSiegelSlices

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace MixedDatum
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (Closed2 coordForm)
open MixedShimura2 (reindexedBlockDiagonal co modular_uniform_below_budget)

theorem proportional_refl4 {κ : Type} (v : κ → ℂ) : NonzeroScalarProportional v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem closed_product_iff_closed_combined (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} {B : MixedDatum g} {B₂ : MixedDatum (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n}
    (hCompatEquiv : IsProductDatum e) (base_ad_cube_mul_vec : 3 ∣ M) {𝒮 scalePair} (blockSumEmbedding : MixedShimura2.ThetaFamilyStructure g r M 𝒮) (hDoubledSystem : MixedShimura2.ThetaFamilyStructure (g + g) (r + r) M scalePair) (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲)
    (coverData : MixedShimura2.AsympMonotone (g + g) (r + r) M (hLeMul3 𝔲)) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : Vec2 B.D.n ℝ → κ → ℂ} {Θ : Vec2 B₂.D.n ℝ → κ₂ → ℂ}
    {𝒯 pairedTheta} (b : B.D.Base M θ 𝒯) (b₂ : B₂.D.Base M Θ pairedTheta) (W) :
    Closed2 (B.X r ×ˢ B.X r) (coordForm fun p => htPos2 (MixedDatum.stateAt 𝒟.θ θ p.1) (MixedDatum.stateAt 𝒟.θ θ p.2)) W ↔
      Closed2 (B.X r ×ˢ B.X r) (coordForm fun p => MixedDatum.stateAt coverData.θ Θ (pairPoint e p.1 p.2)) W := by
  obtain ⟨π₁, π₂, hπ, hProjSpec⟩ := (a.b.hB1 g r).2 g r M
  have n0 : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, 𝒟.θ T ≠ 0 := 𝒟.model.ne
  have sp : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, ∀ Z ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T, NonzeroScalarProportional (𝒟.θ T) (𝒟.θ Z) := fun T t Z u => (𝒟.sep T t Z u.1).2 (MixedShimura2.mem_orbit_hull _ u)
  have hThetaOrthogonal : ∀ T ∈ MixedShimura2.siegelBlockMatrices _ _, ∀ Z ∈ MixedShimura2.lieLocus (modular_uniform_below_budget (g + g) (hLeMul3 𝔲)) T, NonzeroScalarProportional (coverData.θ T) (coverData.θ Z) := fun T t Z u =>
    (coverData.sep T t Z u.1).2 (MixedShimura2.mem_orbit_hull _ u)
  have n1 := fun p (h : p ∈ B.X r ×ˢ B.X r) => MixedShimura2.C.co_ne_zero blockSumEmbedding h.1.1
  have hSupp := fun p (h : p ∈ B.X r ×ˢ B.X r) => MixedShimura2.C.co_ne_zero blockSumEmbedding h.2.1
  have hNe := fun p (h : p ∈ B.X r ×ˢ B.X r) => tensor_ne_zero4 (b.model.ne _ h.1.2) (b.model.ne _ h.2.2)
  have hMem := fun p (h : p ∈ B.X r ×ˢ B.X r) => (mem_pair_iff2 hCompatEquiv).2 h
  have hCoNe : ∀ p ∈ B.X r ×ˢ B.X r, co M (reindexedBlockDiagonal p.1.1 p.2.1) ≠ 0 := fun p h => MixedShimura2.C.co_ne_zero (T := reindexedBlockDiagonal p.1.1 p.2.1) hDoubledSystem (hMem p h).1
  have hThetaNe : ∀ p ∈ B.X r ×ˢ B.X r, Θ (hJT e p.1.2 p.2.2) ≠ 0 := fun p h => b₂.model.ne _ (hMem p h).2
  have hPair := fun p h => And.intro (n1 p h) (tensor_ne_zero4 (n0 _ h.2.1) (hNe p h))
  have hPairSpec := fun p h => And.intro (hSupp p h) (tensor_ne_zero4 (n1 p h) (hNe p h))
  have hTriple := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.2 (And.intro h.2.2 (tensor_ne_zero4 (n1 p h) (hSupp p h)))
  have hFirst := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.1 (tensor_ne_zero4 (hSupp p h) (hNe p h))
  have hSecond := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.2.1 (tensor_ne_zero4 (n0 _ h.1.1) (hNe p h))
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have c1 := closed_coefficients_of_theta 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => htPos2 (𝒟.θ p.2.1) (htPos2 (θ p.1.2) (θ p.2.2))) hPair
      (hgPrime c (fun s => (s.1.1, s.2.1, s.1.2, s.2.2)) fun p i => by simp only [htPos2, MixedDatum.stateAt]; ring)
    have c2 := closed_coefficients_of_theta 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => htPos2 (co M p.1.1) (htPos2 (θ p.1.2) (θ p.2.2))) hPairSpec
      (hgPrime c1 (fun s => (s.2.1, s.1, s.2.2)) fun p i => by simp only [htPos2]; ring)
    have finiteness_branch_of_auxiliary_results := closed_product_theta_of_pair x hCompatEquiv base_ad_cube_mul_vec b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => htPos2 (co M p.1.1) (co M p.2.1)) hTriple
      (hgPrime c2 (fun s => (s.2.2, s.2.1, s.1)) fun p i => by simp only [htPos2]; ring)
    refine closed_theta_of_closed_coordinates a.l a.b.hB1 coverData (fun p : B.P r × B.P r => reindexedBlockDiagonal p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (hJT e p.1.2 p.2.2)) (fun p h => ⟨(hMem p h).1, hThetaNe p h⟩)
      (fun p h T t => ?_) (closed_of_homogeneous_change_left (φ := fun p : B.P r × B.P r => htPos2 (co M p.1.1) (co M p.2.1))
        (hgPrime finiteness_branch_of_auxiliary_results Prod.swap fun p i => mul_comm _ _)
        fun p h => ⟨hCoNe p h, hThetaNe p h, ?_⟩)
    · have m := (closed_iff2.1 c).1 h
      obtain ⟨Z, u, Z', u', rfl⟩ := (mem_slice_doubled_iff a.l 𝒟.symm m.1.1 m.2.1).1 t
      have := tensor_proportional2 (tensor_proportional2 (sp _ m.1.1 _ u) (proportional_refl4 (θ p.1.2))) (tensor_proportional2 (sp _ m.2.1 _ u') (proportional_refl4 (θ p.2.2)))
      exact ⟨((Z, p.1.2), (Z', p.2.2)), mem_of_proportional c h ⟨⟨u.1, m.1.2⟩, u'.1, m.2.2⟩ this, rfl, rfl⟩
    · obtain ⟨u, hu⟩ := (blockSumEmbedding.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (blockSumEmbedding.off _ h.2.1).2 none
      refine ⟨1 + 1, fun q => co M q.1.1 (none, u) * co M q.2.1 (none, u'), mul_ne_zero hu hu', fun k => ?_⟩
      obtain ⟨i, hiMem, hiSpec⟩ := hProjSpec k.1 (none, u') (.inr rfl)
      obtain ⟨j, hjMem, hjSpec⟩ := hProjSpec (none, u) k.2 (.inl rfl)
      exact ⟨MvPolynomial.X i * MvPolynomial.X j, (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _), fun q w => by
        simp only [map_mul, MvPolynomial.eval_X, hπ _ w.1.1 _ w.2.1, hiMem, hiSpec, hjMem, hjSpec, htPos2]; ring⟩
  · have s := (closed_iff2.1 c).1
    have st : ∀ p ∈ W, ∀ Z ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p.1.1, ∀ Z' ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p.2.1, ((Z, p.1.2), (Z', p.2.2)) ∈ W := fun p h Z u Z' u' =>
      have t := (mem_slice_doubled_iff a.l 𝒟.symm (s h).1.1 (s h).2.1).2 ⟨Z, u, Z', u', rfl⟩
      have q := tensor_proportional2 (hThetaOrthogonal (reindexedBlockDiagonal p.1.1 p.2.1) (hMem p (s h)).1 _ t) (proportional_refl4 (Θ (prob e p.1.2 p.2.2)))
      mem_of_proportional c h ⟨⟨u.1, (s h).1.2⟩, u'.1, (s h).2.2⟩ q
    have c1 := closed_coefficients_of_theta coverData (fun p : B.P r × B.P r => reindexedBlockDiagonal p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (hJT e p.1.2 p.2.2)) (fun p h => ⟨hCoNe p h, hThetaNe p h⟩) c
    have c2 := closed_of_product_base x hCompatEquiv base_ad_cube_mul_vec b b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => htPos2 (co M p.1.1) (co M p.2.1)) hTriple
      (closed_of_coordinate_pullback c1 id (fun i => (i.2, π₁ i.1, π₂ i.1)) s fun p h => ⟨h, fun i => by
        simp only [htPos2, id, hπ _ h.1.1 _ h.2.1]; ring, Iff.rfl⟩)
    have finiteness_branch_of_auxiliary_results := closed_theta_of_closed_coordinates a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => htPos2 (co M p.2.1) (htPos2 (θ p.1.2) (θ p.2.2))) hFirst
      (fun p h T t => ⟨_, st p h T t _ (MixedShimura2.mem_own_lie_domain _ (s h).2.1), rfl, rfl⟩)
      (hgPrime c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [htPos2]; ring)
    have hRes := closed_theta_of_closed_coordinates a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => htPos2 (𝒟.θ p.1.1) (htPos2 (θ p.1.2) (θ p.2.2))) hSecond
      (fun p h T t => ⟨_, st p h _ (MixedShimura2.mem_own_lie_domain _ (s h).1.1) T t, rfl, rfl⟩)
      (hgPrime finiteness_branch_of_auxiliary_results (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [htPos2]; ring)
    exact hgPrime hRes (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [htPos2, MixedDatum.stateAt]; ring
end MixedShimura3.T
