/- Reading edition
Combines integral chart data, graded valuation descriptions and residue bigraded systems
with power containment and growth estimates to establish box section containment.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.G.GraphImageMembership
import P.UniformPoints.C.ChartBaseChangeAndDeterminantScaling

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.BoxSectionComparison.C
open IntermediateField Set Submodule DerivationHeights.Frame2.J UniformBounds2.ResidueGraph UniformBounds2.ResidueFieldSpecialization
open UniformBounds2 (TranscendenceBasisWithDualDerivations FinitelyGeneratedExtension HasLogJacobianValuationBound IsDiscreteValuationRingOver Box satisfiesChartEquations FinitenessOverClosure ht upper_companion charZero_of_algebra isTranscendenceBasis_sum_elim)
open UniformPoints2.C (gradedSectionSpan weightedSections BigradedExtensionSystem DominatesLocalSections GenericMultiplicityOne pull hLabel)
open Coordinates4 (Qbar)
theorem graded_span_denominator_containment (reduction_box_of_analytic_propagation : UniformBounds2.exists_reduction_preserving_box) (uniform_bound_of_analytic_frame_estimates : UniformPoints2.C.WeightedSectionTransfer) (graded_mem_iff_valuation_bounds : UniformPoints2.C.GradedSpanValuationDescription) (hResidueSystem : UniformPoints2.C.ResidueBigradedSystem) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (polynomial_independence_lift_of_ratios : UniformBounds2.BoundedSeminormKernelGenerators) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) {k K M F σ β κ : Type} [Field k] [CharZero k] [Field K] [Field M] [Field F]
    [Algebra k K] [Algebra K M] [Algebra k M] [IsScalarTower k K M] [Algebra k F] [Algebra F M] [IsScalarTower k F M] [Algebra Qbar k] [Algebra Qbar F] [IsScalarTower Qbar k F]
    [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {z : σ → K} {D : σ → Derivation k K K} {y : M} {E : Option σ → Derivation k M M} (f : TranscendenceBasisWithDualDerivations z D)
    (top : adjoin K {y} = ⊤) (hHomogeneousY : TranscendenceBasisWithDualDerivations (Option.elim · y (algebraMap K M ∘ z)) E) (hBase72 : FinitelyGeneratedExtension Qbar k) (ge : FinitenessOverClosure k K) {μ : ValuationSubring K → ℕ} (bounds_pull : GenericMultiplicityOne k μ) {n N : ℕ}
    (hBox9 : Box k F (gradedSectionSpan D μ y n : Set M) N) {s : β → F} {v : κ → M} {derivs6 : κ → Derivation F M M} (scaled_chart_comparison_of_component_bounds : IsTranscendenceBasis Qbar s) (hDualBasisV : TranscendenceBasisWithDualDerivations v derivs6) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra M S) (_ : Algebra F S) (_ : Algebra Qbar S) (_ : IsScalarTower F M S) (_ : IsScalarTower Qbar F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation Qbar S S) (a c : M), TranscendenceBasisWithDualDerivations (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap M S ∘ v))) Δ ∧ a ≠ 0 ∧ (y ^ 2)⁻¹ * c ≠ 0 ∧
      (∀ O, IsDiscreteValuationRingOver F O → ∀ m g, HasLogJacobianValuationBound E O m g 1 → HasLogJacobianValuationBound derivs6 O m (g * c ^ m) 1) ∧ ∀ p (x : Fin p → M), ∃ Ψ : ℕ → ℕ → Submodule F S,
        BigradedExtensionSystem Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ ∧ satisfiesChartEquations (Ψ n 0) (algebraMap M S a) ξ N ∧ (∀ w, ∀ g ∈ gradedSectionSpan D μ y w, algebraMap M S g ∈ Ψ w 0) ∧
        (IsEmpty κ → ∀ w, (∀ i, ξ i ∈ Ψ w 0) → Algebra.IsAlgebraic (adjoin k (gradedSectionSpan D μ y w : Set M)) M) ∧
        ∀ w, ∀ q ∈ gradedSectionSpan D μ y w, (∀ i, q * x i ∈ gradedSectionSpan D μ y w) → ∀ w' d g, algebraMap M S g ∈ Ψ w' d → q ^ d * g ∈ span F (gradedSectionSpan D μ y (w' + w * d) : Set M) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, combined, j, a, fr, hTendstoLine, hξ, hFgTop2, tt, hAdaptedBasis, un, hSurj22, lo, hc, hs, hx, hj, hF, hActive, hV, a0, hγ⟩ :=
    reduction_box_of_analytic_propagation k F M hBase72 hHomogeneousY.fg (interp f.tb ge top hHomogeneousY.tb) _ N hBox9 β κ s v scaled_chart_comparison_of_component_bounds hDualBasisV.tb
  have := charZero_of_algebra k Ω
  obtain ⟨dualDerivsL, hDualDerivsL, -⟩ := (hDualDerivations Qbar L hFgTop2 _ _ hAdaptedBasis.1).1
  obtain ⟨c, E', c0, g', tr, tg⟩ := transfer_scaled_valuation_bound hDualDerivations polynomial_independence_lift_of_ratios hHomogeneousY hTendstoLine hDualBasisV fr tt hξ hDualDerivsL
  obtain ⟨K', j', fr', hFramePrime, hj', top'⟩ := sub2 j f.tb top fr.1 (g'.tb.1.comp some (Option.some_injective σ))
  obtain ⟨D', f', -⟩ := (hDualDerivations Ω K' (fg_of_adjoin_range_eq_top j' f.fg fr'.1) _ _ hFramePrime).1
  obtain ⟨𝒱, I, hValuationSet, hDistinguishedValuation, mU⟩ := graded_mem_iff_valuation_bounds Ω K' L σ _ D' (j y) E' f' top' (by rw [opt j j' hj' y z]; exact g') (pull μ j'.toRingHom)
  have R : ∀ w, gradedSectionSpan D' (pull μ j'.toRingHom) (j y) w = span Ω (j '' gradedSectionSpan D μ y w) := cone2 j hj' (fun m => (uniform_bound_of_analytic_frame_estimates k Ω K' K j' ge fr' σ z D D' f f').1 μ m bounds_pull) y
  simp only [R] at mU
  have hThetaNe15 : (y ^ 2)⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (hHomogeneousY.tb.1.ne_zero none))) c0
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ v) i, h⟩ = Sum.elim combined (algebraMap M S ∘ v) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨hSpecLeft, hSpecRight⟩ := isTranscendenceBasis_of_residue hAdaptedBasisProps hFgTop2 hAdaptedBasis hSurj22 lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, hDelta30, -⟩ := (hDualDerivations Qbar S hSpecLeft _ _ hSpecRight).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, combined, Δ, a, c, hDelta30, a0, hThetaNe15, tr, fun p x => ?_⟩
  obtain ⟨ε, hε⟩ := controlled_residue_of_log_bounds (u := algebraMap Ω L ∘ t) (s := algebraMap F S ∘ s) hs hY
  have gj : ∀ g, (j g, algebraMap M S g) ∈ inducedMap φ := fun g => mem_split_iff.2 (hj g)
  obtain ⟨hΘ, hPhiTheta⟩ : ∃ h, φ ⟨algebraMap Ω L (t none) * ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)), h⟩ = algebraMap M S ((y ^ 2)⁻¹ * c) :=
    mem_split_iff.1 (by rw [mul_inv_cancel_left₀ un.1]; exact gj _)
  obtain ⟨Ψ, hBigradedSystem, hΨ⟩ := hResidueSystem L S (Option β ⊕ τ ⊕ κ) (β ⊕ τ ⊕ κ) O φ (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ v))) (Sum.inl none) dualDerivsL ε _ Δ hSurj22 lo hc hDualDerivsL hAdaptedBasis un hε hDelta30 𝒱 I ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)) (j y) hΘ F (Fin p)
    (fun i => ⟨j (x i), (hj (x i)).1⟩) (fun U m => ⟨UniformBounds2.IsDiscreteValuationRingOver.dropUnit (hValuationSet U m).1, tg U y _ (tt.1.ne_zero none) (hValuationSet U m).1 (hValuationSet U m).2⟩) hDistinguishedValuation (hPhiTheta.trans_ne ((map_ne_zero _).2 hThetaNe15))
    (hF.le.trans (image_mono fun g q U m => by
      obtain ⟨r, q⟩ := q
      rw [← q]
      exact (hValuationSet U m).1.2 r))
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap M S ∘ x := funext fun i => (hj (x i)).2
  replace hBigradedSystem : BigradedExtensionSystem Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ := by rw [← ex, ← hPhiTheta]; exact hBigradedSystem
  have hMemPsiIff : ∀ w d b, b ∈ Ψ w d ↔ ∃ g, ((∀ U ∈ 𝒱, U.valuation g ≤ ht (j ∘ x) U ^ d) ∧ I.valuation g ≤ I.valuation (j y) ^ w * ht (j ∘ x) I ^ d) ∧ (g, b) ∈ inducedMap φ := fun w d b => by
    rw [← SetLike.mem_coe, hΨ, mem_graphImage_iff]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' gradedSectionSpan D μ y w), (g, b) ∈ inducedMap φ := fun w b => by
    simp only [hMemPsiIff, pow_zero, mul_one, mU, ValuationSubring.valuation_le_one_iff]
  refine ⟨Ψ, hBigradedSystem, ⟨(map_ne_zero _).2 a0, fun γ l => (m0 _ _).2 (mem_graphImage_iff.1 (hγ γ l))⟩, fun w g m => (m0 _ _).2 ⟨j g, subset_span ⟨g, m, rfl⟩, gj g⟩, fun _ w h => ?_, fun w q hFirstMem9 hSecondMem9 w' d g h => ?_⟩
  · choose G m e' using fun i => (m0 _ _).1 (h i)
    refine isAlgebraic_of_card_le_algIndep j _ (isTranscendenceBasis_sum_elim hTendstoLine hDualBasisV.tb) (up (φ := φ) (E := M) (fun c b h => ?_) e' hActive) (fun i => mem_adjoin_of_mem_span (m i)) (by simp)
    obtain ⟨d, rfl⟩ := hF.ge (mem_graphImage_iff.2 ⟨_, ⟨c, rfl⟩, h⟩)
    exact ⟨_, (IsScalarTower.algebraMap_apply F M S d).symm⟩
  · obtain ⟨G, ⟨hValuationBounds, hIValuationBound⟩, e'⟩ := (hMemPsiIff _ _ _).1 h
    have p1 := (mU w _).1 (subset_span ⟨q, hFirstMem9, rfl⟩)
    have p2 := fun i => (mU w (j q * (j ∘ x) i)).1 (subset_span ⟨_, hSecondMem9 i, map_mul _ _ _⟩)
    refine mem_span_of_algebraMap_mem_span_adjoin hActive (hV _ (mem_graphImage_iff.2 ⟨j q ^ d * G, (mU _ _).2 ⟨fun U m => (U.valuation_le_one_iff _).1 ?_, ?_⟩, ?_⟩))
    · exact (valuation_pow_mul_le_of_height_bound ((U.valuation_le_one_iff _).2 (p1.1 U m)) (fun i => (U.valuation_le_one_iff _).2 ((p2 i).1 U m)) ((hValuationBounds U m).trans_eq (one_mul _).symm)).trans_eq (by rw [one_pow, one_mul])
    · rw [pow_add, pow_mul]
      exact valuation_pow_mul_le_of_height_bound p1.2 (fun i => (p2 i).2) hIValuationBound
    · rw [map_mul, ← map_pow]
      exact mul_mem (gj (q ^ d)) e'
theorem box_section_containment (reduction_box_of_analytic_propagation : UniformBounds2.exists_reduction_preserving_box) (uniform_bound_of_analytic_frame_estimates : UniformPoints2.C.WeightedSectionTransfer) (graded_mem_iff_valuation_bounds : UniformPoints2.C.GradedSpanValuationDescription) (hResidueSystem : UniformPoints2.C.ResidueBigradedSystem) (bigraded_power_criterion : UniformPoints2.C.BigradedPowerContainment) (local_charts_of_scaled_bounds : UniformPoints2.C.LocalChartsOfScaledBounds) (finite_witness_of_valuation_tests : UniformPoints2.C.GeneratingFamilyOfLocalCharts) (hGrowth68 : UniformPoints2.C.GradedSpanGrowth) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (polynomial_independence_lift_of_ratios : UniformBounds2.BoundedSeminormKernelGenerators)
    (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) : UniformPoints2.C.BoxSectionContainment := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top hHomogeneousY _ μ l F _ _ _ _ hBase72 ge _ bounds_pull lw lam W hWSpec hBox9
  classical
  have := charZero_of_algebra k F
  let _ : Algebra Qbar F := ((algebraMap k F).comp (algebraMap Qbar k)).toAlgebra
  have : IsScalarTower Qbar k F := .of_algebraMap_eq fun _ => rfl
  have hTop : FinitelyGeneratedExtension k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := hBox9
    exact T.fg
  have hFgTop := UniformBounds2.FinitelyGeneratedExtension.top F hHomogeneousY.fg
  obtain ⟨β, _, s, scaled_chart_comparison_of_component_bounds⟩ := UniformBounds2.FieldTensorLift.exists_finite_transcendenceBasis_of_fg (hBase72.trans hTop)
  have := Fintype.ofFinite β
  refine ⟨fun hSurj22 => ?_, fun ι κ _ _ b g w m m0 hb hh => ?_⟩
  · let v : Empty → M := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) M := ⟨fun a => by
      obtain ⟨c, rfl⟩ := hSurj22 a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range v)) c)⟩
    obtain ⟨derivs6, hHomogeneousV, -⟩ := (hDualDerivations F M hFgTop _ _ (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v (by simp))).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, hDelta30, a0, hThetaNe15, -, H⟩ := graded_span_denominator_containment reduction_box_of_analytic_propagation uniform_bound_of_analytic_frame_estimates graded_mem_iff_valuation_bounds hResidueSystem hDualDerivations polynomial_independence_lift_of_ratios hAdaptedBasisProps f top hHomogeneousY hBase72 ge bounds_pull hBox9 scaled_chart_comparison_of_component_bounds hHomogeneousV
    obtain ⟨Ψ, selectedCoordinates, hMono29, -, H, -⟩ := H 0 Fin.elim0
    refine H inferInstance _ fun i => ?_
    obtain ⟨g, hFirstMem9, hSecondMem9, hGCondition, hGConclusion⟩ := exists_jacobian_section_spanning_coordinate rfl hDelta30 hSurj22 hThetaNe15 hWSpec hMono29.1 hMono29.2 i
    exact hGConclusion _ (selectedCoordinates.ext _ 1 g W 1 lam (lam * W) 0 hFirstMem9 hWSpec rfl 0 (by simp) (by rwa [mul_comm W lam, mul_zero]) hGCondition)
  · obtain ⟨κ', _, v, hTranscendenceBasis⟩ := UniformBounds2.FieldTensorLift.exists_finite_transcendenceBasis_of_fg hFgTop
    have := Fintype.ofFinite κ'
    obtain ⟨derivs6, hHomogeneousV, -⟩ := (hDualDerivations F M hFgTop _ _ hTranscendenceBasis).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, hDelta30, a0, hThetaNe15, tr, H⟩ := graded_span_denominator_containment reduction_box_of_analytic_propagation uniform_bound_of_analytic_frame_estimates graded_mem_iff_valuation_bounds hResidueSystem hDualDerivations polynomial_independence_lift_of_ratios hAdaptedBasisProps f top hHomogeneousY hBase72 ge bounds_pull hBox9 scaled_chart_comparison_of_component_bounds hHomogeneousV
    obtain ⟨N, x, hFamilyBound15⟩ := finite_witness_of_valuation_tests F M hFgTop κ' v derivs6 hHomogeneousV ι κ _ b g m (local_charts_of_scaled_bounds F M hFgTop κ' v derivs6 hHomogeneousV ι κ _ b g m m0 hThetaNe15 fun O d j h => ⟨fun π u => by
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact tr O d _ _ ((hh O d j h).1 π u), fun q => by
      rw [mul_pow, ← mul_assoc]
      exact tr O d _ _ ((hh O d j h).2 q)⟩)
    obtain ⟨Ψ, selectedCoordinates, hMono29, mem, -, H⟩ := H N x
    obtain ⟨d, hd⟩ := bigraded_power_criterion F M S β τ κ' s ξ v derivs6 Δ scaled_chart_comparison_of_component_bounds hHomogeneousV hDelta30 N x Ψ ι κ _ a b g m w lam W selectedCoordinates hThetaNe15 hFamilyBound15 (fun i => mem _ _ (hb i)) ⟨hMono29.1, fun γ h => hMono29.2 γ fun i => (h i).trans (by omega)⟩
    obtain ⟨v1, J₀, -, v2, -⟩ := hGrowth68 k K M σ z D y E f top hHomogeneousY μ l bounds_pull lw
    obtain ⟨w₀, q, q0, hFirstMem9, hSecondMem9⟩ := den (U := gradedSectionSpan D μ y) (subset_span ⟨0, le_rfl, 1, subset_span fun O _ π _ => UniformBounds2.heightConductorBound_zero_iff.2 (by simp), by simp⟩) (fun c c' => (v1 c c').2) v2 x Finset.univ
    refine ⟨w₀ * d, fun J => ⟨q ^ d * a ^ (m * J), mul_ne_zero (pow_ne_zero _ q0) (pow_ne_zero _ a0), fun u h => ?_⟩⟩
    rw [mul_assoc (q ^ d)]
    exact H w₀ q hFirstMem9 (fun i => hSecondMem9 i (Finset.mem_univ i)) _ d _ (hd J u h)
end UniformPoints2.BoxSectionComparison.C
