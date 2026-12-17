/- Reading edition
Characterizes membership in the image of a set under the graph relation of a
valuation-ring residue map, and assembles a large combined statement about scaled spans
and general type.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.R.ResidueSpecializationIndependence

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ResidueFieldSpecialization
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set Module UniformBounds2.ResidueGraph
open Coordinates4 (Qbar)
theorem mem_graphImage_iff {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ upper_companion φ G ↔ ∃ g ∈ G, (g, b) ∈ inducedMap φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, mem_split_iff.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (mem_split_iff.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem graded_span_denominator_containment (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) (hundred_le_lam : boundedCommonFieldExtension) (hDerivationBaseChange : DerivationSpaceBaseChange) (derivation_space_properties_proof : DerivationSpaceProperties) (psi : ReductionOfTaggedSpaces) (reduction_box_of_analytic_propagation : exists_reduction_preserving_box) {k F K σ β κ : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F]
    [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra Qbar k] [Algebra Qbar F] [IsScalarTower Qbar k F] (hBase72 : FinitelyGeneratedExtension Qbar k) (ge : FinitenessOverClosure k K) [Fintype σ] [DecidableEq σ]
    {z : σ → K} {D : σ → Derivation k K K} (f : TranscendenceBasisWithDualDerivations z D) {n N : ℕ} (hBox9 : Box k F (inWidth D n : Set K) N) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {s : β → F} {y : κ → K}
    (scaled_chart_comparison_of_component_bounds : IsTranscendenceBasis Qbar s) (ty : IsTranscendenceBasis F y) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra Qbar S) (_ : IsScalarTower F K S) (_ : IsScalarTower Qbar F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation Qbar S S) (a : K), TranscendenceBasisWithDualDerivations (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ ∧ a ≠ 0 ∧ ∀ M (x : Fin M → K),
      ∃ Ψ : ℕ → ℕ → Submodule F S, Ab (algebraMap F S ∘ s) Δ (algebraMap K S ∘ x) Ψ ∧ satisfiesChartEquations (Ψ n 0) (algebraMap K S a) ξ N ∧
        (IsEmpty κ → ∀ w, 1 ∈ Ψ w 0 → (∀ i, ξ i ∈ Ψ w 0) → HasNonzeroTaggedElement k K w) ∧
        (GeneralType2 k K → ∃ m, ∀ w c, ∃ θ ≠ 0, ∀ g, algebraMap K S g ∈ Ψ w c → θ * g ∈ span F (inWidth D (w + c * m) : Set K)) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, combined, j, a, fr, hTendstoLine, hξ, hFgTop, tt, hAdaptedBasis, un, hSurj22, lo, hc, hs, hx, hj, hF, hActive, hV, a0, hγ⟩ :=
    reduction_box_of_analytic_propagation k F K hBase72 f.fg ge _ N hBox9 β κ s y scaled_chart_comparison_of_component_bounds ty
  have := charZero_of_algebra k Ω
  have hTranscBasis : IsTranscendenceBasis Ω (Sum.elim ξ (j ∘ y)) := isTranscendenceBasis_of_card_le hAdaptedBasis.1 tt.isAlgebraic_field (by
    rintro _ ⟨i | i, rfl⟩
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin ⟨i, rfl⟩]) (by rw [Fintype.card_sum (α := Option β), add_comm])
  obtain ⟨hLeftSupp, fL, -⟩ := (hDualDerivations Ω L (FinitelyGeneratedExtension.top Ω hFgTop) _ _ hTranscBasis).1
  obtain ⟨D', f', -⟩ := (hDualDerivations k K f.fg _ _ (isTranscendenceBasis_sum_elim hTendstoLine ty)).1
  obtain ⟨c, c0, hc0⟩ := (derivation_space_properties_proof k K f.fg σ z D f 0).2.2.1 _ _ D' f'
  have R := rel hDerivationBaseChange ge fr f' fL (by
    rintro (i | i)
    exacts [hξ i, ⟨1, one_ne_zero, 0, by simp⟩])
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ y) i, h⟩ = Sum.elim combined (algebraMap K S ∘ y) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨hSpecLeft, hSpecRight⟩ := isTranscendenceBasis_of_residue hAdaptedBasisProps hFgTop hAdaptedBasis hSurj22 lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, hDelta30, -⟩ := (hDualDerivations Qbar S hSpecLeft _ _ hSpecRight).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, combined, Δ, c ^ n * a, hDelta30, mul_ne_zero (pow_ne_zero _ c0) a0, fun M x => ?_⟩
  obtain ⟨Ψ, selectedCoordinates, hΨ⟩ := psi Ω L S β (τ ⊕ κ) O φ t _ hLeftSupp (algebraMap F S ∘ s) _ Δ hFgTop tt fL hAdaptedBasis un hSurj22 lo hc hs hY hDelta30 F (Fin M) (fun i => ⟨j (x i), (hj (x i)).1⟩) hF.le
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap K S ∘ x := funext fun i => (hj (x i)).2
  rw [ex] at selectedCoordinates
  have hMemPsi : ∀ w c b, b ∈ Ψ w c ↔ ∃ g, TaggedIndex hLeftSupp w (fun O' => ht (j ∘ x) O' ^ c) g ∧ (g, b) ∈ inducedMap φ := fun w c b => by
    rw [← SetLike.mem_coe, hΨ, mem_graphImage_iff]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' inWidth D' w), (g, b) ∈ inducedMap φ := fun w b => by
    simp only [hMemPsi, pow_zero, ← R, mem_cubicResidual_iff_tagged]
  have gj : ∀ g, (j g, algebraMap K S g) ∈ inducedMap φ := fun g => mem_split_iff.2 (hj g)
  refine ⟨Ψ, selectedCoordinates, ⟨(map_ne_zero _).2 (mul_ne_zero (pow_ne_zero _ c0) a0), fun γ l => ?_⟩, fun _ w h1 h2 => ?_, fun gt => ?_⟩
  · obtain ⟨G, m, e⟩ := mem_graphImage_iff.1 (hγ γ l)
    refine (m0 _ _).2 ⟨j (c ^ n) * G, mul_mem_of_mem_span2 _ ?_ m, ?_⟩
    · rintro _ ⟨g, p, rfl⟩
      exact subset_span ⟨_, (hc0 n g).1 p, map_mul _ _ _⟩
    · rw [map_mul, mul_assoc]
      exact mul_mem (gj (c ^ n)) e
  · obtain ⟨G, m, e⟩ := (m0 _ _).1 h1
    choose G' m' e' using fun i => (m0 _ _).1 (h2 i)
    have ne : inWidth D' w ≠ ⊥ := fun q => by
      have : G = 0 := by simpa [q] using m
      exact one_ne_zero (eq_zero_of_mem_graph_zero (this ▸ e))
    refine (derivation_space_properties_proof k K f.fg _ _ D' f' w).2.2.2.1.2 ⟨ne, isAlgebraic_of_card_le_algIndep j _ f'.tb (up (φ := φ) (E := K) (fun c b h => ?_) (r' := combined) (fun i => ?_) hActive) (fun i => div_mem_adjoin_ratios j ne (m' i) m) (by simp)⟩
    · obtain ⟨d, rfl⟩ := hF.ge (mem_graphImage_iff.2 ⟨_, ⟨c, rfl⟩, h⟩)
      exact ⟨_, (IsScalarTower.algebraMap_apply F K S d).symm⟩
    · simpa using mul_mem (e' i) (inv_mem_graph e one_ne_zero)
  · obtain ⟨m, -, g, hgNe10, hg⟩ := (hundred_le_lam k K f.fg _ _ D' f' _ x).1 gt
    have hg' : TaggedIndex hLeftSupp m (fun O => (ht (j ∘ x) O)⁻¹) (j g) := taggedIndex_inv_iff.2 fun o => by
      rw [R]
      refine subset_span ⟨_, taggedIndex_inv_iff.1 hg o, ?_⟩
      cases o <;> simp
    refine ⟨m, fun w c' => ⟨(c ^ (w + c' * m))⁻¹ * g ^ c', mul_ne_zero (inv_ne_zero (pow_ne_zero _ c0)) (pow_ne_zero _ hgNe10), fun u p => ?_⟩⟩
    obtain ⟨G, q, e⟩ := (hMemPsi _ _ _).1 p
    have r := pow_mul_mem_cubicResidual_of_tagged hg' q
    rw [R] at r
    have e' : (j g ^ c' * G, algebraMap K S (g ^ c' * u)) ∈ inducedMap φ := by
      rw [map_mul, ← map_pow]
      exact mul_mem (gj (g ^ c')) e
    rw [mul_assoc]
    refine mul_mem_of_mem_span2 _ (fun v p => subset_span ((hc0 _ _).2 ?_)) (mem_span_of_algebraMap_mem_span_adjoin hActive (hV _ (mem_graphImage_iff.2 ⟨_, r, e'⟩)))
    rwa [mul_inv_cancel_left₀ (pow_ne_zero _ c0)]

theorem uniformBounds_of_inputs : UniformBounds2.BoxGrowthAssembly := by
  intro left_supplement_of_base dvr_of_transcendence_center _ hundred_le_lam _ lower_comparison_of_hypotheses derivation_space_properties_proof psi filtered_jacobian_product_estimate hExistsM frame_cover_of_chart_factor reduction_box_of_analytic_propagation k F K _ _ _ _ _ _ _ _ _ _ _ hBase72 fg ge σ _ _ z D lam W f hFAux hBox9
  classical
  have := charZero_of_algebra k F
  have hTop : FinitelyGeneratedExtension k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := hBox9
    exact T.fg
  obtain ⟨β, _, s, scaled_chart_comparison_of_component_bounds⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg (hBase72.trans hTop)
  have := Fintype.ofFinite β
  refine ⟨fun hSurj22 => ?_, fun gt m m0 d lv hLv => ?_⟩
  · let y : Empty → K := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) K := ⟨fun a => by
      obtain ⟨c, rfl⟩ := hSurj22 a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range y)) c)⟩
    have ty : IsTranscendenceBasis F y := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F y (by simp)
    obtain ⟨supplement, hSupp8, -⟩ := (left_supplement_of_base F K (FinitelyGeneratedExtension.top F fg) _ _ ty).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, hDelta30, a0, H⟩ := graded_span_denominator_containment left_supplement_of_base dvr_of_transcendence_center hundred_le_lam lower_comparison_of_hypotheses derivation_space_properties_proof psi reduction_box_of_analytic_propagation hBase72 ge f hBox9 scaled_chart_comparison_of_component_bounds ty
    obtain ⟨Ψ, selectedCoordinates, hMono29, H, -⟩ := H 2 ![1, a]
    have sc : ∀ (u : K) w b, b ∈ Ψ w 0 → algebraMap K S u * b ∈ Ψ w 0 := fun u w b p => by
      obtain ⟨c, rfl⟩ := hSurj22 u
      rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ p
    have sc' : ∀ (u : K) w b, algebraMap K S u * b ∈ Ψ w 0 → u ≠ 0 → b ∈ Ψ w 0 := fun u w b p n => by
      have := sc u⁻¹ _ _ p
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul] at this
    have hDetEmpty : map_log_jacobian_det supplement y = 1 := Matrix.det_isEmpty
    have st := filtered_jacobian_product_estimate F K S β τ Empty s ξ y supplement Δ scaled_chart_comparison_of_component_bounds hSupp8 hDelta30 2 ![1, a] Ψ a 1 1 (fun _ => a) y (fun _ => 1) lam W 1 0 0 0 selectedCoordinates (by
        rintro _ (rfl | ⟨i, -⟩)
        exacts [⟨0, rfl⟩, i.elim]) (top_le_iff.1 fun u _ => (hSurj22 u).elim fun c e => e ▸ IntermediateField.algebraMap_mem _ c)
      ⟨⟨one_ne_zero, fun _ => a0⟩, ⟨⟨0, rfl⟩, fun _ => ⟨1, by simp⟩⟩, ⟨by simp, fun i => i.elim⟩⟩ (hDetEmpty.trans_ne one_ne_zero) hFAux hMono29
      (fun v _ => by simpa using sc v _ _ selectedCoordinates.one.1)
    have st' : ∀ γ : τ → ℕ, (∀ i, γ i ≤ 1) → ∏ i, ξ i ^ γ i ∈ Ψ (lam + 1) 0 := fun γ l => by
      have := sc' _ _ _ (st γ l 1 (by simp)) (by simp [size2, hDetEmpty, a0, zpow_ne_zero])
      rwa [zero_add] at this
    refine H inferInstance _ (by simpa using st' 0 fun _ => Nat.zero_le _) fun i => ?_
    have := st' (Pi.single i 1) fun j => by rw [Pi.single_apply]; split_ifs <;> simp
    rwa [Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one] at this
  · obtain ⟨κ, _, _, y, supplement, hSupp8, g, hgNe10, hg⟩ := lv
    obtain rfl : Fintype.card κ = d := by
      rw [← hSupp8.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hLv
      exact_mod_cast hLv
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, hDelta30, a0, H⟩ := graded_span_denominator_containment left_supplement_of_base dvr_of_transcendence_center hundred_le_lam lower_comparison_of_hypotheses derivation_space_properties_proof psi reduction_box_of_analytic_propagation hBase72 ge f hBox9 scaled_chart_comparison_of_component_bounds hSupp8.tb
    let e := (Fintype.equivFin (Option κ)).symm
    obtain ⟨M, x, hMSpec⟩ := hExistsM F K hSupp8.fg κ y supplement hSupp8 m m0 a a0 _ (fun i => g * (e i).elim 1 y) fun i => taggedIndex_inv_iff.1 hg _
    obtain ⟨Ψ, selectedCoordinates, hMono29, -, H⟩ := H M x
    obtain ⟨c, hc⟩ := frame_cover_of_chart_factor F K S β τ κ s ξ y supplement Δ scaled_chart_comparison_of_component_bounds hSupp8 hDelta30 M x Ψ a m _ _ lam W selectedCoordinates hMSpec hFAux hMono29
    obtain ⟨m', H⟩ := H gt
    refine ⟨c * m', fun J => ?_⟩
    obtain ⟨θ, t0, H⟩ := H ((lam + 1) * m * W * J) c
    obtain ⟨T, hT⟩ := (derivation_space_properties_proof k K fg σ z D f ((lam + 1) * m * W * J + c * m')).1
    refine count2 hSupp8.tb.1 hgNe10 (mul_ne_zero t0 (pow_ne_zero (m * J) a0)) ⟨T, by rw [← hT, span_span_of_tower]⟩ (U := toFamily2 F fun i => g * (e i).elim 1 y)
      (fun o => subset_span ⟨e.symm o, by simp⟩) fun u p => ?_
    rw [mul_assoc θ]
    exact H _ (hc J u p)

end UniformBounds2.ResidueFieldSpecialization
