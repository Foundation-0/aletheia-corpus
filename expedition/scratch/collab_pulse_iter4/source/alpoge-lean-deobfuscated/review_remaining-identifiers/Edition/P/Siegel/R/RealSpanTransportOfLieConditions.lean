/- Reading edition
Extends linear and conjugation conditions from rational Lie subalgebras to their real
spans, then combines the supplied structural inputs to establish the Lie envelope
dimension condition.
-/

import P.Siegel.T.TraceFormsAndRealSpanSymplecticLie
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem linearMap_mem_of_realSpan {𝔩 : Lie g} (f : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ) (U : Submodule ℝ (MatrixFamily g ℝ)) (h : ∀ A ∈ 𝔩, f (toR A) ∈ U) :
    ∀ Y ∈ project2 𝔩, f Y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem commutator_mem_of_span2 {𝔩 : Lie g} {x : MatrixFamily g ℝ} {U : Submodule ℝ (MatrixFamily g ℝ)} (h : ∀ A ∈ 𝔩, x * toR A - toR A * x ∈ U) :
    ∀ Y ∈ project2 𝔩, x * Y - Y * x ∈ U := linearMap_mem_of_realSpan (LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x) U h
theorem conjAct_realSpan_mem {α : SubFamily g} {𝔩 liePrime : Lie g} (h : ∀ A ∈ 𝔩, conjAction3 ℚ α A ∈ liePrime) : ∀ Y ∈ project2 𝔩, conjAction3 ℝ α Y ∈ project2 liePrime :=
  linearMap_mem_of_realSpan (LinearMap.mulRight ℝ (repMatrix ℝ α⁻¹) ∘ₗ LinearMap.mulLeft ℝ (repMatrix ℝ α)) _ fun A hA => by
    have := toR_mem_span (h A hA)
    have e : ∀ β : SubFamily g, toR (repMatrix ℚ β) = repMatrix ℝ β := fun β => toR_castRat_eq_map β.1
    rwa [conjAction3, toR_mul6, toR_mul6, e, e] at this
theorem isInfinitesimallySymplectic_commutator {R : Type} [CommRing R] {x y : MatrixFamily g R} (h : IsInfinitesimallySymplectic x) (k : IsInfinitesimallySymplectic y) : IsInfinitesimallySymplectic (x * y - y * x) := by
  simp only [IsInfinitesimallySymplectic, transpose_sub, transpose_mul] at h k ⊢
  linear_combination (norm := noncomm_ring) yᵀ * h - k * x - xᵀ * k + h * y
theorem base_scale_input {𝔫 K : Lie g} {x : MatrixFamily g ℚ}
    (pf : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A})
    (h : ∀ a ∈ 𝔫, x * a - a * x ∈ K.normalizer) (le : 𝔫 ≤ K) : ∀ y ∈ 𝔫, x * y - y * x ∈ K := fun y hy =>
  (Submodule.span_le (p := K.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x))).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := sub_mem ((LieSubalgebra.mem_normalizer_iff _ _).1 (h a ha) b (le hb))
      ((LieSubalgebra.mem_normalizer_iff _ _).1 (h b hb) a (le ha))
    change x * _ - _ * x ∈ K
    convert this using 1
    simp only [Ring.lie_def]; noncomm_ring) (pf y hy)

theorem exists_conj_invariant_lie_torsionMatrixCompatibility (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) {G : Type} [Group G] {ρ : Bool → G →* SubFamily g} {𝒯}
    (F : StructuralData ρ 𝒯) (𝔪 : Lie g) {s} (hs : s ∈ 𝒯) (hm : hcLe2 (s false) ∈ project2 𝔪) : ∃ 𝔫 : Lie g,
    (∀ Y, Y ∈ project2 𝔫 ↔ IsInfinitesimallySymplectic Y ∧ ∀ γ, conjAction3 ℝ (ρ false γ) Y ∈ project2 𝔪) ∧ ∀ t ∈ 𝒯, TorsionMatrixCompatibility 𝔫 (t false) := by
  have ex : ∀ γ, ∃ 𝔩 : Lie g, ∀ Y, Y ∈ project2 𝔩 ↔ conjAction3 ℝ (ρ false γ) Y ∈ project2 𝔪 := fun γ => by
    obtain ⟨𝔩, h⟩ := (map_arithmeticAction2 g _ ((routing_lower_bound g).2.1 (ρ false γ)⁻¹).1).1 𝔪
    refine ⟨𝔩, fun Y => ⟨conjAct_realSpan_mem (fun A hA => (mem_iff_conj_mem_of_transport h _).2 (by rwa [conjAct_inv_conjAct])) Y, fun hY => ?_⟩⟩
    have := conjAct_realSpan_mem (fun A hA => (mem_iff_conj_mem_of_transport h A).1 hA) _ hY
    rwa [conjAct_inv_conjAct] at this
  choose f hf using ex
  obtain ⟨𝔰, s1, s2⟩ := (locUnif g).2.1
  have mem : ∀ Y, Y ∈ project2 (sInf (insert 𝔰 (Set.range f))) ↔ IsInfinitesimallySymplectic Y ∧ ∀ γ, conjAction3 ℝ (ρ false γ) Y ∈ project2 𝔪 := fun Y => by
    rw [(locUnif g).1]
    simp only [Submodule.mem_iInf, Set.forall_mem_insert, Set.forall_mem_range, s2, hf]
  refine ⟨_, mem, fun t ht => ⟨F.mem t ht _, fun A hA => (s1 A).1 ((SetLike.le_def.1 (sInf_le (Set.mem_insert _ _))) hA), fun A hA => ?_⟩⟩
  generalize sInf (insert 𝔰 (Set.range f)) = 𝔫 at *
  obtain ⟨Z, hZMem, hZSplit⟩ := F.split false
  have st : ∀ γ, ∀ x ∈ project2 𝔫, conjAction3 ℝ (ρ false γ) x ∈ project2 𝔫 := fun γ x hx =>
    (mem _).2 ⟨conjAct_infSymplectic _ _ ((mem x).1 hx).1, fun δ => by rw [← conjAct_mul, ← map_mul]; exact ((mem x).1 hx).2 _⟩
  have le : ∀ x ∈ project2 𝔫, x ∈ project2 𝔪 := fun x hx => by
    have := ((mem x).1 hx).2 1
    rwa [map_one, conjAct_one] at this
  have e : ∀ x, Z * x - x * Z = (hcLe2 (s false) * x - x * hcLe2 (s false)) -
      ((hcLe2 (s false) - Z) * x - x * (hcLe2 (s false) - Z)) := fun x => by noncomm_ring
  have hx := toR_mem_span hA
  have hCommMem : Z * toR A - toR A * Z ∈ project2 𝔫 := (mem _).2 ⟨by
    rw [e]
    exact infSymplectic_sub (isInfinitesimallySymplectic_commutator ((l1 g).1 _ (F.mem s hs _)).2.1 ((mem _).1 hx).1) ((mem _).1 (hZSplit _ st s hs _ hx)).1,
    fun γ => by
    rw [conjAct_sub, conjAct_mul_apply, conjAct_mul_apply, hZMem, e]
    exact sub_mem (((exists_singleton_norm_lower_bound g).2.2 𝔪).2.2.1 _ hm _ (le _ (st γ _ hx))) (le _ (hZSplit _ st s hs _ (st γ _ hx)))⟩
  convert add_mem hCommMem (hZSplit _ st t ht _ hx) using 1
  noncomm_ring

theorem lie_envelope_dimension_holds (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (energyBounds : SubvarietyBasicProperties) (minLie : MinimalLieDomainProperties) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (defectIdeal : LatticeIndexBound) :
    LieEnvelopeDimensionCondition := fun g => by
  obtain ⟨c, defectIdeal⟩ := defectIdeal g
  refine ⟨c, fun G _ ρ 𝒯 𝔥 hPrime N F s hs τ hτ ha ⟨x, x1, hScaledLe, hCubicLeN⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, hNormalizerBound⟩ := exists_conj_invariant_lie_torsionMatrixCompatibility l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif map_arithmeticAction2 F 𝔥.normalizer hs (lie_image_span_mono 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, hKLeN, hKProperties, hLower, hFirstTerm⟩ := (minLie g 𝔫 _).1 (hNormalizerBound s hs)
  have pf := ((minLie g 𝔨 _).2 hKProperties).2.1
  have hLeft := ((l1 g).1 _ hn.1).1
  have hMemIffAnticommute : ∀ Y, Y ∈ anticommutingSubmodule (s false) ↔ hcLe2 (s false) * Y + Y * hcLe2 (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ partner (s false) := hKProperties.2 _ fun Y ⟨hYMem, y2⟩ => by
    have hAtOne := ((mem Y).1 (lie_image_span_mono hKLeN hYMem)).2 1
    rw [map_one, conjAct_one] at hAtOne
    have hYAction := commutator_mem_of_span2 (((locUnif g).2.2.1 𝔥 Y).1 hAtOne) _ ha.1.2.2
    have hPartnerAction := commutator_mem_of_span2 (x := hcLe2 (s false)) (U := project2 (partner (s false))) (fun A hA => by
      have := commutator_mem_of_span2 (x := toR A) (U := project2 (partner (s false))) (fun B hB => by
        have := toR_mem_span (ha.2 A hA B hB)
        rwa [toR_sub2, toR_mul6, toR_mul6] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ hYAction
    have hYAnticommute := (hMemIffAnticommute Y).1 y2
    refine ((project2 (partner (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert hPartnerAction using 1
    linear_combination (norm := noncomm_ring) hLeft * Y + 3 * Y * hLeft - 2 * hYAnticommute * hcLe2 (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (hBlock5 g _).2.1 hPrime ha'.1
  have hKLe : 𝔨 ≤ hPrime := m1.trans (((locUnif g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have hLeNormalizer : partner (τ false) ≤ 𝔫.normalizer :=
    ((locUnif g).2.2.2.2 _ ha'.1.1).2 _ (((locUnif g).2.2.1 𝔫 _).2 (hNormalizerBound τ hτ).2.2)
  obtain ⟨N', n1, hNewLevelSpec⟩ := defectIdeal hPrime 𝔨 _ N hn hKProperties.1 hKLe (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (base_scale_input pf (fun a h => hFirstTerm (base_scale_input pf (fun a h => hLeNormalizer (ha'.2 y hy a (hKLe h))) hKLeN a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => hCubicLeN ?_, hKProperties, m1, hNewLevelSpec, by exact_mod_cast n1⟩
  have := (((energyBounds g 𝔫 _ (hNormalizerBound s hs)).2.2.2.1 𝔨 hKProperties.1).1.1 hLower.symm.subset)
    ⟨commutator_mem_of_span2 (hNormalizerBound s hs).2.2 x ((mem x).2 ⟨x1, hScaledLe⟩), (hMemIffAnticommute _).2 (by linear_combination (norm := noncomm_ring) hLeft * x - x * hLeft)⟩
  have z := linearMap_mem_of_realSpan (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm

theorem lieEnvelopeReduction_holds : LieEnvelopeReduction := fun l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif _ energyBounds minLie hBlock5 map_arithmeticAction2 defectIdeal => lie_envelope_dimension_holds l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif energyBounds minLie hBlock5 map_arithmeticAction2 defectIdeal

end Siegel2.uniformHeightOrSubspace.G
