/- Reading edition
Shows that rescaling every member of a finite family by a nonzero constant scales spans,
suprema and lattices compatibly, so admissibility, vanishing weights, measure and
determinant bounds all survive the rescaling.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Classical

namespace InfiniteDepthScaling

section Span

variable {R K M : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M] [Module R M]
  [IsScalarTower R K M]

theorem span_smul_image_eq_map (c : K) (S : Set M) :
    Submodule.span R ((c • ·) '' S) =
      (Submodule.span R S).map (DistribSMul.toLinearMap R M c) := by
  rw [← Submodule.span_image]
  rfl

theorem mem_span_smul_image_iff {c : K} (hc : c ≠ 0) (S : Set M) (w : M) :
    w ∈ Submodule.span R ((c • ·) '' S) ↔ c⁻¹ • w ∈ Submodule.span R S := by
  rw [span_smul_image_eq_map, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [inv_smul_smul₀ hc] using hy
  · intro h
    exact ⟨_, h, by simp [smul_inv_smul₀ hc]⟩

end Span

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem sup_mul_left {ι : Type} {V : ValuationSubring F} (s : Finset ι) (a : V.ValueGroup) (f : ι → V.ValueGroup) :
    (s.sup fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih]
    exact (Monotone.map_sup (f := (a * ·)) (fun _ _ h => mul_le_mul_right h a) _ _).symm

theorem valuation_algebraMap_eq_one3 {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 :=
  (V.valuation_eq_one_iff ⟨_, hV c⟩).1
    (IsUnit.of_mul_eq_one (a := (⟨_, hV c⟩ : V)) ⟨_, hV c⁻¹⟩ (by ext; simp [hc]))

variable {c : Ω} (d : Finset (GeneratorDatum Ω F ρ))

theorem directions_image_scale_eq : ((hNegS (d.image (GeneratorDatum.scale15 c)) : Finset (Fin ρ → Ω)) : Set (Fin ρ → Ω)) =
    (c • ·) '' (hNegS d : Set (Fin ρ → Ω)) := by
  simp only [hNegS, Finset.coe_image, Set.image_image]
  rfl

theorem tensors_image_scale_eq : ((auxiliaryImage (d.image (GeneratorDatum.scale15 c)) : Finset (SubFamily F ρ)) : Set (SubFamily F ρ)) =
    (algebraMap Ω F c • ·) '' (auxiliaryImage d : Set (SubFamily F ρ)) := by
  simp only [auxiliaryImage, Finset.coe_image, Set.image_image]
  congr 1
  funext i
  exact (algebraMap_smul F c i.g).symm

theorem sMax_scale_eq (V : ValuationSubring F) :
    supScalarValuation (d.image (GeneratorDatum.scale15 c)) V = V.valuation (algebraMap Ω F c) * supScalarValuation d V := by
  unfold supScalarValuation
  rw [Finset.sup_image, ← sup_mul_left]
  congr 1
  funext i
  simp [GeneratorDatum.scale15, Algebra.smul_def]

theorem secondSup_scale_eq (V : ValuationSubring F) :
    supSecondValuation (d.image (GeneratorDatum.scale15 c)) V = V.valuation (algebraMap Ω F c) * supSecondValuation d V := by
  unfold supSecondValuation
  rw [Finset.sup_image, ← sup_mul_left]
  congr 1
  funext i
  simp [GeneratorDatum.scale15, Algebra.smul_def]

variable {d}

theorem lattice_scale_eq (b : Valuation Ω ℝ≥0) (hc : c ≠ 0) : coefficientLattice b (d.image (GeneratorDatum.scale15 c)) = coefficientLattice b d := by
  ext v
  simp only [coefficientLattice, Set.mem_ofPred_eq, Finset.forall_mem_image]
  refine forall₂_congr fun i _ => ?_
  rw [directions_image_scale_eq, mem_span_smul_image_iff hc, smul_smul]
  have h : c⁻¹ * (i.scale15 c).c = i.c := by simp [GeneratorDatum.scale15, hc]
  rw [h]

theorem rectangleRep_scale {E P : Set (Fin ρ → Ω)} {G : Set (SubFamily F ρ)} {V : ValuationSubring F} {u x σ : F}
    (hc : c ≠ 0) (h : LocalSpanPresentation E P G V u x σ) :
    LocalSpanPresentation E ((c • ·) '' P) ((algebraMap Ω F c • ·) '' G) V (algebraMap Ω F c * u) x (algebraMap Ω F c * σ) := by
  obtain ⟨p, hp, ⟨c₀, p₀, hp₀, rfl⟩, w, hw⟩ := h
  refine ⟨c₀ • p₀, hp, ⟨c₀ / c, c • p₀, ⟨p₀, hp₀, rfl⟩, ?_⟩, algebraMap Ω F c • w, ?_⟩
  · rw [smul_smul, div_mul_cancel₀ _ hc]
  have key : (fun e => (algebraMap Ω F c * u) • up F e) '' E ∪
      {((algebraMap Ω F c * u) / x) • up F (c₀ • p₀), (algebraMap Ω F c • w, algebraMap Ω F c * σ)} =
      (algebraMap Ω F c • ·) '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c₀ • p₀), (w, σ)}) := by
    rw [Set.image_union, Set.image_pair, Set.image_image]
    congr 1
    · congr 1
      funext e
      rw [smul_smul]
    · rw [smul_smul, mul_div_assoc]
      rfl
  rw [key, span_smul_image_eq_map, span_smul_image_eq_map, hw]

variable {t : Ω} {E : Ext Ω F ρ r} {n : ℕ} {b : Valuation Ω ℝ≥0}

theorem admissible_scale (hc : c ≠ 0) (h : PreservesConstantsAndValuation E n d) : PreservesConstantsAndValuation E n (d.image (GeneratorDatum.scale15 c)) where
  base := by
    obtain ⟨⟨i, hi, hci⟩, hs⟩ := h.base
    refine ⟨⟨i.scale15 c, Finset.mem_image_of_mem _ hi, mul_ne_zero hc hci⟩, ?_⟩
    rw [directions_image_scale_eq, eq_top_iff]
    intro v _
    rw [mem_span_smul_image_iff hc, hs]
    trivial
  sec V hV := by
    have h1 := valuation_algebraMap_eq_one3 hV hc
    obtain ⟨h₁, h₂, h₃⟩ := h.sec V hV
    refine ⟨by rw [sMax_scale_eq, h1, one_mul, h₁], by rw [secondSup_scale_eq, h1, one_mul, h₂], ?_⟩
    intro i' hi' j
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have e : (i.scale15 c).g.1 j - (i.scale15 c).g.2 * E.localCorrection2 V j = algebraMap Ω F c * (i.g.1 j - i.g.2 * E.localCorrection2 V j) := by
      simp only [GeneratorDatum.scale15, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      simp only [Algebra.smul_def]
      ring
    rw [sMax_scale_eq, h1, one_mul, e, map_mul, h1, one_mul]
    exact h₃ i hi j

theorem vanishingWeights_scale (hc : c ≠ 0) {V : ValuationSubring F} (h : LocalSpanValuationCondition t E b d V) : LocalSpanValuationCondition t E b (d.image (GeneratorDatum.scale15 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, hSigmaSpec, heq⟩ := h
  refine ⟨algebraMap Ω F c * u, x, algebraMap Ω F c * σ, mul_ne_zero hC hu, hx, mul_ne_zero hC hσ,
    by rw [map_mul, hvu, sMax_scale_eq], hxV, ?_, ?_⟩
  · rw [lattice_scale_eq b hc, directions_image_scale_eq, tensors_image_scale_eq]
    exact rectangleRep_scale hc hSigmaSpec
  · rw [map_mul] at heq
    have := congrArg (V.valuation (algebraMap Ω F c) ^ 3 * ·) heq
    simp only [map_mul, mul_pow] at this ⊢
    simpa only [mul_assoc, mul_left_comm] using this

theorem logSpan_scale (hc : c ≠ 0) {V : ValuationSubring F} (h : logFormSpanCondition E d V) : logFormSpanCondition E (d.image (GeneratorDatum.scale15 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  intro i' hi'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
  have hSetEq : {ω | ∃ i' ∈ d.image (GeneratorDatum.scale15 c), ∃ i'' ∈ d.image (GeneratorDatum.scale15 c), ω = i'.s • logDerivativePair E.a E.X.D i''.φ} =
      (algebraMap Ω F c • ·) '' {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • logDerivativePair E.a E.X.D i''.φ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨leftElem, h1, rfl⟩, _, ⟨rightElem2, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨leftElem, h1, rightElem2, h2, rfl⟩, by rw [show (leftElem.scale15 c).s = algebraMap Ω F c * leftElem.s from Algebra.smul_def c leftElem.s, mul_smul]; rfl⟩
    · rintro ⟨_, ⟨leftElem, h1, rightElem2, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨leftElem, h1, rfl⟩, _, ⟨rightElem2, h2, rfl⟩, by rw [show (leftElem.scale15 c).s = algebraMap Ω F c * leftElem.s from Algebra.smul_def c leftElem.s, mul_smul]; rfl⟩
  have hRhoScale : contractPair E.κ (i.scale15 c).g = algebraMap Ω F c • contractPair E.κ i.g := by
    rw [← rhoLinear_apply, ← rhoLinear_apply, ← map_smul]
    congr 1
    exact (algebraMap_smul F c i.g).symm
  rw [hSetEq, mem_span_smul_image_iff hC, hRhoScale, inv_smul_smul₀ hC]
  exact h i hi

theorem measureBound_scale {μ : Place5 Ω F → ℝ} (h : depthCondition t E b d μ) : depthCondition t E b (d.image (GeneratorDatum.scale15 c)) μ := by
  intro y V hV
  obtain ⟨c₀, hc₀, hl, hle⟩ := h y V hV
  refine ⟨c₀, hc₀, hl, ?_⟩
  rw [sMax_scale_eq, secondSup_scale_eq]
  have := mul_le_mul_right hle (V.valuation (algebraMap Ω F c) ^ 3)
  simp only [mul_pow] at this ⊢
  simpa only [mul_assoc, mul_left_comm] using this

theorem weightedHeight_smul_eq [IsCurveFunctionField Ω F] (hM : OrderMul) (hC : orderConstZero) (X : Frame Ω F) (μ : Place5 Ω F → ℝ) (m : ℤ)
    {a : Ω} (ha : a ≠ 0) (q : F) : weightedDivisorSum X μ m (a • q) = weightedDivisorSum X μ m q := by
  have : principalDivisor Ω (a • q) = principalDivisor Ω q := by
    unfold principalDivisor
    congr 1
    funext P
    rw [Algebra.smul_def]
    exact P.order_const_mul hM hC ha q
  rw [weightedDivisorSum, weightedDivisorSum, this]

theorem count_scale [IsCurveFunctionField Ω F] (hM : OrderMul) (hO : orderConstZero) (hc : c ≠ 0) {μ : Place5 Ω F → ℝ}
    {𝒱 : Finset (ValuationSubring F)} {z : ℝ} (h : Count2 t E n b d μ 𝒱 z) :
    Count2 t E n b (d.image (GeneratorDatum.scale15 c)) μ 𝒱 z where
  published_result := h.published_result
  depth := measureBound_scale h.depth
  top q hq hqPos2 hWitness := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) hqPos2
    have := h.top (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, hWitness V hV, secondSup_scale_eq, ← mul_assoc, e, one_mul]
    rwa [weightedHeight_smul_eq hM hO _ _ _ (inv_ne_zero hc)] at this
  twist q hq hqPos2 hWitness := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) hqPos2
    have := h.twist (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, hWitness V hV, sMax_scale_eq, ← mul_assoc, e, one_mul]
    rwa [weightedHeight_smul_eq hM hO _ _ _ (inv_ne_zero hc)] at this
  can := h.can

theorem coordDual_scale (hc : c ≠ 0) (h : AdmissibleLocalExtensionData L t E n b d) : AdmissibleLocalExtensionData L t E n b (d.image (GeneratorDatum.scale15 c)) where
  adm := admissible_scale hc h.adm
  span5 V hV := vanishingWeights_scale hc (h.span5 V hV)
  log V hV := logSpan_scale hc (h.log V hV)
  hPreserved3 := by
    rw [lattice_scale_eq b hc]
    exact h.hPreserved3

theorem detBound_scale (hc : c ≠ 0) {z y : ℝ} (h : determinantDropBound E b d z y) : determinantDropBound E b (d.image (GeneratorDatum.scale15 c)) z y := by
  unfold determinantDropBound at h ⊢
  rw [lattice_scale_eq b hc]
  exact h

end InfiniteDepthScaling

open InfiniteDepthScaling in
theorem scaling_invariance_proof : InfiniteDepthScalingOfInputs := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b n d y c hc hG
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨coordDual_scale hc hF, z, μ, 𝒱, detBound_scale hc hP, count_scale k.saturated_of_lift_base.existence3 k.saturated_of_lift_base.valZero hc hC⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
