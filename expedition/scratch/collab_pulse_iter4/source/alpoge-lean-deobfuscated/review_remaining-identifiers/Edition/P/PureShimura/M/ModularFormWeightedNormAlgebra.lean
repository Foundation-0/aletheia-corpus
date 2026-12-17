/- Reading edition
Develops the algebra of a weighted norm on complex functions over a period domain, proving
closure of holomorphy, polynomial growth, moderate growth and modular transformation laws
under sums, products and scalars, then assembles a large-degree construction.
-/

import Mathlib
import P.PureShimura.Z.ZilberPinkInputStatements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer

theorem realSquareMatrix_one2 {m : ℕ} : realSquareMatrix (1 : SquareMatrix m ℚ) = 1 := by
  unfold realSquareMatrix; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem mem_fixedSet_one_iff2 {D : Datum2} {y : Vec2 D.n ℝ} : y ∈ IsTrivialOn D (realSquareMatrix 1) ↔ y ∈ D.X := by
  simp [IsTrivialOn, realSquareMatrix_one2]

theorem mem_domain_of_mem_fixedSet2 {D : Datum2} {l : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} (h : y ∈ IsTrivialOn D (realSquareMatrix l)) : y ∈ D.X := by
  simp only [IsTrivialOn, Set.mem_setOf_eq] at h; exact h.1

theorem blockMinGram_nonneg (D : Datum2) (y : Vec2 D.n ℝ) : 0 ≤ blockMinGram D y := by
  unfold EntrywiseAnalyticAt.blockMinGram; exact norm_nonneg _

theorem normFromZero_nonneg2 (D : Datum2) (k : ℕ) (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : 0 ≤ norm2 D k f y := by
  unfold norm2; positivity

theorem normFromZero_zero2 (D : Datum2) (k : ℕ) (y : Vec2 D.n ℝ) : norm2 D k 0 y = 0 := by
  unfold norm2; simp

theorem normFromZero_sub_le2 (D : Datum2) (k : ℕ) (f g : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) :
    norm2 D k (f - g) y ≤ norm2 D k f y + norm2 D k g y := by
  unfold norm2; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem normFromZero_add_le2 (D : Datum2) (k : ℕ) (f g : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) :
    norm2 D k (f + g) y ≤ norm2 D k f y + norm2 D k g y := by
  unfold norm2; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem normFromZero_smul3 (D : Datum2) (k : ℕ) (c : ℂ) (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) :
    norm2 D k (c • f) y = ‖c‖ * norm2 D k f y := by
  unfold norm2; rw [Pi.smul_apply, norm_smul]; ring

theorem normFromZero_mul3 (D : Datum2) (a b : ℕ) (f g : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) :
    norm2 D (a + b) (f * g) y = norm2 D a f y * norm2 D b g y := by
  unfold norm2
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (blockMinGram_nonneg D y) a)]; ring

theorem isHolomorphic_add {D : Datum2} {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (f + g) := by
  unfold Datum2.IsHolomorphicAtIdentity at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem isHolomorphic_sub {D : Datum2} {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (f - g) := by
  unfold Datum2.IsHolomorphicAtIdentity at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem isHolomorphic_mul2 {D : Datum2} {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (f * g) := by
  unfold Datum2.IsHolomorphicAtIdentity at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem isHolomorphic_smul {D : Datum2} {f : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (c : ℂ) : D.IsHolomorphicAtIdentity (c • f) := by
  unfold Datum2.IsHolomorphicAtIdentity at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem isHolomorphic_zero {D : Datum2} : D.IsHolomorphicAtIdentity (0 : Vec2 D.n ℝ → ℂ) := by
  unfold Datum2.IsHolomorphicAtIdentity
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem polyGrowth_add {m : ℕ} {S : Set (Vec2 m ℝ)} {f g : Vec2 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y + g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨|C| + |C'|, j + j', fun y hy => ?_⟩
  have p1 : (1:ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have a1 : (1 + ‖y‖) ^ j ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have a2 : (1 + ‖y‖) ^ j' ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have q0 : 0 ≤ (1 + ‖y‖) ^ j := by positivity
  have hNormPowNonneg : 0 ≤ (1 + ‖y‖) ^ j' := by positivity
  have hLeftGrowthBound : C * (1 + ‖y‖) ^ j ≤ |C| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) q0) (mul_le_mul_of_nonneg_left a1 (abs_nonneg C))
  have hRightGrowthBound : C' * (1 + ‖y‖) ^ j' ≤ |C'| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C') hNormPowNonneg) (mul_le_mul_of_nonneg_left a2 (abs_nonneg C'))
  have := norm_add_le (f y) (g y)
  have := h y hy
  have := h' y hy
  nlinarith

theorem polyGrowth_neg {m : ℕ} {S : Set (Vec2 m ℝ)} {g : Vec2 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem polyGrowth_mul {m : ℕ} {S : Set (Vec2 m ℝ)} {f g : Vec2 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y * g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨C * C', j + j', fun y hy => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ j) * (C' * (1 + ‖y‖) ^ j') :=
        mul_le_mul (h y hy) (h' y hy) (norm_nonneg _) (le_trans (norm_nonneg _) (h y hy))
    _ = C * C' * ((1 + ‖y‖) ^ j * (1 + ‖y‖) ^ j') := by ring

theorem polyGrowth_const_mul {m : ℕ} {S : Set (Vec2 m ℝ)} {f : Vec2 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem asympMonotone_add2 {D : Datum2} {l : SquareMatrix D.n ℚ} {f g : Vec2 D.n ℝ → ℂ} (hf : SubdataAndModularForms.AsympMonotone D l f) (hg : SubdataAndModularForms.AsympMonotone D l g) :
    SubdataAndModularForms.AsympMonotone D l (f + g) := by
  unfold SubdataAndModularForms.AsympMonotone at *
  exact ⟨isHolomorphic_add hf.1 hg.1, polyGrowth_add hf.2 hg.2⟩

theorem asympMonotone_sub {D : Datum2} {l : SquareMatrix D.n ℚ} {f g : Vec2 D.n ℝ → ℂ} (hf : SubdataAndModularForms.AsympMonotone D l f) (hg : SubdataAndModularForms.AsympMonotone D l g) :
    SubdataAndModularForms.AsympMonotone D l (f - g) := by
  unfold SubdataAndModularForms.AsympMonotone at *
  refine ⟨isHolomorphic_sub hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := polyGrowth_add hf.2 (polyGrowth_neg hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem asympMonotone_mul2 {D : Datum2} {l : SquareMatrix D.n ℚ} {f g : Vec2 D.n ℝ → ℂ} (hf : SubdataAndModularForms.AsympMonotone D l f) (hg : SubdataAndModularForms.AsympMonotone D l g) :
    SubdataAndModularForms.AsympMonotone D l (f * g) := by
  unfold SubdataAndModularForms.AsympMonotone at *
  exact ⟨isHolomorphic_mul2 hf.1 hg.1, polyGrowth_mul hf.2 hg.2⟩

theorem asympMonotone_smul2 {D : Datum2} {l : SquareMatrix D.n ℚ} {f : Vec2 D.n ℝ → ℂ} (hf : SubdataAndModularForms.AsympMonotone D l f) (c : ℂ) :
    SubdataAndModularForms.AsympMonotone D l (c • f) := by
  unfold SubdataAndModularForms.AsympMonotone at *
  exact ⟨isHolomorphic_smul hf.1 c, polyGrowth_const_mul c hf.2⟩

theorem asympMonotone_zero2 {D : Datum2} {l : SquareMatrix D.n ℚ} : SubdataAndModularForms.AsympMonotone D l (0 : Vec2 D.n ℝ → ℂ) := by
  unfold SubdataAndModularForms.AsympMonotone
  exact ⟨isHolomorphic_zero, 0, 0, fun y _ => by simp⟩

theorem asympMonotone_of_one2 {D : Datum2} {u : Vec2 D.n ℝ → ℂ} (hu : SubdataAndModularForms.AsympMonotone D 1 u) (l : SquareMatrix D.n ℚ) : SubdataAndModularForms.AsympMonotone D l u := by
  unfold SubdataAndModularForms.AsympMonotone at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (mem_fixedSet_one_iff2.mpr (mem_domain_of_mem_fixedSet2 hy))⟩

theorem modular_transform_eq2 {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} {v : Vec2 D.n ℝ → ℂ} (hWitness : coefficientSpace D Γ 1 K v)
    {γ : IntGL D.n} (hγ : γ ∈ Γ) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : v (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ K * v y := by
  unfold coefficientSpace at hWitness
  exact hWitness.2 γ hγ (by rw [mul_one, one_mul]) y (mem_fixedSet_one_iff2.mpr hy)

theorem asympMonotone_of_coefficientSpace {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} {v : Vec2 D.n ℝ → ℂ} (hWitness : coefficientSpace D Γ 1 K v) :
    SubdataAndModularForms.AsympMonotone D 1 v := by
  unfold coefficientSpace at hWitness; exact hWitness.1

theorem coefficientSpace_add2 {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} {v w : Vec2 D.n ℝ → ℂ}
    (hWitness : coefficientSpace D Γ 1 K v) (hw : coefficientSpace D Γ 1 K w) : coefficientSpace D Γ 1 K (v + w) := by
  unfold coefficientSpace
  refine ⟨asympMonotone_add2 (asympMonotone_of_coefficientSpace hWitness) (asympMonotone_of_coefficientSpace hw), fun γ hγ _ y hy => ?_⟩
  have hy' := mem_fixedSet_one_iff2.mp hy
  simp only [Pi.add_apply]
  rw [modular_transform_eq2 hWitness hγ hy', modular_transform_eq2 hw hγ hy']; ring

theorem coefficientSpace_smul2 {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} {v : Vec2 D.n ℝ → ℂ}
    (hWitness : coefficientSpace D Γ 1 K v) (c : ℂ) : coefficientSpace D Γ 1 K (c • v) := by
  unfold coefficientSpace
  refine ⟨asympMonotone_smul2 (asympMonotone_of_coefficientSpace hWitness) c, fun γ hγ _ y hy => ?_⟩
  have hy' := mem_fixedSet_one_iff2.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [modular_transform_eq2 hWitness hγ hy']; ring

theorem coefficientSpace_zero2 {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} : coefficientSpace D Γ 1 K (0 : Vec2 D.n ℝ → ℂ) := by
  unfold coefficientSpace
  exact ⟨asympMonotone_zero2, fun γ _ _ y _ => by simp⟩

theorem hasUniformSpreadGain_mono2 {D : Datum2} {Z Z' : ℕ} {y : Vec2 D.n ℝ} (h : Z ≤ Z') (hT : IsReduced2 D Z y) : IsReduced2 D Z' y := by
  unfold IsReduced2 at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have hZLeZPrime : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have hZNonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ D.twistedKillingForm y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem approxFixedPair_mono {D : Datum2} {y₀ : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → SquareMatrix D.n ℚ} {x : Vec2 D.n ℝ} (h : nearTwistedFixedPoint D y₀ t η T l x) (hT : T ≤ T') : nearTwistedFixedPoint D y₀ t η T' l x := by
  unfold nearTwistedFixedPoint SubFamily at *
  obtain ⟨⟨hTBound, hWitnessAux, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨hasUniformSpreadGain_mono2 hT hTBound, hWitnessAux, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem projTorusParam_antitone2 {D : Datum2} {y₀ : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {η : ℝ} {Γ : Subgroup (IntGL D.n)}
    {B T T' k : ℕ} {f : QuasiperiodicLift D} (hT : ReducedPositionData D y₀ t η Γ B T k f) (h : T' ≤ T) : ReducedPositionData D y₀ t η Γ B T' k f := by
  unfold ReducedPositionData at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (approxFixedPair_mono hx h)⟩

theorem projTorusParam_mul_left2 {D : Datum2} {y₀ : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {η : ℝ} {Γ : Subgroup (IntGL D.n)}
    {B T k k₀ : ℕ} {f : QuasiperiodicLift D} {u : Vec2 D.n ℝ → ℂ} (hT : ReducedPositionData D y₀ t η Γ B T k f) (hu : coefficientSpace D Γ 1 k₀ u) :
    ReducedPositionData D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold ReducedPositionData everyAtom at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨asympMonotone_mul2 (asympMonotone_of_one2 (asympMonotone_of_coefficientSpace hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := modular_transform_eq2 hu hγ (mem_domain_of_mem_fixedSet2 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem projTorusParam_smul_sub2 {D : Datum2} {y₀ : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {η : ℝ} {Γ : Subgroup (IntGL D.n)}
    {B T K : ℕ} {F : QuasiperiodicLift D} {v : Vec2 D.n ℝ → ℂ} (hT : ReducedPositionData D y₀ t η Γ B T K F) (hWitness : coefficientSpace D Γ 1 K v) (c : ℂ) :
    ReducedPositionData D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold ReducedPositionData everyAtom at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨asympMonotone_smul2 (asympMonotone_sub (h1 i l hl y hy).1 (asympMonotone_of_one2 (asympMonotone_of_coefficientSpace hWitness) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := modular_transform_eq2 hWitness hγ (mem_domain_of_mem_fixedSet2 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]


theorem coefficientSpace_mono_subgroup {D : Datum2} {Γ Γ' : Subgroup (IntGL D.n)} {l : SquareMatrix D.n ℚ} {K : ℕ} {v : Vec2 D.n ℝ → ℂ}
    (hWitness : coefficientSpace D Γ' l K v) (h : Γ ≤ Γ') : coefficientSpace D Γ l K v := by
  unfold coefficientSpace at *
  exact ⟨hWitness.1, fun γ hγ => hWitness.2 γ (h hγ)⟩

theorem asympMonotone_sum {D : Datum2} {l : SquareMatrix D.n ℚ} {ι : Type} (s : Finset ι) (F : ι → Vec2 D.n ℝ → ℂ)
    (h : ∀ j ∈ s, SubdataAndModularForms.AsympMonotone D l (F j)) : SubdataAndModularForms.AsympMonotone D l (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (asympMonotone_zero2 (D := D) (l := l))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact asympMonotone_add2 (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem conj_eq_of_commute {D : Datum2} {γ : IntGL D.n} {l : SquareMatrix D.n ℚ} (h : queryKey γ * l = l * queryKey γ) : queryKey γ * l * queryKey γ⁻¹ = l := by
  have h1 : queryKey γ * queryKey γ⁻¹ = 1 := by
    unfold queryKey
    show ((↑γ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) * ((↑γ⁻¹ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) = 1
    rw [← Matrix.map_mul, Units.mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [h, mul_assoc, h1, mul_one]

theorem projTorusParam_linear_comb {D : Datum2} {y₀ : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {η : ℝ} {Γ : Subgroup (IntGL D.n)}
    {B T k m : ℕ} {f : Fin m → QuasiperiodicLift D} (hf : ∀ j, ReducedPositionData D y₀ t η Γ B T k (f j)) (a : Fin m → ℂ) :
    ReducedPositionData D y₀ t η Γ B T k (fun i l => ∑ j, a j • f j i l) := by
  unfold ReducedPositionData everyAtom at *
  refine ⟨fun i l hl y hy => ⟨asympMonotone_sum _ _ fun j _ => asympMonotone_smul2 ((hf j).1 i l hl y hy).1 (a j), fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((hf j).1 i l hl y hy).2 γ hγ]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hf j).2 l x hl hx]

theorem normFromZero_sum_le {D : Datum2} {k m : ℕ} (a : Fin m → ℂ) (F : Fin m → Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ)
    (h : ∀ j, norm2 D k (F j) y ≤ 1) : norm2 D k (∑ j, a j • F j) y ≤ ∑ j, ‖a j‖ := by
  unfold norm2 at *
  rw [Finset.sum_apply]
  calc ‖∑ j, (a j • F j) y‖ * √(blockMinGram D y ^ k) ≤ (∑ j, ‖(a j • F j) y‖) * √(blockMinGram D y ^ k) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ j, ‖a j‖ * (‖F j y‖ * √(blockMinGram D y ^ k)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ∑ j, ‖a j‖ * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = ∑ j, ‖a j‖ := by simp

theorem exponent_pow_le_bound (s B κ d₀ K Y outerExp baseExp2 e₁ c : ℕ) (hs : 2 ≤ s) (hK : K + 2 ≤ s) (hY : Y + 2 ≤ s)
    (hd : d₀ ≤ s ^ e₁) (he₁ : 1 ≤ e₁)
    (hc : 3 * (outerExp + (baseExp2 + e₁) * outerExp) + 2 * (5 ^ outerExp * 3 ^ ((baseExp2 + e₁) * outerExp) * ((baseExp2 + e₁) * outerExp + 1).factorial) + 1 ≤ c)
    (hB : s ^ c ≤ B)
    (hκ : (κ : ℝ) ≤ ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ baseExp2 + Real.log ((d₀ : ℝ) + 2) + 1) :
    (s + κ) ^ outerExp ≤ B := by
  obtain ⟨m, hm⟩ : ∃ m, m = (baseExp2 + e₁) * outerExp := ⟨_, rfl⟩
  rw [← hm] at hc
  have hc1 : 1 ≤ c := by omega
  have hSLePow : s ≤ s ^ c := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ c := Nat.pow_le_pow_right (by omega) hc1
  have hsB : s ≤ B := le_trans hSLePow hB
  have hTwoLeS : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hSPowLeB : ((s : ℝ)) ^ c ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log B := ⟨_, rfl⟩
  have hExpLEqB : Real.exp L = B := by rw [hL]; exact Real.exp_log hB0
  have hLNonneg : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hB1
  have hYAddTwoLeB : (Y : ℝ) + 2 ≤ B := by exact_mod_cast (by omega : Y + 2 ≤ B)
  have hLogSumLeOneAddL : Real.log ((B : ℝ) + Y + 2) ≤ 1 + L := by
    have h1 : Real.log ((B : ℝ) + Y + 2) ≤ Real.log (2 * B) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hB0.ne'] at h1
    have := Real.log_two_lt_d9
    rw [hL]; linarith
  have hLogSumNonneg : 0 ≤ Real.log ((B : ℝ) + Y + 2) := Real.log_nonneg (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = s + L + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hsA : (s : ℝ) ≤ A := by rw [hA]; linarith
  have hKAddTwoLeS : (K : ℝ) + 2 ≤ s := by exact_mod_cast hK
  have hP : ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ baseExp2 ≤ A ^ baseExp2 :=
    pow_le_pow_left₀ (by positivity) (by rw [hA]; linarith) baseExp2
  have hD : Real.log ((d₀ : ℝ) + 2) ≤ (s : ℝ) ^ e₁ + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d₀ + 2)
    have h2 : (d₀ : ℝ) ≤ (s : ℝ) ^ e₁ := by exact_mod_cast hd
    linarith
  have e1 : A ≤ A ^ (baseExp2 + e₁) := le_self_pow₀ hA1 (by omega)
  have e2 : A ^ baseExp2 ≤ A ^ (baseExp2 + e₁) := pow_le_pow_right₀ hA1 (by omega)
  have hSPowLeAPow : (s : ℝ) ^ e₁ ≤ A ^ (baseExp2 + e₁) :=
    le_trans (pow_le_pow_left₀ (by positivity) hsA e₁) (pow_le_pow_right₀ hA1 (by omega))
  have hOneLeAPow : (1 : ℝ) ≤ A ^ (baseExp2 + e₁) := one_le_pow₀ hA1
  have hsum : (s : ℝ) + κ ≤ 5 * A ^ (baseExp2 + e₁) := by linarith
  have hShiftedSPowBound : ((s : ℝ) + κ) ^ outerExp ≤ 5 ^ outerExp * A ^ m := by
    calc ((s : ℝ) + κ) ^ outerExp ≤ (5 * A ^ (baseExp2 + e₁)) ^ outerExp := pow_le_pow_left₀ (by positivity) hsum outerExp
      _ = 5 ^ outerExp * A ^ m := by rw [mul_pow, ← pow_mul, hm]
  have hOffsetPowLe : ((s : ℝ) + κ) ^ outerExp ≤ B := by
    refine le_trans hShiftedSPowBound ?_
    have hFourMulSLeCube : 4 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ s - 2))
        (by linarith : (0:ℝ) ≤ s + 2)]
    rcases le_or_gt L s with hLCase | hLCase
    · have hALe13 : A ≤ (s : ℝ) ^ 3 := by rw [hA]; linarith
      have h5 : (5 : ℝ) ≤ (s : ℝ) ^ 3 :=    by linarith
      calc (5 : ℝ) ^ outerExp * A ^ m ≤ ((s : ℝ) ^ 3) ^ outerExp * ((s : ℝ) ^ 3) ^ m :=
            mul_le_mul (pow_le_pow_left₀    (by norm_num) h5 outerExp) (pow_le_pow_left₀ (by linarith) hALe13 m)
              (by positivity) (by positivity)
        _ = (s : ℝ) ^ (3 * (outerExp + m)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
        _ ≤ (s : ℝ) ^ c := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ B := hSPowLeB
    · have hOneLeL : 1 ≤ L := by linarith
      have hALe13 : A ≤ 3 * L := by rw [hA]; linarith
      have hLc : (c : ℝ) / 2 ≤    L := by
        have h1 : Real.log ((s    : ℝ) ^ c) ≤ L := by rw [hL]; exact Real.log_le_log (by positivity) hSPowLeB
        rw [Real.log_pow] at h1
        have h2 : Real.log 2 ≤    Real.log s := Real.log_le_log (by norm_num) hTwoLeS
        have := Real.log_two_gt_d9
        have h3 : (c : ℝ) * (1/2) ≤ c * Real.log s := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hQ : ((5 ^ outerExp * 3 ^ m * (m + 1).factorial : ℕ) : ℝ) ≤ L := by
        have : ((2 * (5 ^ outerExp * 3 ^ m * (m + 1).factorial) : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega)
        push_cast at this ⊢; linarith
      push_cast at hQ
      have hfac : (0 : ℝ) < (m    + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have hPowDivFactorialLeExp := Real.pow_div_factorial_le_exp L hLNonneg (m + 1)
      rw [hExpLEqB] at hPowDivFactorialLeExp
      calc (5 : ℝ) ^ outerExp * A ^ m ≤ 5 ^ outerExp * (3 * L) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hALe13 m) (by positivity)
        _ = (5 ^ outerExp * 3 ^ m * (m + 1).factorial) * L ^ m / (m + 1).factorial := by
            rw [mul_pow, eq_div_iff hfac.ne']; ring
        _ ≤ L * L ^ m / (m + 1).factorial := by
            apply div_le_div_of_nonneg_right _ hfac.le
            exact mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = L ^ (m + 1) / (m +    1).factorial := by rw [pow_succ]; ring
        _ ≤ B := hPowDivFactorialLeExp
  exact_mod_cast hOffsetPowLe

open scoped BoundedContinuousFunction

def FixedPointTriple (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℚ) (B : ℕ) : Type :=
  {p : Fin 2 × SquareMatrix D.n ℚ × Vec2 D.n ℝ // HasCompatibleGaloisLift D B (t p.1) p.2.1 ∧ p.2.2 ∈ IsTrivialOn D (realSquareMatrix p.2.1)}

instance instTopologicalSpaceFixedPointTriple (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℚ) (B : ℕ) : TopologicalSpace (FixedPointTriple D t B) := ⊥

instance instDiscreteTopologyFixedPointTriple (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℚ) (B : ℕ) : DiscreteTopology (FixedPointTriple D t B) := ⟨rfl⟩

def weightedEval {D : Datum2} {t : Fin 2 → SquareMatrix D.n ℚ} {B : ℕ} (K : ℕ) (F : QuasiperiodicLift D) (p : FixedPointTriple D t B) : ℂ :=
  F p.1.1 p.1.2.1 p.1.2.2 * ((√(blockMinGram D p.1.2.2 ^ K) : ℝ) : ℂ)

theorem norm_weightedEval {D : Datum2} {t : Fin 2 → SquareMatrix D.n ℚ} {B : ℕ} (K : ℕ) (F : QuasiperiodicLift D) (p : FixedPointTriple D t B) :
    ‖weightedEval K F p‖ = norm2 D K (F p.1.1 p.1.2.1) p.1.2.2 := by
  unfold weightedEval norm2; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

def weightedEvalBounded {D : Datum2} {t : Fin 2 → SquareMatrix D.n ℚ} {B : ℕ} (K : ℕ) (F : QuasiperiodicLift D) (C : ℝ)
    (h : ∀ p : FixedPointTriple D t B, ‖weightedEval K F p‖ ≤ C) : FixedPointTriple D t B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfDiscrete (weightedEval K F) (2 * C) fun x y => by
    have := dist_le_norm_add_norm (weightedEval K F x) (weightedEval K F y); linarith [h x, h y]

theorem weightedEvalBounded_apply {D : Datum2} {t : Fin 2 → SquareMatrix D.n ℚ} {B : ℕ} (K : ℕ) (F : QuasiperiodicLift D) (C : ℝ)
    (h : ∀ p : FixedPointTriple D t B, ‖weightedEval K F p‖ ≤ C) (p : FixedPointTriple D t B) : weightedEvalBounded K F C h p = weightedEval K F p := rfl

def linearCombFamily {D : Datum2} {m : ℕ} (f : Fin m → QuasiperiodicLift D) (a : Fin m → ℂ) : QuasiperiodicLift D := fun i l => ∑ j, a j • f j i l

def mkFixedPointTriple {D : Datum2} {t : Fin 2 → SquareMatrix D.n ℚ} {B : ℕ} (i : Fin 2) (l : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ)
    (hl : HasCompatibleGaloisLift D B (t i) l) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) : FixedPointTriple D t B := Subtype.mk (i, l, y) ⟨hl, hy⟩

theorem large_degree_of_inputs : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → SubdataAndModularForms.coordinateDependenceTransfer → productApproxExpDecay → LargeWeightMultiplierExists → ZilberPink3 → linearRelationOfSpan := by
  intro hIdem hExistence hExistsOffset hSetAux hSubspaceEstimate η hη D₀ y₀ t₀ hEstimate n
  obtain ⟨outerExp, hOffsetSpec, -, hA⟩ := hExistsOffset η hη D₀ y₀ t₀ hEstimate n
  obtain ⟨baseExp2, hExponentSpec, -, hL⟩ := hSetAux D₀ y₀ t₀ hEstimate n
  obtain ⟨degreeExponent, hM⟩ := hExistence D₀ hEstimate.chartData2.1 n
  obtain ⟨c, hOffsetLeC, hExponentLeC, hc⟩ : ∃ c : ℕ, outerExp ≤ c ∧ baseExp2 ≤ c ∧ 3 * (outerExp + (baseExp2 + (degreeExponent + n + 1)) * outerExp) +
      2 * (5 ^ outerExp * 3 ^ ((baseExp2 + (degreeExponent + n + 1)) * outerExp) * ((baseExp2 + (degreeExponent + n + 1)) * outerExp + 1).factorial) + 1 ≤ c :=
    ⟨3 * (outerExp + (baseExp2 + (degreeExponent + n + 1)) * outerExp) + 2 * (5 ^ outerExp * 3 ^ ((baseExp2 + (degreeExponent + n + 1)) * outerExp) *
      ((baseExp2 + (degreeExponent + n + 1)) * outerExp + 1).factorial) + 1 + outerExp + baseExp2, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t hDimX hn hBC hExistsE Γ Y B hYSpec k k₀ N z f hk hk₀ hB hSpan hf
  have hΓ : Γ ≤ D.level2 3 := hYSpec.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := hIdem D
  have hGrowthPos : ∀ y ∈ D.X, 0 < blockMinGram D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have hTwoLeSum : 2 ≤ X + Y + 2 := by omega
  have hCLtTwoPow : c < 2 ^ c := Nat.lt_two_pow_self
  have hTwoPowLeSumPow : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left hTwoLeSum c
  have hOffsetLeKZero : outerExp ≤ k₀ := by omega
  have hXPowLeKZero : (X + 2) ^ baseExp2 ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) baseExp2) (Nat.pow_le_pow_right (by omega) hExponentLeC)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, hUZeroSpec, hUZeroAux, hUZeroBound⟩ := hL D ι X t hDimX hn hBC hExistsE B k₀ hXPowLeKZero
  have hUZeroCoeffSpace : coefficientSpace D Γ 1 k₀ u₀ := coefficientSpace_mono_subgroup hUZeroSpec.1 hΓ
  have hde : domainComplexDimension D ≤ n := by
    unfold domainComplexDimension complexDimension2
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ degreeExponent * Y * (k₀ + k + 1) ^ domainComplexDimension D := ⟨_, rfl⟩
  have hDZeroPowBound : d₀ ≤ (X + Y + k + k₀ + 2) ^ (degreeExponent + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ degreeExponent ≤ (X + Y + k + k₀ + 2) ^ degreeExponent := Nat.pow_le_pow_left (by omega) degreeExponent
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ domainComplexDimension D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ degreeExponent * Y * (k₀ + k + 1) ^ domainComplexDimension D ≤ (X + Y + k + k₀ + 2) ^ degreeExponent * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (degreeExponent + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ baseExp2 := ⟨_, rfl⟩
  have hOneLeB : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have hLogDZeroAddTwoNonneg : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  have hPAddLogLeKappa : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have hKappaUpper : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ baseExp2 + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 hLogDZeroAddTwoNonneg)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ outerExp ≤ B := by
    have := exponent_pow_le_bound (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y outerExp baseExp2 (degreeExponent + n + 1) c (by omega) (by omega) (by omega)
      hDZeroPowBound (by omega) hc hB hKappaUpper
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → Vec2 D.n ℝ → ℂ), (∀ i, coefficientSpace D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F hDimX hn hBC hYSpec h1 h2
  have hCombinationPowC : ∀ a, ReducedPositionData D (reindexRat ι y₀) t η Γ B (B ^ c) k (linearCombFamily f a) := fun a => projTorusParam_linear_comb (fun j => (hf j).1) a
  have hCombinationPowOffset : ∀ a, ReducedPositionData D (reindexRat ι y₀) t η Γ B (B ^ outerExp) k (linearCombFamily f a) :=
    fun a => projTorusParam_antitone2 (hCombinationPowC a) (Nat.pow_le_pow_right hB1 hOffsetLeC)
  have hFNormLeOne : ∀ j i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold normBoundedBy everyAtom at this; exact this
  have hCombinationNormLeSum : ∀ a i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k (linearCombFamily f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => normFromZero_sum_le a (fun j => f j i l) y (fun j => hFNormLeOne j i l hl y hy)
  have hCombinationCoeffSpace : ∀ a i l y, HasCompatibleGaloisLift D B (t i) l → y ∈ IsTrivialOn D (realSquareMatrix l) → coefficientSpace D Γ l k (linearCombFamily f a i l) := by
    intro a i l y hl hy
    have h := hCombinationPowC a
    unfold ReducedPositionData everyAtom at h
    unfold coefficientSpace
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [conj_eq_of_commute hcomm] at e
  have hCombinationBound : ∀ a i l y, HasCompatibleGaloisLift D B (t i) l → y ∈ IsTrivialOn D (realSquareMatrix l) → ∀ M : ℝ,
      (∀ y' ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * linearCombFamily f a i l) y' ≤ M) →
        norm2 D k (linearCombFamily f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have hNormImageNonempty : (norm2 D k (linearCombFamily f a i l) '' IsTrivialOn D (realSquareMatrix l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (norm2 D k (linearCombFamily f a i l) '' IsTrivialOn D (realSquareMatrix l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact hCombinationNormLeSum a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (hUZeroBound Γ Y k (linearCombFamily f a i l) _ i l hYSpec hl (hCombinationCoeffSpace a i l y hl hy)).2 hk
      (isLUB_csSup hNormImageNonempty hbdd)
    calc norm2 D k (linearCombFamily f a i l) y ≤ sSup (norm2 D k (linearCombFamily f a i l) '' IsTrivialOn D (realSquareMatrix l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le

  have hgb : ∀ j (p : FixedPointTriple D t B), ‖weightedEval (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_weightedEval]
    show norm2 D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [normFromZero_mul3]
    have a1 := hUZeroAux _ (mem_domain_of_mem_fixedSet2 p.2.2)
    have a2 := hFNormLeOne j _ _ p.2.1 _ p.2.2
    have a3 := normFromZero_nonneg2 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have hUZeroPointSpec := normFromZero_nonneg2 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (FixedPointTriple D t B →ᵇ ℂ),
      g = fun j => weightedEvalBounded (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have hCombinationPointSpec : ∀ (a : Fin (N + 1) → ℂ) (p : FixedPointTriple D t B),
      (∑ j, a j • g j) p = weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, weightedEvalBounded_apply, weightedEval, linearCombFamily, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (FixedPointTriple D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, coefficientSpace D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = weightedEval (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', coefficientSpace_add2 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold weightedEval; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, coefficientSpace_zero2, fun p => by simp [weightedEval]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, coefficientSpace_smul2 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold weightedEval; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hMemVIff : ∀ φ, φ ∈ V ↔ ∃ w, coefficientSpace D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = weightedEval (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have hRankVLeMin : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, coefficientSpace D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : FixedPointTriple D t B →ᵇ ℂ) p = weightedEval (k₀ + k) (fun _ _ => w) p := fun φ => (hMemVIff _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : FixedPointTriple D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(blockMinGram D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold weightedEval; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (mem_domain_of_mem_fixedSet2 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => hSpan.2 _ (hW φ).1
    choose b hb using hb
    have hBLinearIndependent : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := hBLinearIndependent.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2

  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (FixedPointTriple D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have hApproxInV : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have hCombinationNormLeM : ∀ i l y, HasCompatibleGaloisLift D B (t i) l → y ∈ IsTrivialOn D (realSquareMatrix l) → norm2 D k (linearCombFamily f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply hCombinationBound a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (mkFixedPointTriple i l y' hl hy')
      rw [hCombinationPointSpec, norm_weightedEval] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have hCombinationSmulEq : ∀ i l, linearCombFamily f a i l = (m : ℂ) • linearCombFamily f a' i l := by
      intro i l; funext y
      have hMComplexNeZero : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [linearCombFamily, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have hNormMEq : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have hNormalizedBound : normBoundedBy D t B k (linearCombFamily f a') 1 := by
      unfold normBoundedBy everyAtom; intro i l hl y hy
      have h1 := hCombinationNormLeM i l y hl hy
      rw [hCombinationSmulEq, normFromZero_smul3, hNormMEq] at h1
      nlinarith [normFromZero_nonneg2 D k (linearCombFamily f a' i l) y]
    obtain ⟨v', hv', hVPrimeApprox⟩ := hA D ι X t hDimX hn hBC hExistsE Γ Y B hYSpec k k₀ κ (linearCombFamily f a') u₀ hOffsetLeKZero hBA (hCombinationPowOffset a')
      hNormalizedBound hUZeroCoeffSpace hUZeroAux
    unfold normBoundedBy everyAtom at hVPrimeApprox
    have hExpNegKappaLeOne : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : FixedPointTriple D t B, ‖weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p -
        weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (hCombinationSmulEq p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p - weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a' i l - v') p := by
        unfold weightedEval
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(blockMinGram D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, hNormMEq, norm_weightedEval]
      exact mul_le_mul_of_nonneg_left (hVPrimeApprox _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : FixedPointTriple D t B, ‖weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [hCombinationPointSpec] at h2
      have h3 := norm_sub_norm_le (weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p)
        (weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨weightedEvalBounded (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (hMemVIff _).mpr ⟨(m : ℂ) • v', coefficientSpace_smul2 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - weightedEvalBounded (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, weightedEvalBounded_apply, hCombinationPointSpec]
      exact hdiff p
    have hMinAddTwoLe : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have hDZeroAddTwoPos : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have hExpProdLeInv : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log hDZeroAddTwoPos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - weightedEvalBounded (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul hMinAddTwoLe hnorm (norm_nonneg _) hDZeroAddTwoPos.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hExpProdLeInv hDZeroAddTwoPos.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ hDZeroAddTwoPos.ne', one_mul]
  have hSubspaceBound := hSubspaceEstimate (FixedPointTriple D t B →ᵇ ℂ) U V (min N d₀) hRankVLeMin hApproxInV
  have hGNotLinearIndependent : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have hGIndependentInU : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := hGIndependentInU.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans hSubspaceBound
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hGNotLinearIndependent
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold everyAtom
  intro i l hl y hy
  have hProductNormNonpos : ∀ y' ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * linearCombFamily f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (mkFixedPointTriple i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [hCombinationPointSpec] at h1
    have h2 := norm_weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) (mkFixedPointTriple i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := hCombinationBound a i l y hl hy 0 hProductNormNonpos
  rw [mul_zero] at h1
  have h2 : norm2 D k (linearCombFamily f a i l) y = 0 := le_antisymm h1 (normFromZero_nonneg2 _ _ _ _)
  unfold norm2 at h2
  have hsq : 0 < √(blockMinGram D y ^ k) := Real.sqrt_pos.mpr (pow_pos (hGrowthPos y (mem_domain_of_mem_fixedSet2 hy)) k)
  have h3 : ‖linearCombFamily f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [linearCombFamily, Finset.sum_apply] using h3

end PureShimura2.ModularFunctionBounds
