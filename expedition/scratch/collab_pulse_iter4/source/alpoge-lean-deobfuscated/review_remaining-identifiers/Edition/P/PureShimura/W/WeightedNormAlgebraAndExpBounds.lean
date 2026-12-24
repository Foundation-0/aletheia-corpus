/- Reading edition
Repeats the weighted norm and modular form closure lemmas, adds identity equivariance and
denominator facts, proves elementary exponential versus power-of-one-half inequalities,
and combines them into a large-degree implication.
-/

import Mathlib
import P.PureShimura.M.ModularFunctionBoundStatements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open Siegel2 (CoordinateFamily MatrixFamily EventuallyOnPositiveMultiples)

theorem realSquareMatrix_one {m : ℕ} : realSquareMatrix (1 : SquareMatrix m ℚ) = 1 := by
  unfold realSquareMatrix; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem mem_fixedSet_one_iff {D : Datum2} {y : Vec2 D.n ℝ} : y ∈ IsTrivialOn D (realSquareMatrix 1) ↔ y ∈ D.X := by
  simp [IsTrivialOn, realSquareMatrix_one]

theorem mem_domain_of_mem_fixedSet {D : Datum2} {l : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} (h : y ∈ IsTrivialOn D (realSquareMatrix l)) : y ∈ D.X := by
  simp only [IsTrivialOn, Set.mem_setOf_eq] at h; exact h.1

theorem blockMinGram_nonneg2 (D : Datum2) (y : Vec2 D.n ℝ) : 0 ≤ blockMinGram D y := by
  unfold EntrywiseAnalyticAt.blockMinGram; exact norm_nonneg _

theorem normFromZero_nonneg (D : Datum2) (k : ℕ) (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : 0 ≤ norm2 D k f y := by
  unfold norm2; positivity

theorem normFromZero_zero (D : Datum2) (k : ℕ) (y : Vec2 D.n ℝ) : norm2 D k 0 y = 0 := by
  unfold norm2; simp

theorem normFromZero_sub_le (D : Datum2) (k : ℕ) (f g : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) :
    norm2 D k (f - g) y ≤ norm2 D k f y + norm2 D k g y := by
  unfold norm2; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem normFromZero_add_le (D : Datum2) (k : ℕ) (f g : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) :
    norm2 D k (f + g) y ≤ norm2 D k f y + norm2 D k g y := by
  unfold norm2; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem normFromZero_smul (D : Datum2) (k : ℕ) (c : ℂ) (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) :
    norm2 D k (c • f) y = ‖c‖ * norm2 D k f y := by
  unfold norm2; rw [Pi.smul_apply, norm_smul]; ring

theorem normFromZero_mul (D : Datum2) (a b : ℕ) (f g : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) :
    norm2 D (a + b) (f * g) y = norm2 D a f y * norm2 D b g y := by
  unfold norm2
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (blockMinGram_nonneg2 D y) a)]; ring

theorem isHolomorphic_add2 {D : Datum2} {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (f + g) := by
  unfold Datum2.IsHolomorphicAtIdentity at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem isHolomorphic_sub2 {D : Datum2} {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (f - g) := by
  unfold Datum2.IsHolomorphicAtIdentity at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem isHolomorphic_mul {D : Datum2} {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (f * g) := by
  unfold Datum2.IsHolomorphicAtIdentity at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem isHolomorphic_smul2 {D : Datum2} {f : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (c : ℂ) : D.IsHolomorphicAtIdentity (c • f) := by
  unfold Datum2.IsHolomorphicAtIdentity at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem isHolomorphic_zero2 {D : Datum2} : D.IsHolomorphicAtIdentity (0 : Vec2 D.n ℝ → ℂ) := by
  unfold Datum2.IsHolomorphicAtIdentity
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem polyGrowth_add2 {m : ℕ} {S : Set (Vec2 m ℝ)} {f g : Vec2 m ℝ → ℂ}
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

theorem polyGrowth_neg2 {m : ℕ} {S : Set (Vec2 m ℝ)} {g : Vec2 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem polyGrowth_mul2 {m : ℕ} {S : Set (Vec2 m ℝ)} {f g : Vec2 m ℝ → ℂ}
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

theorem polyGrowth_const_mul2 {m : ℕ} {S : Set (Vec2 m ℝ)} {f : Vec2 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem asympMonotone_add {D : Datum2} {l : SquareMatrix D.n ℚ} {f g : Vec2 D.n ℝ → ℂ} (hf : SubdataAndModularForms.AsympMonotone D l f) (hg : SubdataAndModularForms.AsympMonotone D l g) :
    SubdataAndModularForms.AsympMonotone D l (f + g) := by
  unfold SubdataAndModularForms.AsympMonotone at *
  exact ⟨isHolomorphic_add2 hf.1 hg.1, polyGrowth_add2 hf.2 hg.2⟩

theorem asympMonotone_sub2 {D : Datum2} {l : SquareMatrix D.n ℚ} {f g : Vec2 D.n ℝ → ℂ} (hf : SubdataAndModularForms.AsympMonotone D l f) (hg : SubdataAndModularForms.AsympMonotone D l g) :
    SubdataAndModularForms.AsympMonotone D l (f - g) := by
  unfold SubdataAndModularForms.AsympMonotone at *
  refine ⟨isHolomorphic_sub2 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := polyGrowth_add2 hf.2 (polyGrowth_neg2 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem asympMonotone_mul {D : Datum2} {l : SquareMatrix D.n ℚ} {f g : Vec2 D.n ℝ → ℂ} (hf : SubdataAndModularForms.AsympMonotone D l f) (hg : SubdataAndModularForms.AsympMonotone D l g) :
    SubdataAndModularForms.AsympMonotone D l (f * g) := by
  unfold SubdataAndModularForms.AsympMonotone at *
  exact ⟨isHolomorphic_mul hf.1 hg.1, polyGrowth_mul2 hf.2 hg.2⟩

theorem asympMonotone_smul {D : Datum2} {l : SquareMatrix D.n ℚ} {f : Vec2 D.n ℝ → ℂ} (hf : SubdataAndModularForms.AsympMonotone D l f) (c : ℂ) :
    SubdataAndModularForms.AsympMonotone D l (c • f) := by
  unfold SubdataAndModularForms.AsympMonotone at *
  exact ⟨isHolomorphic_smul2 hf.1 c, polyGrowth_const_mul2 c hf.2⟩

theorem asympMonotone_zero {D : Datum2} {l : SquareMatrix D.n ℚ} : SubdataAndModularForms.AsympMonotone D l (0 : Vec2 D.n ℝ → ℂ) := by
  unfold SubdataAndModularForms.AsympMonotone
  exact ⟨isHolomorphic_zero2, 0, 0, fun y _ => by simp⟩

theorem asympMonotone_of_one {D : Datum2} {u : Vec2 D.n ℝ → ℂ} (hu : SubdataAndModularForms.AsympMonotone D 1 u) (l : SquareMatrix D.n ℚ) : SubdataAndModularForms.AsympMonotone D l u := by
  unfold SubdataAndModularForms.AsympMonotone at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (mem_fixedSet_one_iff.mpr (mem_domain_of_mem_fixedSet hy))⟩

theorem modular_transform_eq {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} {v : Vec2 D.n ℝ → ℂ} (hWitness : coefficientSpace D Γ 1 K v)
    {γ : IntGL D.n} (hγ : γ ∈ Γ) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : v (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ K * v y := by
  unfold coefficientSpace at hWitness
  exact hWitness.2 γ hγ (by rw [mul_one, one_mul]) y (mem_fixedSet_one_iff.mpr hy)

theorem asympMonotone_of_coefficientSpace2 {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} {v : Vec2 D.n ℝ → ℂ} (hWitness : coefficientSpace D Γ 1 K v) :
    SubdataAndModularForms.AsympMonotone D 1 v := by
  unfold coefficientSpace at hWitness; exact hWitness.1

theorem coefficientSpace_add {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} {v w : Vec2 D.n ℝ → ℂ}
    (hWitness : coefficientSpace D Γ 1 K v) (hw : coefficientSpace D Γ 1 K w) : coefficientSpace D Γ 1 K (v + w) := by
  unfold coefficientSpace
  refine ⟨asympMonotone_add (asympMonotone_of_coefficientSpace2 hWitness) (asympMonotone_of_coefficientSpace2 hw), fun γ hγ _ y hy => ?_⟩
  have hy' := mem_fixedSet_one_iff.mp hy
  simp only [Pi.add_apply]
  rw [modular_transform_eq hWitness hγ hy', modular_transform_eq hw hγ hy']; ring

theorem coefficientSpace_smul {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} {v : Vec2 D.n ℝ → ℂ}
    (hWitness : coefficientSpace D Γ 1 K v) (c : ℂ) : coefficientSpace D Γ 1 K (c • v) := by
  unfold coefficientSpace
  refine ⟨asympMonotone_smul (asympMonotone_of_coefficientSpace2 hWitness) c, fun γ hγ _ y hy => ?_⟩
  have hy' := mem_fixedSet_one_iff.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [modular_transform_eq hWitness hγ hy']; ring

theorem coefficientSpace_zero {D : Datum2} {Γ : Subgroup (IntGL D.n)} {K : ℕ} : coefficientSpace D Γ 1 K (0 : Vec2 D.n ℝ → ℂ) := by
  unfold coefficientSpace
  exact ⟨asympMonotone_zero, fun γ _ _ y _ => by simp⟩

theorem hasUniformSpreadGain_mono {D : Datum2} {Z Z' : ℕ} {y : Vec2 D.n ℝ} (h : Z ≤ Z') (hT : IsReduced2 D Z y) : IsReduced2 D Z' y := by
  unfold IsReduced2 at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have hDataZ : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have hZNonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ D.twistedKillingForm y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem approxFixedPair_mono2 {D : Datum2} {y₀ : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → SquareMatrix D.n ℚ} {x : Vec2 D.n ℝ} (h : nearTwistedFixedPoint D y₀ t η T l x) (hT : T ≤ T') : nearTwistedFixedPoint D y₀ t η T' l x := by
  unfold nearTwistedFixedPoint SubFamily at *
  obtain ⟨⟨hCase5, hc, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨hasUniformSpreadGain_mono hT hCase5, hc, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem projTorusParam_antitone {D : Datum2} {y₀ : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {η : ℝ} {Γ : Subgroup (IntGL D.n)}
    {B T T' k : ℕ} {f : QuasiperiodicLift D} (hT : ReducedPositionData D y₀ t η Γ B T k f) (h : T' ≤ T) : ReducedPositionData D y₀ t η Γ B T' k f := by
  unfold ReducedPositionData at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (approxFixedPair_mono2 hx h)⟩

theorem projTorusParam_mul_left {D : Datum2} {y₀ : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {η : ℝ} {Γ : Subgroup (IntGL D.n)}
    {B T k k₀ : ℕ} {f : QuasiperiodicLift D} {u : Vec2 D.n ℝ → ℂ} (hT : ReducedPositionData D y₀ t η Γ B T k f) (hu : coefficientSpace D Γ 1 k₀ u) :
    ReducedPositionData D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold ReducedPositionData everyAtom at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨asympMonotone_mul (asympMonotone_of_one (asympMonotone_of_coefficientSpace2 hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := modular_transform_eq hu hγ (mem_domain_of_mem_fixedSet hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem projTorusParam_smul_sub {D : Datum2} {y₀ : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {η : ℝ} {Γ : Subgroup (IntGL D.n)}
    {B T K : ℕ} {F : QuasiperiodicLift D} {v : Vec2 D.n ℝ → ℂ} (hT : ReducedPositionData D y₀ t η Γ B T K F) (hWitness : coefficientSpace D Γ 1 K v) (c : ℂ) :
    ReducedPositionData D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold ReducedPositionData everyAtom at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨asympMonotone_smul (asympMonotone_sub2 (h1 i l hl y hy).1 (asympMonotone_of_one (asympMonotone_of_coefficientSpace2 hWitness) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := modular_transform_eq hWitness hγ (mem_domain_of_mem_fixedSet hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]

theorem isEquivariant_one (D : Datum2) : D.EquivariantBasisChanges D 1 := by
  unfold Datum2.EquivariantBasisChanges Datum2.Hom
  refine ⟨by simp [Matrix.rank_one], rfl, fun x => by simp, fun y hy => ?_⟩
  rw [show ((1 : SquareMatrix D.n ℚ).map (Rat.cast : ℚ → ℝ)) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one,
    Matrix.one_mulVec]
  exact hy

theorem denomBound_one {D : Datum2} : hasBoundedDenominator 1 (1 : SquareMatrix D.n ℚ) := by
  refine ⟨1, one_pos, le_rfl, fun i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]

theorem exp_neg_le_half_pow (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (2⁻¹ : ℝ) ^ m := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : Real.exp (-1) ≤ 2⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h2
  calc Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

theorem half_pow_two_mul_le_exp_neg (κ : ℕ) : (2⁻¹ : ℝ) ^ (2 * κ) ≤ Real.exp (-(κ : ℝ)) := by
  have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have h1 : (2⁻¹ : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    calc (2⁻¹ : ℝ) ^ 2 = 4⁻¹ := by norm_num
      _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h4
  calc (2⁻¹ : ℝ) ^ (2 * κ) = ((2⁻¹ : ℝ) ^ 2) ^ κ := pow_mul _ _ _
    _ ≤ (Real.exp (-1)) ^ κ := pow_le_pow_left₀ (by positivity) h1 κ
    _ = Real.exp (-(κ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem exp_tail_sum_le_half_pow (cS κ : ℕ) : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) +
    2 * (((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ))) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
  have hx : ((2 * κ + 2 * cS + 3 : ℕ) : ℝ) = ((2 * κ : ℕ) : ℝ) + ((2 * cS + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hx, neg_add, Real.exp_add]
  have ha : Real.exp (-((2 * κ : ℕ) : ℝ)) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := exp_neg_le_half_pow (2 * κ)
  have hb := mul_exp_neg_le_one ((2 * cS + 3 : ℕ) : ℝ)
  have ha0 := (Real.exp_pos (-((2 * κ : ℕ) : ℝ))).le
  have hExpNonneg := (Real.exp_pos (-((2 * cS + 3 : ℕ) : ℝ))).le
  have hm := mul_le_mul_of_nonneg_left hb ha0
  push_cast at ha ha0 hExpNonneg hb hm ⊢
  nlinarith

theorem exponent_tower_le (W k k₀ κ cS depth12 : ℕ) :
    (W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ depth12 + 2) ^ cS ≤
      (W + k + k₀ + κ + 2) ^ ((2 * cS + 10) * (depth12 + 2) * (cS + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = W + k + k₀ + κ + 2 := ⟨_, rfl⟩
  rw [← hs]
  have hTwoLeS : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hb : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ (2 * cS + 8) * s := by
    have : cS * 2 ≤ cS * s := Nat.mul_le_mul_left _ hTwoLeS
    nlinarith
  have hA' : 2 * cS + 8 ≤ s ^ (2 * cS + 8) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hTwoLeS _)
  have hb' : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ s ^ (2 * cS + 9) := by
    calc _ ≤ (2 * cS + 8) * s := hb
      _ ≤ s ^ (2 * cS + 8) * s := Nat.mul_le_mul_right _ hA'
      _ = s ^ (2 * cS + 9) := (pow_succ s _).symm
  have hDataZ : (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ depth12 ≤ s ^ ((2 * cS + 9) * (depth12 + 1)) := by
    calc _ ≤ (s ^ (2 * cS + 9)) ^ depth12 := Nat.pow_le_pow_left hb' depth12
      _ = s ^ ((2 * cS + 9) * depth12) := (pow_mul s _ depth12).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.mul_le_mul_left _ (Nat.le_succ depth12))
  have hSLePow : s ≤ s ^ ((2 * cS + 9) * (depth12 + 1)) := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hsum : W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ depth12 + 2 ≤
      s ^ ((2 * cS + 9) * (depth12 + 1) + 1) := by
    have h1 : W + (k₀ + k) + 2 ≤ s := by omega
    have h2 : s ^ ((2 * cS + 9) * (depth12 + 1)) * 2 ≤ s ^ ((2 * cS + 9) * (depth12 + 1)) * s := Nat.mul_le_mul_left _ hTwoLeS
    rw [pow_succ]; omega
  have hExpBound : ((2 * cS + 9) * (depth12 + 1) + 1) * cS ≤ (2 * cS + 10) * (depth12 + 2) * (cS + 1) := by
    have e1 : (2 * cS + 9) * (depth12 + 1) + 1 ≤ (2 * cS + 10) * (depth12 + 2) := by nlinarith
    exact Nat.mul_le_mul e1 (Nat.le_succ cS)
  calc _ ≤ (s ^ ((2 * cS + 9) * (depth12 + 1) + 1)) ^ cS := Nat.pow_le_pow_left hsum cS
    _ = s ^ (((2 * cS + 9) * (depth12 + 1) + 1) * cS) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hs1 hExpBound

theorem large_degree_of_universal_and_quotient : productApproxOfApprox := by
  intro hS hD η hη D₀ y₀ t₀ hTZero n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ hTZero n
  obtain ⟨depth12, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (depth12 + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t hDimX hn hBC hExistsE Γ Y B hYSpec k k₀ κ f u₀ hk₀ hB hT hMain hAux hUZeroEstimate
  have hAbsDetLeX : |(killingMatrix2 D.L ℤ).det| ≤ (X : ℤ) := by unfold AdmissibleExtension at hBC; exact hBC.2.2.2.2.1
  have hDetSpec := hD' D X hn hDimX hAbsDetLeX
  have hSc := hS' D ι X t hDimX hn hBC hExistsE Γ Y B hYSpec
  have hCSAddOneLeBound : cS + 1 ≤ (2 * cS + 10) * (depth12 + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hKZeroPos : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have hCSLeKSum : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have hSectionEstimate : ∀ (K κ' : ℕ) (C : ℝ) (w : Vec2 D.n ℝ → ℂ), 0 < K → 1 ≤ C → coefficientSpace D Γ 1 K w →
      (∀ y ∈ D.X, norm2 D K w y ≤ C) → ∀ y ∈ D.X, ¬ IsReduced2 D ((X + Y + 1 + K + κ' + 2) ^ depth12) y →
        norm2 D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy hCase5
    have hCPos : 0 < C := by linarith
    have hNormInvC : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hCPos.le]
    have hb : ∀ y ∈ IsTrivialOn D (realSquareMatrix 1), norm2 D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [normFromZero_smul, hNormInvC]
      exact (inv_mul_le_iff₀ hCPos).mpr (by linarith [hwb y (mem_fixedSet_one_iff.mp hy)])
    have := hDetSpec Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) hYSpec (isEquivariant_one D) (mul_one _) denomBound_one hK0
      (coefficientSpace_smul hw _) hb y (mem_fixedSet_one_iff.mpr hy) hCase5
    rw [normFromZero_smul, hNormInvC] at this
    exact (inv_mul_le_iff₀ hCPos).mp this
  have hOutsideEstimate : ∀ y, ¬ IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ depth12) y →
      ¬ IsReduced2 D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ depth12) y := by
    intro y h h'
    exact h (hasUniformSpreadGain_mono (Nat.pow_le_pow_left (by omega) _) h')
  have hFLeOne : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k (f i l) y ≤ 1 := by
    unfold normBoundedBy everyAtom at hMain; exact hMain
  have hUZeroMulFLeOne : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [normFromZero_mul]
    have a := hUZeroEstimate y (mem_domain_of_mem_fixedSet hy)
    have b := hFLeOne i l hl y hy
    have c0 := normFromZero_nonneg D k₀ u₀ y
    have c1 := normFromZero_nonneg D k (f i l) y
    nlinarith
  have hProductEstimate : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l),
      ¬ IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ depth12) y →
        norm2 D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy hCase5
    rw [normFromZero_mul]
    have a := hSectionEstimate k₀ (2 * κ + 2 * cS + 3) 1 u₀ hKZeroPos le_rfl hAux hUZeroEstimate y (mem_domain_of_mem_fixedSet hy) (hOutsideEstimate y hCase5)
    have b := hFLeOne i l hl y hy
    have c1 := normFromZero_nonneg D k (f i l) y
    rw [one_mul] at a
    calc norm2 D k₀ u₀ y * norm2 D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have hProductFamily : ReducedPositionData D (reindexRat ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    projTorusParam_mul_left (projTorusParam_antitone hT (Nat.pow_le_pow_right hsB (by omega))) hAux
  have hParamPowLeB : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ depth12 + 2) ^ cS ≤ B :=
    le_trans (exponent_tower_le (X + Y) k k₀ κ cS depth12) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hENonneg : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_tail_sum_le_half_pow cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, coefficientSpace D Γ 1 (k₀ + k) v ∧
      (∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ depth12) y →
        norm2 D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, coefficientSpace_zero, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact hUZeroMulFLeOne i l hl y hy
      · rw [normFromZero_zero]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, hWitness, hv1, hVEstimate⟩ := ih (by omega)
      have hScaledDiffSpec := projTorusParam_smul_sub hProductFamily hWitness ((2 : ℂ) ^ j)
      have hScaledDiffBound : normBoundedBy D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold normBoundedBy everyAtom
        intro i l hl y hy
        rw [normFromZero_smul, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * norm2 D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, hUBound, hu2⟩ := hSc (k₀ + k) _ _ hCSLeKSum hParamPowLeB hScaledDiffSpec hScaledDiffBound
      unfold everyAtom at hu2
      have hOutsideXEstimate : ∀ y ∈ D.X, ¬ IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ depth12) y →
          norm2 D (k₀ + k) u y ≤ E := by
        intro y hy hCase5
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact hSectionEstimate (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [hUBound y hy]) y hy hCase5
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, coefficientSpace_add hWitness (coefficientSpace_smul hu _), fun i l hl y hy => ?_,
        fun y hy hCase5 => ?_⟩
      · by_cases hCase5 : IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ depth12) y
        · have h2 : norm2 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy hCase5
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : norm2 D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * norm2 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold norm2; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := hProductEstimate i l hl y hy hCase5
          have b := hVEstimate y (mem_domain_of_mem_fixedSet hy) hCase5
          have c := hOutsideXEstimate y (mem_domain_of_mem_fixedSet hy) hCase5
          have s1 := normFromZero_sub_le D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := normFromZero_add_le D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [normFromZero_smul, hn2] at s2
          have hHalfPowLeSucc : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have cartanForm_map_one : (2⁻¹ : ℝ) ^ j * norm2 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have hHalfPowMulENonneg : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 hENonneg
          nlinarith
      · have b := hVEstimate y hy hCase5
        have c := hOutsideXEstimate y hy hCase5
        have s2 := normFromZero_add_le D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [normFromZero_smul, hn2] at s2
        have cartanForm_map_one : (2⁻¹ : ℝ) ^ j * norm2 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, hWitness, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, hWitness, ?_⟩
  unfold normBoundedBy everyAtom
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (half_pow_two_mul_le_exp_neg κ)

end PureShimura2.ModularFunctionBounds
