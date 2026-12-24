/- Reading edition
Combines theta geometry, Galois transport, analytic arc counting, special level bounds and
finiteness transfer hypotheses to derive the Zilber–Pink statement.
-/

import P.Siegel.L.LieDomainGaloisTransportCriteria

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def NormalizedThetaGaloisAtLevel (g M : ℕ) : Prop := ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ siegelProof g, ∃ τ' u, GaloisCompatibleData σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def AnalyticUniformizationAtLevel (g M : ℕ) : Prop := ∀ (τ : ℂ → CoordinateFamily g) (c₀ : LayeredIndex g M), LocalModelGrowth τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, thetaConstantAtLevel M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, TorsionMatrixCompatibility 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ lieLocus 𝔩 (τ 0)) ∧
    ∀ a b, HasTranscendenceDegreeAtMost a (partitionEntropy τ) → HasTranscendenceDegreeAtMost b (fun t => valueRatio M c₀ (τ t)) → hFinMod 𝔩 (τ 0) + 1 ≤ a + b
def CountingImpliesArcAtLevel (g M : ℕ) (c : ℝ) : Prop := ∀ (V : Set (CoordinateFamily g)) (ε : ℝ), Closed2 (thetaForms M) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (CoordinateFamily g)) (v : CoordinateFamily g → TensorMatrix g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ IsReduced3 c p ∧ PreservesPeriodFlag ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → CoordinateFamily g) (w : ℂ → TensorMatrix g ℂ),
      LocalModelGrowth τ ∧ IsHolomorphicAtIdentity (partitionEntropy w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ PreservesPeriodFlag (w t) (τ t)
def CountingForFixedReductionConstant : Prop := ∀ g (c : ℝ), 0 < c → EventuallyOnPositiveMultiples fun M => CountingImpliesArcAtLevel g M c
theorem counting_for_fixed_constant (h : CountingImpliesAnalyticArc) : CountingForFixedReductionConstant := fun g c hc =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b V ε hV hε => h₁ M a b V c ε hV hc hε⟩
def pointSpecialClosure (M : ℕ) (p : CoordinateFamily g) : Set (CoordinateFamily g) := orbitSet (diagonal_equalizer_stable g M) (domain2 (partner p))
def HasSpecialLevel (M : ℕ) (S : Set (CoordinateFamily g)) (N : ℕ) : Prop :=
  ∃ (𝔥 : Lie g) (τ : CoordinateFamily g), IsAdmissibleExtension 𝔥 τ ∧ PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N ∧ S = orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥)
def seq2 (M : ℕ) : ℂ := ex (1 / (2 * M ^ 2))
def segmentProfile (τ : CoordinateFamily g) : MatrixFamily g ℂ := (-I) • toC (hcLe2 τ)
def Over (Γ : Subgroup (SubFamily g)) (M : ℕ) : Prop := ∀ γ : SubFamily g, CongruentMod M γ.1 1 → γ ∈ Γ

def ThetaGaloisTransportAndAlgebraicity : Prop := ∀ g M, 0 < M → NormalizedThetaGaloisAtLevel g M →
  (∀ σ : ℂ ≃+* ℂ, σ (seq2 M) = seq2 M → ∀ p ∈ siegelProof g, ∃ p' u, GaloisCompatibleData σ p p' u ∧ F.GaloisRelated (siegelProof g) (thetaConstantAtLevel M) σ p p') ∧
  ∀ p : CoordinateFamily g, IsSpecialPoint p → ∀ c₀ c, valueRatio M c₀ p c ∈ F.AlgNumbers
def LevelThreeSpecialSetDescription : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 →
  (∀ S, IsSpecialSet (diagonal_equalizer_stable g M) S ↔ ∃ (𝔥 : Lie g) (τ : CoordinateFamily g), IsAdmissibleExtension 𝔥 τ ∧ S = orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔥 τ)) ∧
  (∀ S, IsSpecialSet (diagonal_equalizer_stable g M) S → ∀ γ : SubFamily g, IsSpecialSet (diagonal_equalizer_stable g M) (act2 γ.1 '' S)) ∧
  ∀ p ∈ siegelProof g, IsLeast {S | IsSpecialSet (diagonal_equalizer_stable g M) S ∧ p ∈ S} (pointSpecialClosure M p) ∧ dim (thetaForms M) (pointSpecialClosure M p) = sd p ∧
    ∀ N, HasSpecialLevel M (pointSpecialClosure M p) N ↔ ∃ 𝔥 : Lie g, IsAdmissibleExtension 𝔥 p ∧ hFinMod 𝔥 p = sd p ∧ PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N
def ThetaSpecialSetSpecification : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → NormalizedThetaGaloisAtLevel g M →
  F.Spec (siegelProof g) (thetaConstantAtLevel M) (IsSpecialSet (diagonal_equalizer_stable g M)) (pointSpecialClosure M) (HasSpecialLevel M) (seq2 M)
def existsUnitJacobianMinor : Prop := ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [CharZero E] (n : ℕ) (s : Fin n → Ω)
  (P : Fin n → MvPolynomial (Fin n) E), (∀ i, aeval s (P i) = 0) →
    (Matrix.of fun i j => aeval s (pderiv j (P i))).det ≠ 0 → ∀ i, IsAlgebraic E (s i)
def HolomorphicTranscendenceDegreeRules : Prop := ∀ (κ κ' : Type) [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ), IsHolomorphicAtIdentity s → IsHolomorphicAtIdentity f → HasTranscendenceDegreeAtMost r s →
  (∀ n, (κ' ≃ Fin n) → HasTranscendenceDegreeAtMost (r + n) fun t => Sum.elim (s t) (f t)) ∧
  ((∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ), (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t j) = 0) → HasTranscendenceDegreeAtMost r f)
def TranscendenceBoundFromTangentKernel : Prop := ∀ (κ ι : Type) [Fintype κ] (m r : ℕ) (w : ℂ → κ → ℂ) (s : ℂ → Fin m → ℂ)
  (E : ι → MvPolynomial (κ ⊕ Fin m) ℂ) (U : Submodule ℂ (Fin m → ℂ)), IsHolomorphicAtIdentity w → IsHolomorphicAtIdentity s → HasTranscendenceDegreeAtMost r w →
  (∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (w t) (s t)) (E i) = 0) →
  (∀ y, (∀ i, deriv (fun e : ℂ => eval (Sum.elim (w 0) (s 0 + e • y)) (E i)) 0 = 0) → y ∈ U) →
    HasTranscendenceDegreeAtMost (r + Module.finrank ℂ U) s
def SliceAndProjectionIdentities : Prop := ∀ g, ∀ τ₀ ∈ siegelProof g, (∀ s, residue_partition_sum_mem τ₀ s * segmentProfile τ₀ = residue_partition_sum_mem τ₀ s ∧ segmentProfile τ₀ * residue_partition_sum_mem τ₀ s = -residue_partition_sum_mem τ₀ s) ∧
  (∀ s ∈ additional_joint_input_proof τ₀, ∀ w, PreservesPeriodFlag w (sliceToPoint τ₀ s) →
    periodGraphQuotient τ₀ * (1 - residue_partition_sum_mem τ₀ s) * map_mem2 w (segmentProfile τ₀ + (2 : ℂ) • residue_partition_sum_mem τ₀ s) * (1 + residue_partition_sum_mem τ₀ s) * periodGraphInclusion τ₀ = 0) ∧
  ∀ (𝔥 : Lie g) N v, IsAdmissibleExtension 𝔥 τ₀ → IsCellProjection 𝔥 N v → map_mem2 (v.map (Int.cast : ℤ → ℂ)) (segmentProfile τ₀) = (N : ℂ) • segmentProfile τ₀ ∧
    ∀ s : CoordinateFamily g, s.IsSymm →
      periodGraphQuotient τ₀ * (map_mem2 (v.map (Int.cast : ℤ → ℂ)) (residue_partition_sum_mem τ₀ s) - (N : ℂ) • residue_partition_sum_mem τ₀ s) * periodGraphInclusion τ₀ = 0 → s ∈ slice 𝔥 τ₀
def HeightSizeComparisons : Prop := ∀ g (𝔥 𝔩 : Lie g) N (v : TensorMatrix g ℤ) (τ : ℂ → CoordinateFamily g) (w : ℂ → TensorMatrix g ℂ), IsHolomorphicAtIdentity (partitionEntropy τ) → IsHolomorphicAtIdentity (partitionEntropy w) →
  HasTranscendenceDegreeAtMost 1 (partitionEntropy w) → w 0 = v.map (Int.cast : ℤ → ℂ) → IsCellProjection 𝔥 N v → IsAdmissibleExtension 𝔥 (τ 0) → TorsionMatrixCompatibility 𝔩 (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ lieLocus 𝔩 (τ 0) ∧ PreservesPeriodFlag (w t) (τ t)) →
    HasTranscendenceDegreeAtMost (1 + Module.finrank ℂ ↥(slice 𝔩 (τ 0) ⊓ slice 𝔥 (τ 0))) (partitionEntropy τ)
def hMulLe17 : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → AnalyticUniformizationAtLevel g M → ∀ (V : Set (CoordinateFamily g)) (𝔥 : Lie g) N (v : TensorMatrix g ℤ) (τ : ℂ → CoordinateFamily g)
  (w : ℂ → TensorMatrix g ℂ), Closed2 (thetaForms M) V → LocalModelGrowth τ → IsHolomorphicAtIdentity (partitionEntropy w) → HasTranscendenceDegreeAtMost 1 (partitionEntropy w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → IsCellProjection 𝔥 N v → IsAdmissibleExtension 𝔥 (τ 0) → hFinMod 𝔥 (τ 0) = sd (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ PreservesPeriodFlag (w t) (τ t)) → F.IsOptimalAt (siegelProof g) (thetaConstantAtLevel M) (pointSpecialClosure M) V (τ 0)
def hBetaLe5 : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ (γ : SubFamily g) (V : Set (CoordinateFamily g)) p, V ⊆ siegelProof g → p ∈ siegelProof g →
  F.IsOptimalAt (siegelProof g) (thetaConstantAtLevel M) (pointSpecialClosure M) (act2 γ.1 '' V) (act2 γ.1 p) → F.IsOptimalAt (siegelProof g) (thetaConstantAtLevel M) (pointSpecialClosure M) V p
def ValuationMatrixBounds : Prop := ∀ g M 𝒯 (c : ℝ), GradingRep g M 𝒯 → AnalyticUniformizationAtLevel g M → 0 < c →
  (∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ)) → CountingImpliesArcAtLevel g M c →
  F.largeCountForcesFamily (siegelProof g) (thetaConstantAtLevel M) (pointSpecialClosure M) (HasSpecialLevel M)

def ThetaBoundAboveImaginaryFloor : Prop := ∀ g (y : SymplecticIndex g → ℚ) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ siegelProof g,
  (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖exceptionRateNNReal τ y‖ ≤ C
def ModularAndThetaFormPowerComparison : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∃ e : ℕ, 0 < e ∧
  (∀ (Γ : Subgroup (SubFamily g)) k f, Over Γ M → IsForm2 Γ k f → IsBoundedThetaForm M (2 * e * k) fun τ => f τ ^ e) ∧
  ∀ k (P : MvPolynomial (LayeredIndex g M) ℂ), P.IsHomogeneous k →
    IsForm2 (diagonal_equalizer_stable g M) (e * k) fun τ => eval (thetaConstantAtLevel M τ) P ^ (2 * e)
def BoundedThetaFormZeroLocusClosed : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ b (u : CoordinateFamily g → ℂ), IsBoundedThetaForm M b u →
  Closed2 (thetaForms M) {τ ∈ siegelProof g | u τ = 0}
def integralFractionGeneratorBounds : Prop := ∀ g (Γ Γ' : Subgroup (SubFamily g)) k h, Γ'.FiniteIndex → IsForm2 Γ' k h →
  ∃ f ∈ forms2 Γ, ∀ τ ∈ siegelProof g, f τ = 0 ↔ ∃ γ ∈ Γ, h (act2 γ.1 τ) = 0
def ModularClosedIffThetaClosedSaturated : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ Γ : Subgroup (SubFamily g), Over Γ M →
  ∀ W, Closed2 (forms2 Γ) W ↔ Closed2 (thetaForms M) W ∧ orbitSet Γ W = W
def FinitenessTransferToModularForms : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ Γ : Subgroup (SubFamily g), Over Γ M →
  F.hasSpecialClosure (siegelProof g) (thetaForms M) (IsSpecialSet (diagonal_equalizer_stable g M)) → OptFinite2 (thetaForms M) (diagonal_equalizer_stable g M) →
    FinitenessConditions (forms2 Γ) Γ ∧ OptFinite2 (forms2 Γ) Γ ∧ AtypFinite2 (forms2 Γ) Γ

theorem EventuallyOnPositiveMultiples.conj2 {P Q : ℕ → Prop} (h : EventuallyOnPositiveMultiples P) (h' : EventuallyOnPositiveMultiples Q) : EventuallyOnPositiveMultiples fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M hM hd =>
    ⟨h₁ M hM ((Dvd.intro b rfl).trans hd), h₂ M hM ((Dvd.intro_left a rfl).trans hd)⟩⟩

theorem eq_top_of_base_and_generator_mem (hR : AdaptedPolynomialBasis) (hL : FrobeniusGradingExists) (hG : NormalizedThetaGaloisExistence) (hA : AnalyticUniformization) (hC : CountingForFixedReductionConstant) (hX : torsionLevelFromThreeBounds) (mod : DefiningMatrixHeightBound) (special_set_spec_of_lie_geometry : LevelThreeSpecialSetDescription)
    (exists_theta_specialSet : ThetaSpecialSetSpecification) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (hStep16 : F.hErrorNonneg2) (two_variety_of_orbit_and_model_bounds : F.OptimalFinitenessFromBounds) (localData2 : FinitenessTransferToModularForms) : ZilberPink2 := by
  intro g Γ ⟨N, hN, hΓ⟩
  obtain ⟨c, hc, hRSpec⟩ := hR g
  obtain ⟨M₀, h₀, h⟩ := ((((hL g).conj2 (hG g)).conj2 (hA g)).conj2 (hC g c hc)).conj2 (hX g)
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, hcLe2⟩ := h (M₀ * N) (Nat.mul_pos h₀ hN) (Dvd.intro N rfl)
  have hs := exists_theta_specialSet g _ 𝒯 l ga
  have hm := mod g _ 𝒯 l
  refine localData2 g _ 𝒯 l Γ (fun γ hγ => hΓ γ fun i j => dvd_trans ?_ (hγ i j)) (hStep16 _ _ _ _ _ _ _ _ _ hm hs).1
    (two_variety_of_orbit_and_model_bounds _ _ _ _ _ _ _ _ _ hm hs ?_ (zilber_pink_of_orthogonal_to_both g _ 𝒯 c l as hc hRSpec co))
  · exact Int.natCast_dvd_natCast.2 (Dvd.intro_left M₀ rfl)
  · obtain ⟨c', k, hk⟩ := hcLe2
    refine ⟨c', k, fun d p hp hd => ?_⟩
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
    exact ⟨n, h4, (((special_set_spec_of_lie_geometry g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

end Siegel2
