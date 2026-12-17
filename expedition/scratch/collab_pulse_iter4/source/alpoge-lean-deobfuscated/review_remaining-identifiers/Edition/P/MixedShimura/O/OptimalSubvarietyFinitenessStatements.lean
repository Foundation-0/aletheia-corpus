/- Reading edition
States the analytic, ultralimit, derivation and Lie-theoretic input propositions for
finiteness of optimal subvarieties of theta-coordinate families, and shows that finiteness
for all classes implies finiteness for the diagonal unipotent class.
-/

import P.MixedShimura.T.ThetaUnlikelyIntersectionInputs
import P.Siegel.E.ExponentialChartGermCounting

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev EuclideanPlane (G : ℕ) := Fin G × Fin G
def pairEntry {G : ℕ} (T : CoordinateFamily G) (p : EuclideanPlane G) : ℂ := T p.1 p.2
def Over {σ : Type} (K : Subfield ℂ) (P : MvPolynomial σ ℂ) : Prop := ∀ m, P.coeff m ∈ K
def transcendenceDegreeOver {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ := sSup {n | ∃ j : Fin n → κ, AlgebraicIndependent K (x ∘ j)}
def IsAlgebraicUltralimit {κ : Type} (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ) (ξ : κ → ℂ) : Prop :=
  ∀ P, Over K P → (eval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0)
def exists_periodic_growth_bound {κ : Type} {G : ℕ} (η : CoordinateFamily G → κ → ℂ) (T Δ : CoordinateFamily G) (k : κ) : ℂ := deriv (fun t : ℂ => η (T + t • Δ) k) 0
structure AnalyticCoordinateData (g r M : ℕ) where
  n : ℕ
  c₀ : PreservesUpper g r M
  Ω : Set (CoordinateFamily (g + r))
  φ : CoordinateFamily (g + r) → Fin n → ℂ
  k₀ : Subfield ℂ
  left_independent_input_proof : Countable k₀ ∧ F.AlgNumbers ≤ k₀
  op : ∀ T ∈ Ω, T ∈ siegelBlockMatrices g r ∧ co M T c₀ ≠ 0 ∧ (∀ᶠ T' in 𝓝[siegelBlockMatrices g r] T, T' ∈ Ω) ∧
    ∃ ψ : (Fin (g + r) → Fin (g + r) → ℂ) → Fin n → ℂ, AnalyticAt ℂ ψ T ∧ ∀ᶠ T' : CoordinateFamily (g + r) in 𝓝[siegelBlockMatrices g r] T, φ T' = ψ T'
def AnalyticCoordinateData.η {M : ℕ} (𝒥 : AnalyticCoordinateData g r M) (T : CoordinateFamily (g + r)) : EuclideanPlane (g + r) ⊕ PreservesUpper g r M ⊕ Fin 𝒥.n → ℂ :=
  Sum.elim (pairEntry T) (Sum.elim (F.embed2 (co M) 𝒥.c₀ T) (𝒥.φ T))
def AnalyticCoordinateData.AnalyticUniformization {M : ℕ} (𝒥 : AnalyticCoordinateData g r M) : Prop :=
  ∀ (z : ℕ) (ξ : EuclideanPlane (g + r) ⊕ PreservesUpper g r M ⊕ Fin 𝒥.n → ℂ) (D : Fin z → Derivation ℚ ℂ ℂ) (C : Subfield ℂ),
    (∀ t, t ∈ C ↔ ∀ j, D j t = 0) → 𝒥.k₀ ≤ C → 0 < z →
    (∀ P, Over 𝒥.k₀ P → (∀ T ∈ 𝒥.Ω, ∀ Δ : CoordinateFamily (g + r), Δ.IsSymm → eval (Sum.elim (𝒥.η T) (exists_periodic_growth_bound 𝒥.η T Δ)) P = 0) →
      ∀ j, eval (Sum.elim ξ fun k => D j (ξ k)) P = 0) →
    LinearIndependent ℂ (fun j k => D j (ξ (.inr (.inl k)))) →
    ∃ T ∈ 𝒥.Ω, F.embed2 (co M) 𝒥.c₀ T = (fun k => ξ (.inr (.inl k))) ∧ ∃ 𝔫, TorsionMatrixCompatibility 𝔫 T ∧
      (∀ j, ∃ Δ ∈ lieTangentSubspace 𝔫 T, exists_periodic_growth_bound (F.embed2 (co M) 𝒥.c₀) T Δ = fun k => D j (ξ (.inr (.inl k)))) ∧
      hFinMod 𝔫 T + z ≤ transcendenceDegreeOver C (fun p => ξ (.inl p)) + growthRate C (co M T) ∧
      (∃ T₀ ∈ lieLocus 𝔫 T, ∀ c k, co M T₀ k / co M T₀ c ∈ C) ∧
      ∀ 𝔮 T₁, IsAdmissibleExtension 𝔮 T₁ → F.pointClosureOver (siegelBlockMatrices g r) (co M) C T ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T₁) →
        ∃ γ ∈ degree_closure_realization g r M, ∃ nPrime, HasBoundedDuplicationModel (intToRat γ.1) 𝔫 nPrime ∧ nPrime ≤ 𝔮 ∧ IsAdmissibleExtension 𝔮 (act2 γ.1 T)
def AnalyticChartCoverStatement : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r, ∃ 𝒮 : Set (AnalyticCoordinateData g r M), 𝒮.Finite ∧ (∀ 𝒥 ∈ 𝒮, 𝒥.AnalyticUniformization) ∧
  ∀ T ∈ siegelBlockMatrices g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω

def TaggedLimitProperty : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ), Countable K →
  (∃ ξ, IsAlgebraicUltralimit K 𝒰 x ξ) ∧ ∀ ξ, IsAlgebraicUltralimit K 𝒰 x ξ → (∀ᶠ m in (𝒰 : Filter ℕ), ∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧
    ∀ (κ' : Type) [Fintype κ'] (υ : κ' → ℂ), (∀ k, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range ξ)) (υ k)) →
      ∃ y : ℕ → κ' → ℂ, IsAlgebraicUltralimit K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)
def DerivationFromBoundedRelations : Prop := (∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (ξ baseHom2 : κ → ℂ),
    (∀ P, Over K P → eval ξ P = 0 → ∑ k, eval ξ (pderiv k P) * baseHom2 k = 0) →
      ∃ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) ∧ ∀ k, D (ξ k) = baseHom2 k) ∧
  ∀ (z : ℕ) (D : Fin z → Derivation ℚ ℂ ℂ), ∃ C : Subfield ℂ, (∀ t, t ∈ C ↔ ∀ j, D j t = 0) ∧ IsAlgClosed C ∧
    (∀ (κ : Type) [Fintype κ] (P : MvPolynomial κ ℂ) (x : κ → ℂ), Over C P → ∀ j,
      D j (eval x P) = ∑ k, eval x (pderiv k P) * D j (x k)) ∧
    ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), LinearIndependent ℂ (fun j k => D j (x k)) → z ≤ transcendenceDegreeOver C x
def UltralimitSpecializationStatement : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → CoordinateFamily (g + r)),
  Countable K → F.AlgNumbers ≤ K → (∀ m, p m ∈ siegelBlockMatrices g r) →
  (∀ p' : ℕ → CoordinateFamily (g + r), (∀ m, p' m ∈ siegelBlockMatrices g r) → ∃ q ∈ siegelBlockMatrices g r, ∃ q' ∈ siegelBlockMatrices g r, ∃ c₀ baseY, co M q c₀ ≠ 0 ∧
    co M q' baseY ≠ 0 ∧ IsAlgebraicUltralimit K 𝒰 (fun m => Sum.elim (F.embed2 (co M) c₀ (p m)) (F.embed2 (co M) baseY (p' m)))
      (Sum.elim (F.embed2 (co M) c₀ q) (F.embed2 (co M) baseY q'))) ∧
  ∀ 𝔲 (D : AsympMonotone g r M 𝔲), (∀ q ∈ siegelBlockMatrices g r, ∀ c₀, co M q c₀ ≠ 0 →
      IsAlgebraicUltralimit K 𝒰 (fun m => F.embed2 (co M) c₀ (p m)) (F.embed2 (co M) c₀ q) → D.HasTaggedMatrixLimit K 𝒰 p q) ∧
    ∀ q, D.HasTaggedMatrixLimit K 𝒰 p q → (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ D.pointClosureOver K q) ∧ ∀ q', D.HasTaggedMatrixLimit K 𝒰 p q' → D.pointClosureOver K q' = D.pointClosureOver K q
def AnalyticFamilyThroughPointsStatement : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ 𝔲 (D : AsympMonotone g r M 𝔲) 𝔮,
  modular_uniform_below_budget g 𝔲 ≤ 𝔮 → ∀ p, IsAdmissibleExtension 𝔮 p →
  ∃ (β : (Fin (D.algebraicCoordinateDimension p) → ℂ) → CoordinateFamily (g + r)) (ρ : ℝ), 0 < ρ ∧ (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ)) ∧
    ∀ w ∈ Metric.ball (0 : Fin (D.algebraicCoordinateDimension p) → ℂ) ρ, IsAdmissibleExtension 𝔮 (β w) ∧ β w ∈ D.pointClosureOver F.AlgNumbers p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ lieTangentSubspace (modular_uniform_below_budget g 𝔲) (β w) → y = 0

def IntegerPointCurveStatement : Prop := ∀ (g r M δ : ℕ) (c ε : ℝ) (ι L κ β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype β],
  0 < M → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (X : ℝ) (S : Finset (CoordinateFamily (g + r))) (v : CoordinateFamily (g + r) → ι → ℤ)
    (f : β → MvPolynomial (PreservesUpper g r M) ℂ) (R : L → MvPolynomial (ι ⊕ EuclideanPlane (g + r)) ℂ), 1 ≤ X →
    (∀ k, (f k).totalDegree ≤ δ) → (∀ l, (R l).totalDegree ≤ δ) →
    (∀ p ∈ S, IsReducedMixedPoint c p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun e => (v p e : ℂ)) (pairEntry p)) (R l) = 0) ∧ ∀ e, |(v p e : ℝ)| ≤ X) →
    (∀ p' ∈ S, ∃ A : κ → EuclideanPlane (g + r) → ℤ, (∀ k j, |(A k j : ℝ)| ≤ X) ∧
      (∀ Δ T : CoordinateFamily (g + r), Δ.IsSymm → T.IsSymm → (∀ k, ∑ j, (A k j : ℂ) * pairEntry Δ j = 0) →
        (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (pairEntry T)) (R l) = 0) →
          ∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (pairEntry (T + Δ))) (R l) = 0) ∧
      ∀ p ∈ S, (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (pairEntry p)) (R l) = 0) → ∀ k, ‖∑ j, (A k j : ℂ) * pairEntry p j‖ ≤ X) →
    C * X ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → CoordinateFamily (g + r)) (d : ℂ → ι → ℂ), IsAdmissibleDisc2 T ∧ IsHolomorphicAtIdentity d ∧ T 0 = p ∧
      (d 0 = fun e => (v p' e : ℂ)) ∧ HasTranscendenceDegreeAtMost 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (pairEntry (T t))) (R l) = 0
def exists_lift_embedding {G : ℕ} (U : Set (MatrixFamily G ℂ)) (T : CoordinateFamily G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => periodGraphQuotient T * A * periodGraphInclusion T) '' U))
def periodGraphPairRank {G : ℕ} (U : Set (MatrixFamily G ℂ)) (T : CoordinateFamily G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => (periodGraphQuotient T * A, A * periodGraphInclusion T)) '' U))
def rankInvariant : Prop := ∀ g r, (∀ (𝔥 : Lie (g + r)) T₀, IsAdmissibleExtension 𝔥 T₀ →
    (∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension 𝔥 T ↔ exists_lift_embedding (degreeBlock 𝔥) T ≤ exists_lift_embedding (degreeBlock 𝔥) T₀ ∧ periodGraphPairRank (degreeBlock 𝔥) T ≤ periodGraphPairRank (degreeBlock 𝔥) T₀) ∧
    (∀ T Δ : CoordinateFamily (g + r), fromBlocks 0 Δ 0 0 ∈ degreeBlock 𝔥 →
      exists_lift_embedding (degreeBlock 𝔥) (T + Δ) = exists_lift_embedding (degreeBlock 𝔥) T ∧ periodGraphPairRank (degreeBlock 𝔥) (T + Δ) = periodGraphPairRank (degreeBlock 𝔥) T) ∧
    periodGraphQuotient T₀ * inducedMap T₀ * periodGraphInclusion T₀ = 0 ∧ ∀ Δ : CoordinateFamily (g + r),
      (periodGraphQuotient Δ - periodGraphQuotient 0) * inducedMap T₀ * periodGraphInclusion T₀ + periodGraphQuotient T₀ * inducedMap T₀ * (periodGraphInclusion Δ - periodGraphInclusion 0) = (-2 * I) • Δ) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (𝔥 : Lie (g + r)) T, IsReducedMixedPoint c T → IsAdmissibleExtension 𝔥 T →
    ∃ Y ∈ degreeBlock 𝔥, ∀ i j, ‖(fromBlocks 0 T 0 0 : MatrixFamily (g + r) ℂ) i j - Y i j‖ ≤ C
def RankLocusEquationsStatement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ), ∃ (n : ℕ) (P : Fin n → MvPolynomial (ι × κ) ℂ),
  ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x))
def TangentSpaceEquationsStatement : Prop := ∀ g r (𝔩 : Lie (g + r)) T₀, TorsionMatrixCompatibility 𝔩 T₀ → ∃ 𝒬 : Set (MvPolynomial (EuclideanPlane (g + r)) ℂ),
  (∀ P ∈ 𝒬, ∀ T ∈ lieLocus 𝔩 T₀, eval (pairEntry T) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (pairEntry (T₀ + t • Δ)) P) 0 = 0) → Δ ∈ lieTangentSubspace 𝔩 T₀
def BoundedLieGeneratorsStatement : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔥 : Lie (g + r)) T N, IsReducedMixedPoint c T → IsAdmissibleExtension 𝔥 T → SizeAtMost2 𝔥 N →
  ∃ (h l : SymplecticIndex (g + r) × SymplecticIndex (g + r) → MatrixFamily (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    degreeBlock 𝔥 = Submodule.span ℂ (Set.range fun k => toC (intToRat (h k))) ∧
    ∀ Y, Y ∈ degreeBlock 𝔥 ↔ ∀ k, (toC (intToRat (l k)) * Y).trace = 0
def CurveAtypicalityStatement : Prop := consistentBlockSum fun g r M 𝔲 D => ∀ V (Z : coefficientSpace g r M 𝔲) (T : ℂ → CoordinateFamily (g + r)), F.Closed2 (siegelBlockMatrices g r) D.coordForm V →
  IsAdmissibleDisc2 T → T 0 ∈ Z.CoordPolynomial → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, TorsionMatrixCompatibility 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ lieLocus 𝔩 (T 0)) →
    HasTranscendenceDegreeAtMost (1 + hFinMod (𝔩 ⊓ specialHull 𝔲 (T 0)) (T 0)) (partitionEntropy T)) → D.IsOptimalAt V (T 0)
def GrowthStatement : Prop := consistentBlockSum fun g r _ _ D => ∀ V, F.Closed2 (siegelBlockMatrices g r) D.coordForm V → ∀ p ∈ siegelBlockMatrices g r,
  (∀ p' ∈ siegelBlockMatrices g r, NonzeroScalarProportional (D.θ p) (D.θ p') → D.toFamily2 p' = D.toFamily2 p ∧ (D.IsOptimalAt V p' → D.IsOptimalAt V p)) ∧
  ∀ γ, FixesLowVectors γ → F.Closed2 (siegelBlockMatrices g r) D.coordForm (act2 γ.1 '' V) ∧ D.toFamily2 (act2 γ.1 p) = act2 γ.1 '' D.toFamily2 p ∧
    (D.IsOptimalAt (act2 γ.1 '' V) (act2 γ.1 p) → D.IsOptimalAt V p)
def AdaptedValuationEstimates : Prop := consistentBlockSum fun g r _ _ D => F.largeCountForcesFamily (siegelBlockMatrices g r) D.θ D.toFamily2 D.KernelTestBounds

def GaloisBoundedFinitenessStatement : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ,
  F.ImportedModel X θ 𝒯 → F.Spec X θ SpecialSet2 sp KernelTestBounds ζ → F.largeCountForcesFamily X θ sp KernelTestBounds → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ∀ V, F.Closed2 X (F.formsOver θ E) V → ∀ c k : ℕ,
    {S | ∃ p ∈ V, (∀ c₀ i, IsAlgebraic E (F.embed2 θ c₀ p i)) ∧ ¬ F.IsOptimalAt X θ sp V p ∧ S = sp p ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.GaloisRelated X θ σ p p' → ∀ d, F.BoundedAlgebraicDegree E d (θ p') →
        KernelTestBounds (sp p') (c * d ^ k)}.Finite
def leftProjMatrix (r n : ℕ) : Matrix (Fin r) (Fin (r + n)) ℚ := Matrix.of fun i j => if Fin.castAdd n i = j then 1 else 0
def copyIndex {n : ℕ} (T : CoordinateFamily (g + r)) (w : Fin n → ℂ) : CoordinateFamily (g + (r + n)) :=
  pull (leftProjMatrix r n) T + idempotent_combination_mul g (diagonal (Fin.addCases (fun _ => 0) w))
def SchemeClassClosureProperties (cls : SchemeClass) : Prop := ∀ g r M 𝔲 V, cls g r M 𝔲 V → (∀ S ∈ 𝔲, S.IsSymm) → (∀ V' ⊆ V, cls g r M 𝔲 V') ∧
  (∃ 𝔮 T, IsAdmissibleExtension 𝔮 T ∧ modular_uniform_below_budget g 𝔲 ≤ 𝔮 ∧ V ∩ siegelBlockMatrices g r ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T) ∧ cls g r M 𝔲 (orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T))) ∧
  (∀ 𝔮 parabolicAlg 𝔟 T, IsAdmissibleExtension parabolicAlg T → parabolicAlg ≤ 𝔮 → IsAdmissibleExtension 𝔮 T → V = orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T) → 𝔟 ≤ parabolicAlg → parabolicAlg ≤ 𝔟.normalizer →
    modular_uniform_below_budget g 𝔲 ≤ 𝔟 → ∃ ambientLie uPrime2, AdmissibleLieDecomposition parabolicAlg 𝔟 ambientLie uPrime2 ∧ cls g r M uPrime2 V) ∧
  ∀ n (otherSub : Sub (r + n)), (∀ S', S' ∈ otherSub ↔ ∃ S ∈ 𝔲, S' = (leftProjMatrix r n)ᵀ * S * leftProjMatrix r n) →
    ∃ 𝔮 T₀, IsAdmissibleExtension 𝔮 T₀ ∧ modular_uniform_below_budget g otherSub ≤ 𝔮 ∧ cls g (r + n) M otherSub (orbitSet (degree_closure_realization g (r + n) M) (lieLocus 𝔮 T₀)) ∧
      ∀ T ∈ V ∩ siegelBlockMatrices g r, ∃ γ ∈ degree_closure_realization g r M, ∀ w : Fin n → ℂ, IsAdmissibleExtension 𝔮 (copyIndex (act2 γ.1 T) w)
def BoundedProjectorRealization : Prop := SchemeClassClosureProperties everyAtom
def InducedHomFamilyExists : Prop := ∀ cls, SchemeClassClosureProperties cls → LargeGaloisOrbitStatement cls → uniformLevelBound cls
def boundedSectionSpan : Prop := consistentBlockSum fun g r M 𝔲 D => ∀ (n : ℕ) (otherSub : Sub (r + n)) (D' : AsympMonotone g (r + n) M otherSub) (κ : Fin n → ℂ),
  (∀ S', S' ∈ otherSub ↔ ∃ S ∈ 𝔲, S' = (leftProjMatrix r n)ᵀ * S * leftProjMatrix r n) →
  AlgebraicIndependent ℚ κ → ∀ (K : Subfield ℂ) (w : ℕ → Fin n → ℂ), IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → (∀ k j, ex (w k j / 2) = κ j + k) →
  (∀ k, ∃ (π : PreservesUpper g (r + n) M → PreservesUpper g r M) (t : PreservesUpper g (r + n) M → ℂ), (∀ i, t i ∈ K) ∧
    ∀ T ∈ siegelBlockMatrices g r, copyIndex T (w k) ∈ siegelBlockMatrices g (r + n) ∧ ∀ i, co M (copyIndex T (w k)) i = co M T (π i) * t i) ∧
  ∀ T ∈ siegelBlockMatrices g r, (∀ k, D'.algebraicCoordinateDimension (copyIndex T (w k)) = growthRate K (D.θ T) + n ∧
      hFinMod (specialHull otherSub (copyIndex T (w k))) (copyIndex T (w k)) ≤ hFinMod (specialHull 𝔲 T) T + n) ∧
    ∃ k, hFinMod (specialHull 𝔲 T) T + n ≤ hFinMod (specialHull otherSub (copyIndex T (w k))) (copyIndex T (w k))
def optFiniteOfCoreAndLift : Prop := ∀ cls, SchemeClassClosureProperties cls → uniformLevelBound cls → ThetaWellDefinednessAndFiniteness cls

def ClosedZeroLocusOfGrowthBound : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (f : CoordinateFamily (g + r) → ℂ) (e N : ℕ) (C : ℝ),
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ siegelBlockMatrices g r} →
  (∀ T ∈ siegelBlockMatrices g r, ∀ T' ∈ siegelBlockMatrices g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ e * f T) →
  (∀ T ∈ siegelBlockMatrices g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ‖f T‖ ≤ C * X ^ N * ‖co M T‖ ^ e) →
  F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) {T ∈ siegelBlockMatrices g r | f T = 0}
def ProjectedTransportBound : Prop := ∀ (A A' : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet2 : Set A → Prop) (X' : Set A') (𝓕' : Set (A' → ℂ))
  (isSpecial : Set A' → Prop) (φ : Set A → Set A'), F.NoetherianClosedSystem X' 𝓕' → F.hasSpecialClosure X' 𝓕' isSpecial → SpecialSet2 X →
  (∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁) → φ ∅ = ∅ →
  Set.BijOn φ {W | F.Closed2 X 𝓕 W} {W' | F.Closed2 X' 𝓕' W' ∧ W' ⊆ φ X} →
  (∀ W W₁, F.Closed2 X 𝓕 W → F.Closed2 X 𝓕 W₁ → F.Closed2 X 𝓕 (W ∪ W₁)) → F.Closed2 X 𝓕 ∅ →
  (∀ S, SpecialSet2 S ↔ F.Closed2 X 𝓕 S ∧ isSpecial (φ S)) →
  F.NoetherianClosedSystem X 𝓕 ∧ F.hasSpecialClosure X 𝓕 SpecialSet2 ∧ F.chains2 X 𝓕 X = F.chains2 X' 𝓕' (φ X) ∧
    ((∀ V', F.Subvariety2 X' 𝓕' V' → V' ⊆ φ X → {W | F.Optimal2 X' 𝓕' isSpecial V' W}.Finite) → F.OptFinite2 X 𝓕 SpecialSet2)
def FullFinitenessImpliesMixedStatement : Prop := ThetaWellDefinednessAndFiniteness everyAtom → MixedOptimalityStatement
def UnipotentFinitenessImpliesJacobiStatement : Prop := ThetaWellDefinednessAndFiniteness IsDiagonalUnipotentClass → JacobiOptimalityStatement
theorem finiteness_restrict_to_diagonal_unipotent (h : ThetaWellDefinednessAndFiniteness everyAtom) : ThetaWellDefinednessAndFiniteness IsDiagonalUnipotentClass := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b r 𝔲 D V c _ => h₁ M a b r 𝔲 D V c trivial⟩
end MixedShimura2
