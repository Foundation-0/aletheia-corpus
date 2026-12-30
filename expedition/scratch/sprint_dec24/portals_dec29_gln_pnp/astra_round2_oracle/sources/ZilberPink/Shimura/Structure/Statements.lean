import ZilberPink.Shimura.SpecialSubdomains.Statements
import ZilberPink.Shimura.Analysis.Statements
import ZilberPink.Shimura.LieTheory.Statements
import ZilberPink.AbelianType.PoincareSeries.Numerator

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.ShimuraVarietyStructure
open Matrix Complex MvPolynomial
open ShimuraZilberPink.Analysis₂ (zc gram Bd)

section
variable (D : LieLatticeDatum)
def Law (Γ : Subgroup (IntegralGL₃ D.n)) (k : ℕ) (f : CoordVector D.n ℝ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (act γ y) = D.canonicalAutomorphyFactor (zc D γ) y ^ k * f y
def bf (Γ : Subgroup (IntegralGL₃ D.n)) : Set (CoordVector D.n ℝ → ℂ) := {f | ∃ k, D.Hol f ∧ Law D Γ k f ∧ Bd D k f}
def IsFiniteIndexInLevel (M : ℕ) (Λ : Subgroup (IntegralGL₃ D.n)) : Prop := Λ ≤ D.lev M ∧ (Λ.subgroupOf (D.lev M)).FiniteIndex
def IsWeightOfEmbedding (M : ℕ) {κ : Type} (θ : CoordVector D.n ℝ → κ → ℂ) (k : ℕ) : Prop := 0 < k ∧ ∀ j f, D.IsAutomorphicFormOfLevel M (k * j) f ↔
  ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
def fb (B₀ : Fr D.L D.y₀) (y : CoordVector D.n ℝ) : Matrix (Fin D.n) (Fin (complexDimension D.L D.y₀)) ℂ := D.e2 (D.co D.y₀ y) * of B₀
end
def cn {A κ : Type} (b : κ → ℕ) (u : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ y ∈ S, ∀ i, x i = s ^ b i * u y i}
def TranscendenceRankLe {κ : Type} (S : Set (κ → ℂ)) (n : ℕ) : Prop := ∀ q : Fin (n + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ S
def AllT (P : ∀ (D : LieLatticeDatum) (_ : ℕ) (κ : Type) [Fintype κ], (CoordVector D.n ℝ → κ → ℂ) → Finset (Finset κ) → Prop) : Prop :=
  ∀ (D : LieLatticeDatum) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ 𝒯

def FrameCoordinates : Prop := ∀ D : LieLatticeDatum, ∃ (B₀ : Fr D.L D.y₀) (T : Fr D.L D.y₀ → CoordVector D.n ℂ) (d : Fr D.L D.y₀ → ℂ) (c : ℝ), 0 < c ∧
  (∀ F, AnalyticAt ℂ d F ∧ (d F ≠ 0 → AnalyticAt ℂ T F)) ∧
  (∃ C : Matrix (Fin (complexDimension D.L D.y₀)) (Fin D.n) ℂ, ∀ F, d F = (C * of F).det) ∧ ∀ y ∈ D.X, IsFrame D.L D.y₀ y (fb D B₀ y) ∧
    IsFrame D.L D.y₀ y (D.pl y * of B₀ :) ∧ ‖d (D.pl y * of B₀ :)‖ * gram D y = 1 ∧
    ‖((fb D B₀ y)ᴴ * killingFormMatrix D.L ℂ * fb D B₀ y).det‖ = c * gram D y ∧ (∀ g : SquareMatrix₁₁ D.n ℂ, d (g * fb D B₀ y :) = D.canonicalAutomorphyFactor g y) ∧
    ∀ F, IsFrame D.L D.y₀ y F → T F = D.co D.y₀ y ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = fb D B₀ y * u ∧ d F = u.det
def FrameCoordinatesImplication : Prop := Lie.HarishChandraEmbedding → Lie.DomainChartAgreement → FrameCoordinates
def ChartBoundedHomeomorphism : Prop := ∀ D : LieLatticeDatum, ContinuousOn (D.co D.y₀) D.X ∧ Bornology.IsBounded (D.co D.y₀ '' D.X) ∧ IsClosed D.X ∧
  (∃ O, IsOpen O ∧ D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) ∧
  ∃ ψ : CoordVector D.n ℂ → CoordVector D.n ℝ, ContinuousOn ψ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y
def ChartBoundedHomeomorphismOfFrames : Prop := Lie.HarishChandraEmbedding → Lie.DomainChartAgreement → FrameCoordinates → ChartBoundedHomeomorphism
def HolomorphyOnDomain : Prop := ∀ D : LieLatticeDatum, (∀ g, D.Hol (D.canonicalAutomorphyFactor g)) ∧ (∀ f, D.Hol f → ContinuousOn f D.X ∧
    (∃ φ, AnalyticOnNhd ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)) ∧
    ∀ γ, IsAut D.L D.y₀ γ → D.Hol fun y => f (act γ y)) ∧
  ∀ (ι : Type) (f : ι → CoordVector D.n ℝ → ℂ), (∀ i, D.Hol (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R → ‖f i y‖ ≤ u i) → D.Hol fun y => ∑' i, f i y
def HolomorphyOnDomainImplication : Prop := FrameCoordinates → ChartBoundedHomeomorphism → HolomorphyOnDomain
def NormalSubdomainChart : Prop := AllT fun D _ _ _ θ _ => ∀ U y, D.Nor U y → ∃ (r : ℝ) (Φ : (Fin (D.md U y) → ℂ) → CoordVector D.n ℝ), 0 < r ∧
  Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.ws U y) ∧
  (∀ f, D.Hol f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
    Function.Injective (fderiv ℂ (fun w : Fin (D.md U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0)
def WeaklySpecialChartImplication : Prop := Lie.HarishChandraEmbedding → Lie.DomainChartAgreement → F.L5 → FrameCoordinates → ChartBoundedHomeomorphism → NormalSubdomainChart

def GramGrowthEstimates : Prop := ∀ D : LieLatticeDatum, (∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, 1 ≤ C * gram D y * (1 + ‖y‖) ^ k) ∧ ∀ Γ ≤ D.lev 1,
  PoincareSeriesNumerator.PS.Num D.X (fun γ : Γ => act γ.1) (fun γ => D.canonicalAutomorphyFactor (zc D γ.1)) (fun y => √(gram D y)) fun y => 1 + ‖y‖
def GramGrowthImplication : Prop := F.LevelCharacterisation → Analysis₂.AutomorphyFactorProperties → FrameCoordinates → GramGrowthEstimates
def ser (D : LieLatticeDatum) (Γ : Subgroup (IntegralGL₃ D.n)) (k : ℕ) (h : CoordVector D.n ℝ → ℂ) (y : CoordVector D.n ℝ) : ℂ :=
  ∑' γ : Γ, h (act γ.1 y) / D.canonicalAutomorphyFactor (zc D γ.1) y ^ k
def SeriesEventualProperties : Prop := ∀ D : LieLatticeDatum, ∀ Γ ≤ D.lev 1, (∀ h ∈ D.mods, ∀ᶠ k in Filter.atTop, ser D Γ k h ∈ D.mods ∧
    Law D Γ k (ser D Γ k h) ∧ Bd D k (ser D Γ k h) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => h (act γ.1 y) / D.canonicalAutomorphyFactor (zc D γ.1) y ^ k) ∧
  ∀ p ∈ D.X, ∃ Q ∈ D.mods, ∃ e : ℕ, 0 < e ∧ ∀ h ∈ D.mods, h * Q ∈ D.mods ∧
    (h p ≠ 0 → ∀ᶠ m in Filter.atTop, ser D Γ (e * m) (h * Q) p ≠ 0)
def SeriesImplication : Prop := F.LevelCharacterisation → ChartBoundedHomeomorphism → HolomorphyOnDomain → GramGrowthEstimates → SeriesEventualProperties
def InvariantFormsClosedSets : Prop := ∀ D : LieLatticeDatum, ∀ Γ ≤ D.lev 1, bf D Γ ⊆ D.mods ∧
  (∀ W, SiegelZilberPink.F.Closed D.X (bf D Γ) W ↔ SiegelZilberPink.F.Closed D.X D.mods W ∧ orb Γ W = W) ∧
  ∀ y ∈ D.X, ∀ T ⊆ D.X, T.Finite → y ∉ orb Γ T → ∃ f ∈ bf D Γ, f y ≠ 0 ∧ ∀ t ∈ T, f t = 0
def InvariantFormsClosedSetsOfInputs : Prop := F.LevelCharacterisation → ChartBoundedHomeomorphism → HolomorphyOnDomain → GramGrowthEstimates → InvariantFormsClosedSets
def ZeroSetCriterionOfInvariantForms : Prop := F.LevelCharacterisation → InvariantFormsClosedSets → ClosedIffZeroSetModerateGrowth
def ClosedIffFrameClosed : Prop := ∀ D : LieLatticeDatum, ∀ Γ ≤ D.lev 1, ∀ W, Closed D.L D.y₀ Γ W ↔ SiegelZilberPink.F.Closed D.X (bf D Γ) W
def ClosedIffFrameClosedImplication : Prop := F.LevelCharacterisation → FrameCoordinates → HolomorphyOnDomain → ClosedIffFrameClosed

def ProperOffBoundary₂ : Prop := AllT fun D M _ _ θ 𝒯 => ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
  ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ orb (D.lev M) K
def LocalStructureOfCharts : Prop := ChartBoundedHomeomorphism → ProperOffBoundary₂
def ConeTranscendenceRank : Prop := ForAllBases₂ fun D _ _ _ θ => ∀ U y, D.Nor U y → TranscendenceRankLe (cn (fun _ => 1) θ (D.ws U y)) (D.md U y + 1)
def ConeTranscendenceRankOfWeaklySpecial : Prop := SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → F.L5 → WeaklySpecialAlgebraic₂ → ConeTranscendenceRank
def IntegralityOverLevelForms : Prop := ForAllBases₂ fun D M κ _ θ => ∀ k b Λ, ∀ u ∈ D.mods, IsWeightOfEmbedding D M θ k → IsFiniteIndexInLevel D M Λ → Law D Λ (k * b) u →
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ s : ℂ, ∀ y ∈ D.X, (P.map (eval (s • θ y))).eval (s ^ b * u y) = 0
def IntegralityImplication : Prop := F.LevelCharacterisation → HolomorphyOnDomain → GramGrowthEstimates → IntegralityOverLevelForms
def IntegralCoordinateRank : Prop := ∀ (κ : Type) [Fintype κ] (S : Set (κ ⊕ Unit → ℂ)) (n : ℕ) (P : Polynomial (MvPolynomial κ ℂ)),
  (vanishingIdeal ℂ S).IsPrime → P.Monic → (∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr ())) = 0) →
    TranscendenceRankLe ((· ∘ Sum.inl) '' S) n → TranscendenceRankLe S n
def ArithmeticFiniteIndexLevel : Prop := ∀ D : LieLatticeDatum, (∀ M, 0 < M → IsFiniteIndexInLevel D 1 (D.lev M)) ∧ ∀ Γ, Arithmetic D.L D.y₀ Γ → Γ ≤ D.lev 1 ∧
  ∃ Λ ≤ Γ, IsFiniteIndexInLevel D 1 Λ ∧ IsFiniteIndexInLevel D 3 Λ ∧ ∀ γ ∈ D.lev 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def LevelIndexImplication : Prop := F.LevelCharacterisation → ArithmeticFiniteIndexLevel
def ConeIrreducibility : Prop := AllT fun D M _ _ θ 𝒯 => ∀ k b Λ U y, ∀ u ∈ D.mods, IsWeightOfEmbedding D M θ k → IsFiniteIndexInLevel D M Λ → Law D Λ (k * b) u → D.Nor U y →
  let A := cn (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) (D.ws U y)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), x ∘ Sum.inl ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def ConeIrreducibilityImplication : Prop := SiegelZilberPink.ImmersedSubsetFillsVariety → F.LevelCharacterisation → F.L5 → F.L9 → F.FiniteMeetsCompact → ArithmeticFiniteIndexLevel → ChartBoundedHomeomorphism → HolomorphyOnDomain → GramGrowthEstimates → NormalSubdomainChart → ProperOffBoundary₂ → ConeTranscendenceRank → IntegralityOverLevelForms → IntegralCoordinateRank → ConeIrreducibility
def SubvarietyAtFiniteIndex : Prop := ForAllBases₂ fun D M _ _ _ => ∀ Λ U y, IsFiniteIndexInLevel D M Λ → D.Nor U y →
  SiegelZilberPink.F.Subvariety D.X (bf D Λ) (orb Λ (D.ws U y))
def SubvarietyAtFiniteIndexImplication : Prop := F.LevelCharacterisation → F.L5 → GramGrowthEstimates → InvariantFormsClosedSets → ConeIrreducibility → SubvarietyAtFiniteIndex
def ArithmeticImpliesSound : Prop := ∀ (n : ℕ) (L : LieLat n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ pts L →
  Arithmetic L J₀ Γ → Sound L J₀ Γ
def ST_of : Prop := SiegelZilberPink.F.N1 → SiegelZilberPink.F.N2 → SiegelZilberPink.F.FiniteOrbitQuotient → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.P2 → F.LevelCharacterisation → F.L5 → F.WeaklySpecialIsoInvariance → WeaklySpecialAlgebraic₂ → ClosedIffZeroSetModerateGrowth → ArithmeticFiniteIndexLevel → HolomorphyOnDomain →
  InvariantFormsClosedSets → ClosedIffFrameClosed → SubvarietyAtFiniteIndex → (ExistsFormBasis → ArithmeticImpliesSound) ∧ ST

end ShimuraZilberPink.ShimuraVarietyStructure
