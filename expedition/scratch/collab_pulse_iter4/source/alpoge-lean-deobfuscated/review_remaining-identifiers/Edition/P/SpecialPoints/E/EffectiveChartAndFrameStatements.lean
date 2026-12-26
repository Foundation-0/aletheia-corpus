/- Reading edition
Defines uniform bounds for algebraic presentations, étale chart lifts, differential
frames, short jet pairings, transformed polynomial coefficients and arithmetic models.
-/

import P.SpecialPoints.E.EffectiveModelAndReductionSpecs
import P.PureShimura.M.ModelCompatibilityAndReductionHypotheses
import P.PureShimura.Q.QuasiPeriodicFieldsAndJetRows

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C
open Matrix MvPolynomial NumberField PureShimura2 PureShimura2.matrixSubring2
open MatrixGroup (AuxiliaryBounds TorsionExponents Is AlgNumbers)
open normProduct (GradedPairingData GlobalChartModel FiniteIntegralCover ratMatrixToComplex)
open scaleFactor5 (LocalAlgebraicChart)
open extendLie (CompatibleTransport TriBits Compat ProjectionConclusion IsEtaleCoordinates)
open M (boundedAlgField hCrossIntegral SubFamily FrobeniusNorm HasBoundedModelData HasBoundedAlgCoords generators6 GeneralPosition2)

section
variable (R : ℕ) {σ B : Type} [Fintype σ] [CommRing B] (ρ : σ → B)
def SubmoduleReindexing (a : B) : Prop := ∃ P, SizeAtMost2 R P ∧ a = aeval ρ P
def BoundedGeneratingFamily : Prop := Fintype.card σ ≤ R ∧ Subring.closure (Set.range ρ) = ⊤ ∧ coeffBound2 R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ
def boundedChartPresentation {N n : ℕ} (P : isChartPlace B N n) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := BoundedGeneratingFamily R ρ ∧
  (∀ b, SubmoduleReindexing R ρ (P.t b) ∧ (∀ i, SubmoduleReindexing R ρ (P.d b (ρ i))) ∧ ∀ i, SubmoduleReindexing R ρ (P.l b i) ∧ ∀ j, SubmoduleReindexing R ρ (P.Γ b i j)) ∧
  (∀ i, SubmoduleReindexing R ρ (P.h i) ∧ ∀ j k, SubmoduleReindexing R ρ (P.c i j k)) ∧ ∀ Q ∈ 𝒬, (P.τ Q).totalDegree ≤ R ∧ ∀ e, SubmoduleReindexing R ρ ((P.τ Q).coeff e)
end
def boundedEtaleLifts (N R : ℕ) {s : GradedPairingData} {σ B : Type} [CommRing B] (ρ : σ → B) (P : isChartPlace B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → (N : B) ∉ 𝔪 → ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : SquareMatrix s.N U) (n : ℕ)
    (υ : Fin n → U) (q : Ideal U), IsUnit (N : U) ∧ ι.Etale ∧ EquivariantBasisChanges P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ BoundedGeneratingFamily R υ ∧ (∀ i, SubmoduleReindexing R υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → natSmulCancels P ι g d a → (∀ i, SubmoduleReindexing R υ (d (υ i))) ∧ ∀ i, SubmoduleReindexing R υ (a i)
def frobeniusFixedEtaleLifts (N₀ : ℕ) {s : GradedPairingData} {B : Type} [CommRing B] (P : isChartPlace B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : B →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : SquareMatrix s.N U) (y : U →+* k), ι.Etale ∧ EquivariantBasisChanges P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
structure BoundedGradedLieData (R : ℕ) (s : GradedPairingData) {l : ℕ} (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop
    extends TaggedSlotIndex s H μ 𝒬 where
  sz : Small2 s.L R ∧ l ≤ R ∧ (∀ i a, |H.wt i a| ≤ R) ∧ (∀ a, |μ a| ≤ R) ∧ ∀ Q ∈ 𝒬, SizeAtMost2 R Q
  out : ∃ S : Finset (SquareMatrix s.N ℚ), (∀ δ ∈ S, ∀ i j, flagWeightsSatisfy R (δ i j)) ∧ ∀ g, Lie.isAutomorphismMatrix H.L g → ∃ δ ∈ S, ∃ k ∈ FiniteGrowthAlgebra.G H ⊤ ⊤, g = k * ratMatrixToComplex δ
  lang : ∀ (p e : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → R < p → 0 < e → ∀ g : SquareMatrix s.N k, Lie.isAutomorphismMatrix H.L g →
    Commute g (intervalGrading s k) → (∀ Q ∈ 𝒬, hbStep (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : SquareMatrix s.N k, Lie.isAutomorphismMatrix H.L u ∧
      Commute u (intervalGrading s k) ∧ (∀ Q ∈ 𝒬, hbStep (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u
variable (F : ℕ → ℕ)
def ForAllBoundedGeneratedDomains (Q : ∀ (_ : ℕ) {σ B : Type} [Fintype σ] [CommRing B], (σ → B) → Prop) : Prop :=
  ∀ R (σ B : Type) [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] (ρ : σ → B), ScaleAtLeast65536 R → BoundedGeneratingFamily R ρ → Q R ρ
def effectiveRadicalMembership : Prop := ForAllBoundedGeneratedDomains fun R _ B _ _ ρ => ∀ (ι : Type) [Fintype ι] (a : ι → B) b, Fintype.card ι ≤ R → (∀ i, SubmoduleReindexing R ρ (a i)) → SubmoduleReindexing R ρ b →
  (∀ x : B →+* ℂ, (∀ i, x (a i) = 0) → x b = 0) → ∃ N e : ℕ, 0 < N ∧ N ≤ F R ∧ e ≤ F R ∧ ∃ c : ι → B, (∀ i, SubmoduleReindexing (F R) ρ (c i)) ∧
    N * b ^ e = ∑ i, c i * a i
def uniformFactorialLocalization : Prop := ForAllBoundedGeneratedDomains fun R _ B _ _ ρ => ∀ n (t : Fin n → B) (N : ℕ), (∀ b, SubmoduleReindexing R ρ (t b)) → 0 < N →
  IsEtaleCoordinates (algebraMap B (Localization.Away (N : B)) ∘ t) → IsEtaleCoordinates (algebraMap B (Localization.Away ((F R).factorial : B)) ∘ t)
def effectiveEtaleChartLifting : Prop := ForAllBoundedGeneratedDomains fun R _ B _ _ ρ => ∀ (s : GradedPairingData) l (H : Transfer4.WeightedLieData s.N l) μ 𝒬 (P : isChartPlace B s.N s.m), BoundedGradedLieData R s H μ 𝒬 → P.withinBounds → boundedChartPresentation R ρ P 𝒬 →
  (∀ ε : B →+* ℂ, ∃ g, EquivariantBasisChanges P 𝒬 ε g) → IsEtaleCoordinates (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t) →
    ∀ N, 0 < N → (F R).factorial ∣ N → frobeniusFixedEtaleLifts N P 𝒬 ∧ boundedEtaleLifts N (F N) ρ P 𝒬
def etaleLiftsUnderLocalization : Prop := ∀ R N (s : GradedPairingData) (σ B B' : Type) [CommRing B] [CommRing B'] [Algebra B B'] [IsLocalization.Away (N : B) B'] (ρ : σ → B)
  (P : isChartPlace B s.N s.m) P' 𝒬, P.Upper (algebraMap B B') 𝒬 P' → boundedEtaleLifts N R ρ P 𝒬 →
    boundedEtaleLifts 1 R (algebraMap B B' ∘ ρ) P' 𝒬
def BoundedRepresentation (R : ℕ) {K : TriBits} (ζ : 𝓞 K) : Prop := flagWeightsSatisfy R ζ ∧ K = .adjoin ℚ {((ζ : K) : ℂ)}
def boundedNumberFieldGenerators : Prop := ∀ R, ScaleAtLeast65536 R → ∃ (ζ : 𝓞 (boundedAlgField R)) (N : ℕ), 0 < N ∧ N ≤ F R ∧ BoundedRepresentation (F R) ζ ∧
  (∀ z, flagWeightsSatisfy R z → SubmoduleReindexing (F R) ![((ζ : boundedAlgField R) : ℂ), (N : ℂ)⁻¹] z) ∧ (∀ a : 𝓞 (boundedAlgField R), ((a : boundedAlgField R) : ℂ) ∈ Subring.closure {((ζ : boundedAlgField R) : ℂ), (N : ℂ)⁻¹}) ∧
    Ab (F R) fun p V => ∀ a ∈ boundedAlgField R, V.valuation a < 1 → a / p ∈ V

def FormAlgebra (D : Datum2) (α : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) : Prop := realMatrix α *ᵥ y = y ∧ ∃ (V : ValuationSubring ℂ) (e : ℂ), e ≠ 0 ∧ V.valuation e < 1 ∧
  LinearMap.range (D.pm y).mulVecLin ≤ ⨆ l, ⨆ _ : V.valuation l = V.valuation e, Module.End.eigenspace (ratMatrixToComplex α).mulVecLin l
section
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n : ℕ} (c : matrixSubring2.FiniteCoords μ n)
def blockMinGram (w : List (Fin n)) (b : Fin n) (w' : List (Fin n)) (b' : Fin n) : μ.M := c.row w b ⬝ᵥ (killingMatrix2 D.L μ.M)⁻¹ *ᵥ c.row w' b'
def fixedByLevelThree (a : μ.M) : Prop := ∀ γ ∈ D.level2 3, ∀ π, μ.IsPullback2 (castMap2 γ) π → π a = a
end
def adjointStabilityOfLevelThree : Prop := ∀ (D : Datum2) (W : Submodule ℂ (Vec2 D.n ℂ)), (∀ x, stripRegion D x → x ∈ W) → (∀ γ ∈ D.level2 3, ∀ x ∈ W, ratMatrixToComplex (castMap2 γ) *ᵥ x ∈ W) →
  ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W
def jetRowReconstruction : Prop := ForAllEmbeddedDomainCoordinates fun {D _} μ {n} c => ∀ N α π y (P : isChartPlace μ.M N n) (e Z : SquareMatrix N μ.M) (w : Fin N → List (Fin n)) (b : Fin N → Fin n),
  D.EquivariantBasisChanges D α → FormAlgebra D α y → μ.IsPullback2 α π → c.weightedSimplex y → (∀ i, P.t i = c.t i ∧ fixedByLevelThree (c.t i) ∧ ∀ a, P.d i a = c.δ i a) →
  (∀ i j, (P.l i j ∈ μ.O y ∧ fixedByLevelThree (P.l i j)) ∧ ∀ k, P.Γ i j k ∈ μ.O y ∧ fixedByLevelThree (P.Γ i j k) ∧ e j k ∈ μ.O y ∧ Z j k ∈ μ.O y ∧ fixedByLevelThree (Z j k)) →
  Z * (of fun i => P.jets (w i) (b i)) = 1 → (P.l.map (μ.val y)).rank = n →
  (∀ i, e.map (P.d i) + e * P.Γ i = P.localPairing π.toRingHom (P.d i) * e) → P.l.map π * e = (of fun b i => P.d i (π (P.t b))) * P.l →
    ∀ u a, c.row u a = (P.jets u a ᵥ* Z) ᵥ* of fun i => c.row (w i) (b i)
def existsNormalizedJetFrame : Prop := ForAllLocalData fun {_ D} o _ {_} μ ψ {n} a c x L => ∀ s E₀, CompatibleData D s E₀ → ∃ (P : isChartPlace L s.N n) (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n),
  P.withinBounds ∧ a.Has2 P ∧ Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i)) ∧ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧
    ∀ i, (w i).length ≤ 2 ∧ P.jets (w i) (b i) = Pi.single i 1 ∧ (P.h i = 0 ∨ P.h i = -1)
def realizedFrameIdentities : Prop := ForAllEmbeddedDomainCoordinates fun {D _} μ {n} c => ∀ N (A : Type) [CommRing A] (P : isChartPlace A N n) (φ : A →+* μ.M) 𝓔, Real c P φ 𝓔 →
  𝓔 * (killingMatrix2 D.L μ.M)⁻¹ * 𝓔ᵀ * (of fun i j => φ (P.c i * P.c j).trace) = 1 ∧
    ∀ b j k, φ ((P.l b ᵥ* P.c j) k) = φ (∑ i, (P.l i k * P.jets [i] b j - P.l i j * P.jets [i] b k))
def jacobianPowerRepresentation : Prop := ForAllModels2 fun {T D} o m => ∀ (K : LocalAlgebraicChart D) (h : K.N = T.n), ∃ t : ℂ, t ≠ 0 ∧ ∀ I, ∀ y ∈ D.X, T.ev (o.sec y) (m.J I) =
  t * LinearGroup.chartJetDet K.toThetaCoordinateChange (fun i x => T.ev (o.sec x) (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k
abbrev LatticeExpression (n : ℕ) := (Fin 3 → Option (Fin n)) × Fin n
def dyadicScale {n : ℕ} (u : LatticeExpression n) : List (Fin n) := (List.ofFn u.1).reduceOption
section
variable (R : ℕ) {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) (m : T.termModel)
def Condition : Prop := D.n ≤ R ∧ HasBoundedModelData m R ∧ ∃ x g, FormAlgebra D (o.mat g) (o.pr x) ∧ HasBoundedAlgCoords m R x ∧ generators6 m R m g
def FrameworkConditions (ξ : T.X) (ε : T.F →+* ℂ) : Prop := GeneralPosition2 ξ ∧ ∀ f, Val ⊥ ξ f (ε f)
def Corresponds {n : ℕ} (a : complementDigitSum m n) (S : T.R → Prop) (f : T.F) : Prop := ∃ e ≤ R, ∃ Φ ∈ T.fixedPoints m.Γ, S Φ ∧
  T.extendedDegree (e * (T.k * (T.n + 1) + 2)) Φ ∧ T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ
end
def ForAllGaloisExtensions (Q : ∀ {T : AuxiliaryBounds} (_ : T.termModel) (_ : ℕ), T.X → (T.F →+* ℂ) → Prop) : Prop := M.ForAllBoundedModels fun _ m R => ∀ ξ ε, FrameworkConditions ξ ε → Q m R ξ ε
def genericDerivativeBound : Prop := ForAllGaloisExtensions fun {_} m R ξ ε => ∀ n (a : complementDigitSum m n) i f, a.Support2 ξ → firstRadius ℂ R (hCrossIntegral m ξ) (ε f) → firstRadius ℂ (F R) (hCrossIntegral m ξ) (ε (a.d i f))
def boundedGenericValueLocus : Prop := ForAllGaloisExtensions fun {T} m R ξ ε => ∀ (ι : Type) [Fintype ι] (f : ι → T.F), Fintype.card ι ≤ R → firstRadius ℂ R (hCrossIntegral m ξ) (ε ∘ f) →
  ∃ S : (ι → ℂ) → Prop, coeffBound2 (F R) S ∧ S (ε ∘ f) ∧ ∀ v, S v → ∃ x, ∀ i, Val ⊥ x (f i) (v i)
def boundedRowTransition : Prop := ForAllGaloisExtensions fun {T} m R ξ ε => ∀ D (o : TorsionExponents T D) (K : LocalAlgebraicChart D) (μ : DifferentialFieldModel K) ψ n (a a' : complementDigitSum m n) (c c' : matrixSubring2.FiniteCoords μ n) g π, hasSplitHeight μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ψ (a'.t b) = c'.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → μ.IsPullback2 (o.mat g) π →
  generators6 m R m g → a.Support2 ξ → a'.Support2 ξ → ∃ κ : LatticeExpression n → LatticeExpression n → T.F, firstRadius ℂ (F R) (hCrossIntegral m ξ) (fun u v => ε (κ u v)) ∧
    (∀ x, a.Support2 x → a'.Support2 (g • x) → ∀ u v, ∃ z, Val ⊥ x (κ u v) z) ∧ ∀ u, (π ∘ c'.row (dyadicScale u) u.2) ᵥ* (ratMatrixToComplex (o.mat g)).map (algebraMap ℂ μ.M) =
      ∑ v, ψ (κ u v) • c.row (dyadicScale v) v.2
def forCompatibleChartFrames (Q : ∀ {T : AuxiliaryBounds} {D : Datum2} (_ : TorsionExponents T D) (m : T.termModel) (_ : ℕ) (s : GradedPairingData) (_ : Matrix (Fin s.N) (Fin D.n) ℂ) {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K}
    (_ : T.F →+* μ.M), complementDigitSum m s.m → matrixSubring2.FiniteCoords μ s.m → Prop) : Prop := ForAllModels2 fun {_ D} o m => ∀ R s E₀ (K : LocalAlgebraicChart D) (μ : DifferentialFieldModel K) ψ (a : complementDigitSum m s.m)
  (c : matrixSubring2.FiniteCoords μ s.m), Condition R o m → CompatibleData D s E₀ → hasSplitHeight μ o m ψ → (∃ x, a.Support2 x) → (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) →
    (∀ x, a.Support2 x → c.weightedSimplex (o.pr x)) → Q o m R s E₀ ψ a c
def ShortRowPairingRepresentations (S : ∀ {T : AuxiliaryBounds}, T.termModel → ℕ → T.R → Prop) : Prop := forCompatibleChartFrames fun {_ _} _ m R _ _ _ _ ψ a c => ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 →
  ∃ f, ψ f = blockMinGram c w b w' b' ∧ Corresponds (F R) m a (S m (F R)) f
def ShortRowTransformRepresentations (S : ∀ {T : AuxiliaryBounds}, T.termModel → ℕ → T.R → Prop) : Prop := forCompatibleChartFrames fun {_ D} _ m R s E₀ _ μ ψ a c => ∀ l (H : Transfer4.WeightedLieData s.N l) ν 𝒬, BoundedGradedLieData R s H ν 𝒬 →
  ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), (∀ i, (w i).length ≤ 2) → ∀ Q ∈ 𝒬, ∀ e, ∃ f, Corresponds (F R) m a (S m (F R)) f ∧
    ψ f = (hbStep (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M) * (killingMatrix2 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) Q).coeff e
def ShortRowPairingAndTransformRepresentations : Prop := ShortRowPairingRepresentations F (fun _ _ _ => True) ∧ ShortRowTransformRepresentations F fun _ _ _ => True
def boundedPairingNumerators : Prop := ShortRowPairingRepresentations F SubFamily
def boundedTransformNumerators : Prop := ShortRowTransformRepresentations F SubFamily
def boundedFrameReductionCover : Prop := ForAllModels2 fun {T D} o m => ∀ R s l (H : Transfer4.WeightedLieData s.N l) ν 𝒬 E₀ R' (q : Fin 2 → AlgNumbers), Condition R o m → BoundedGradedLieData R s H ν 𝒬 → CompatibleData D s E₀ →
  F R ≤ R' → (∀ i, flagWeightsSatisfy R' (q i)) → (∀ z, flagWeightsSatisfy (F R) z → SubmoduleReindexing R' q z) → ∃ (r : ℕ) (a : Fin r → FrameReduction o m H 𝒬 E₀), (∀ x, D.IsSpecialPoint (o.pr x) → HasBoundedAnnihilatingPolynomial x) ∧
    (∀ i j, IsBoundedIsogeny (a i) (a j)) ∧ (∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, SubFamily m (F R) (b j)) ∧ m.generatorMonomial c ^ k = ∑ j, b j * (a j).u) ∧
    ∀ j, ↑(a j).cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → (a j).A, boundedChartPresentation (F R') ρ (a j).P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgNumbers T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z ((a j).I 0))

section
variable (R : ℕ) {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits}
def RankPresentation {N : ℕ} (g : GlobalChartModel C s K N) : Prop := ∃ (n : ℕ) (υ : Fin n → g.R) (ζ : 𝓞 K), BoundedGeneratingFamily R υ ∧ BoundedRepresentation R ζ ∧ SubmoduleReindexing R υ (g.o ζ) ∧ (∀ l, SubmoduleReindexing R υ (g.f l)) ∧
  ∀ b, g.t b ∈ Set.range g.f ∧ (∀ i, SubmoduleReindexing R υ (g.d b (υ i))) ∧ ∀ i, SubmoduleReindexing R υ (g.A b i)
def boundedArithmeticModel (W : CompatibleTransport D C s K) : Prop := W.k ≤ R ∧ ∃ ζ, BoundedRepresentation R ζ ∧ ∀ j, (∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) ∧
  ∃ ρ : Option (Fin (C.r 3)) → W.S j, (∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) ∧ boundedEtaleLifts 1 R ρ (W.P j) W.𝒬
end
def effectiveArithmeticModelExistence : Prop := ForAllModels2 fun {T D} o m => ∀ (C : D.ThetaFamilyData) ε R s l (H : Transfer4.WeightedLieData s.N l) ν 𝒬 E₀, Is o 1 C 3 m → normalizationMatrix.IsScaledLinearChange C o m ε →
  Condition R o m → BoundedGradedLieData R s H ν 𝒬 → CompatibleData D s E₀ → flagWeightsSatisfy R (C.ζ 3) → ∃ R' ≤ F R, ∃ N₀ ≤ F R, R ≤ R' ∧ 0 < N₀ ∧ R.factorial ∣ N₀ ∧
    ∃ (W : CompatibleTransport D C s (boundedAlgField R')) (ψ : W.F ≃+* T.F), boundedArithmeticModel (F R) W ∧ Compat o m ε W ψ ∧
    (∀ p (v : normProduct.Place2 p), p.Prime → ¬ p ∣ N₀ → ∀ a ∈ boundedAlgField R', v.V.valuation a < 1 → a / p ∈ v.V) ∧
    ∀ G : W.FieldOfDefinition H N₀ → W.FieldOfDefinition H N₀, ProjectionConclusion (G · |>.fin) ∧ ProjectionConclusion (G · |>.gen) ∧ ProjectionConclusion (G · |>.cast_val_of_dvd) ∧ ProjectionConclusion (G · |>.intervalProjection2) ∧
      ProjectionConclusion (G · |>.bounded_of_bounded_mul) ∧ ProjectionConclusion (G · |>.fr) ∧ ProjectionConclusion (G · |>.arithmetic_action_preserves_curve) ∧ ProjectionConclusion (G · |>.hk)
def boundedChartFamilyExistence : Prop := extendLie.ForAllBoundedTuples fun {_ C s _} W _ _ N => ∀ R, boundedArithmeticModel R W → W.isogenyIntegralAway N → ∃ 𝒢, W.isFiniteChartCover N 𝒢 ∧ FiniteIntegralCover C s 𝒢 ∧ ∀ g ∈ 𝒢, RankPresentation R g

end PureShimuraBounds2.C
