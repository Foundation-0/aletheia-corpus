/- Reading edition
Defines Galois compatibility of iterated vector field derivatives at two points, local
charts with lifted vector fields, and states the analytic, algebraic and continuation laws
these correspondences satisfy.
-/

import P.PureShimura.G.GaloisConjugationAxiomsForThetaModels
import P.PureShimura.C.CoreStatementsAndTheirImplications
import P.PureShimura.A.ArithmeticQuotientAxiomChain
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5
open Matrix Complex Filter Topology
open Siegel2 (NonzeroScalarProportional)
open EntrywiseAnalyticAt (domainActionMatrix)

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : ι → E → E)
def coordWeight (x : ι) (F : E → ℂ) : E → ℂ := fun p => fderiv ℂ F p (V x p)
def aevalTower_aeval_scaled (w : List ι) (F : E → ℂ) : E → ℂ := w.foldr (coordWeight V) F
def IsGaloisJetCorrespondence (σ : ℂ ≃+* ℂ) (τ : ι → ι) (p p' : E) (F F' : E → ℂ) : Prop :=
  AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p' ∧ ∀ w, σ (aevalTower_aeval_scaled V w F p) = aevalTower_aeval_scaled V (w.map τ) F' p'
def IsPolynomialExpressible (p : E) (F : E → ℂ) : Prop := ∃ (m : ℕ) (u : E → Fin m → ℂ) (i₀ : Fin m), F =ᶠ[𝓝 p] (u · i₀) ∧ ∀ i,
  AnalyticAt ℂ (u · i) p ∧ ∀ x, ∃ P : MvPolynomial (Fin m) ℂ, coordWeight V x (u · i) =ᶠ[𝓝 p] fun q => MvPolynomial.eval (u q) P
end
def ForAllAnalyticFields (P : ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E], (ι → E → E) → Prop) : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (V : ι → E → E),
    (∀ x p, AnalyticAt ℂ (V x) p) → P V
structure LocalAlgebraicChart (D : Datum2) extends FunctionalTranscendence.ThetaCoordinateChange D where
  A : Matrix (Fin N) (Fin D.n) ℂ
  exists_fourth_roots : A * B = 1 ∧ B * A = D.pm D.y₀
section
variable {D : Datum2} (K : LocalAlgebraicChart D)
def LocalAlgebraicChart.V (x : ℂ × Vec2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) :=
  (p.1 * (x.1 - (D.bracket2 D.y₀ * ad D.L ℂ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)).trace), K.A *ᵥ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2))
def LocalAlgebraicChart.hat (k : ℕ) (f : ComplexFunction2 D) (p : ℂ × (Fin K.N → ℂ)) : ℂ := p.1 ^ k * f (K.pt p.2)
def LocalAlgebraicChart.directionalDerivative11 (k : ℕ) (x : Vec2 D.n ℂ) (f : ComplexFunction2 D) : ComplexFunction2 D := fun y => coordWeight K.V (0, x) (K.hat k f) (1, K.cd y)
def HasBoundedDuplicationModel.τ (c : HasBoundedDuplicationModel D) (x : ℂ × Vec2 D.n ℂ) : ℂ × Vec2 D.n ℂ := (c.σ x.1, c.h *ᵥ (c.σ ∘ x.2))
def LocalAlgebraicChart.G (c : HasBoundedDuplicationModel D) := IsGaloisJetCorrespondence K.V c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
def LocalAlgebraicChart.J (c : HasBoundedDuplicationModel D) (k : ℕ) (f f' : ComplexFunction2 D) : Prop := K.G c (K.hat k f) (K.hat k f')
def LocalAlgebraicChart.IsComponentwiseRelated (c : HasBoundedDuplicationModel D) {κ : Type} (k : ℕ) (θ θ' : Vec2 D.n ℝ → κ → ℂ) : Prop := ∀ i, K.J c k (θ · i) (θ' · i)
def LocalAlgebraicChart.lam (c : HasBoundedDuplicationModel D) : ℂ := c.s * (K.A.map star * c.h * (D.e2 (D.co D.y₀ c.y) * K.B.map star).map c.σ).det
variable (D)
def modularAction (h : SquareMatrix D.n ℂ) (y : Vec2 D.n ℝ) : Vec2 D.n ℝ := Classical.epsilon (N.movesTo D h y)
def weightedPullback (h : SquareMatrix D.n ℂ) (k : ℕ) (f : ComplexFunction2 D) : ComplexFunction2 D := fun y => f (modularAction D h y) / D.idx5 h y ^ k
def translateFamily {κ : Type} (g : SquareMatrix D.n ℚ) (k : ℕ) (f : Vec2 D.n ℝ → κ → ℂ) (y : Vec2 D.n ℝ) (i : κ) : ℂ := certificateBoxes D (realMatrix g) k (f · i) y
def ratMatrixToComplex (g : SquareMatrix D.n ℚ) : SquareMatrix D.n ℂ := (realMatrix g).map ofReal
def IsEquivariantMatrixForm (k : ℕ) (G : Vec2 D.n ℝ → SquareMatrix D.n ℂ) : Prop := (∀ i j, (G · i j) ∈ D.polynomialGrowthFunctions) ∧ ∀ y ∈ D.X,
  (1 - D.bracket2 y) * G y * D.bracket2 D.y₀ = 0 ∧ ∀ γ ∈ D.level2 3, G (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k • (domainActionMatrix D γ * G y)
def PolynomialAction (S : Set (Vec2 D.n ℝ)) : Prop := ∀ x ∈ S, x ∈ D.X ∧ S ∈ 𝓝[D.X] x
def EuclideanPlane (α : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) (x : Vec2 D.n ℚ) : Prop := padicGL D α ∧ realMatrix α *ᵥ y = y ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}
end
def ForAllExpansions (P : ∀ {D : Datum2} (_ : LocalAlgebraicChart D) (_ : ℕ) {r : ℕ}, (Vec2 D.n ℝ → Fin r → ℂ) → Prop) : Prop :=
  ∀ (D : Datum2) K k r θ, ExpansionTermIndex (D := D) 3 k θ → @P D K k r θ

def JetCorrespondenceRingLaws : Prop := ForAllAnalyticFields fun {E ι} _ _ V => ∀ σ τ p p', (∃ S : Subring ((E → ℂ) × (E → ℂ)), ∀ a, a ∈ S ↔ IsGaloisJetCorrespondence V σ τ p p' a.1 a.2) ∧
  (∀ a, IsGaloisJetCorrespondence V σ τ p p' (fun _ => a) fun _ => σ a) ∧ (∀ F F', IsGaloisJetCorrespondence V σ τ p p' F F' → (∀ x, IsGaloisJetCorrespondence V σ τ p p' (coordWeight V x F) (coordWeight V (τ x) F')) ∧
    (F p ≠ 0 → IsGaloisJetCorrespondence V σ τ p p' F⁻¹ F'⁻¹) ∧ (∀ G G', F =ᶠ[𝓝 p] G → F' =ᶠ[𝓝 p'] G' → IsGaloisJetCorrespondence V σ τ p p' G G') ∧
    ((Function.Surjective fun x => V (τ x) p') → F =ᶠ[𝓝 p] 0 → F' =ᶠ[𝓝 p'] 0)) ∧
  (∀ T : Set ((E → ℂ) × (E → ℂ)), (∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧ ∀ x,
    ∃ b ∈ Subring.closure T, coordWeight V x a.1 =ᶠ[𝓝 p] b.1 ∧ coordWeight V (τ x) a.2 =ᶠ[𝓝 p'] b.2) → ∀ a ∈ T, IsGaloisJetCorrespondence V σ τ p p' a.1 a.2) ∧
  ∀ Φ : E → E, AnalyticAt ℂ Φ p → Φ p = p' → (∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q)) →
    ∀ F, AnalyticAt ℂ F p' → IsGaloisJetCorrespondence V (.refl ℂ) τ p p' (F ∘ Φ) F
def AlgebraicDerivativeBounds : Prop := ForAllAnalyticFields fun {_ ι} _ _ V => ∀ p F, IsPolynomialExpressible V p F → ∀ s : Finset ι, ∃ b : Finset ℂ,
  (∀ w, (∀ x ∈ w, x ∈ s) → aevalTower_aeval_scaled V w F p ∈ Subring.closure (b : Set ℂ)) ∧ ∀ R : ℝ, ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, ‖σ z‖ ≤ R) →
    ∀ w, (∀ x ∈ w, x ∈ s) → ‖σ (aevalTower_aeval_scaled V w F p)‖ ≤ C ^ (w.length + 1) * w.length.factorial
def LocalChartsExist : Prop := ∀ D, Nonempty (LocalAlgebraicChart D)
def valuationModelCriterion : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D), (∀ x p, AnalyticAt ℂ (K.V x) p) ∧ (∀ p, IsLinearMap ℂ (K.V · p) ∧ ∀ v, K.V (0, K.B *ᵥ v) p = (0, v)) ∧
  (∀ x z p F, AnalyticAt ℂ F p → coordWeight K.V x (coordWeight K.V z F) p - coordWeight K.V z (coordWeight K.V x F) p = -coordWeight K.V (0, ad D.L ℂ x.2 *ᵥ z.2) F p) ∧
  (∀ k x, ∀ f ∈ D.polynomialGrowthFunctions, K.directionalDerivative11 k x f ∈ D.polynomialGrowthFunctions) ∧ ∀ y ∈ D.X, (∀ g, D.idx5 g y = (K.A.map star * g * D.e2 (D.co D.y₀ y) * K.B.map star).det) ∧
    ∀ s, (∀ x, D.pm y *ᵥ x = 0 → K.V (0, x) (s, K.cd y) = K.V (-(D.bracket2 y * ad D.L ℂ x).trace, 0) (s, K.cd y)) ∧
    ∀ k f, (s ≠ 0 → (isChartAnalyticAt D f y ↔ AnalyticAt ℂ (K.hat k f) (s, K.cd y))) ∧ (isChartAnalyticAt D f y → ∀ x,
      coordWeight K.V x (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * x.1) • f + K.directionalDerivative11 k x.2 f))
def torsionLevelFromThreeBounds : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D) h, N.isAutomorphismMatrix D h → ∀ y ∈ D.X, ∀ y', N.movesTo D h y y' → modularAction D h y = y' ∧
  (∀ O ∈ 𝓝[D.X] y', ∀ᶠ a in 𝓝 h ×ˢ 𝓝[D.X] y, N.isAutomorphismMatrix D a.1 → N.movesTo D a.1 a.2 (modularAction D a.1 a.2) ∧ modularAction D a.1 a.2 ∈ O) ∧
  Tendsto (fun a : SquareMatrix D.n ℂ × Vec2 D.n ℝ => D.idx5 a.1 a.2) (𝓝 h ×ˢ 𝓝[D.X] y) (𝓝 (D.idx5 h y)) ∧
  ∀ k f, isChartAnalyticAt D f y' → isChartAnalyticAt D (weightedPullback D h k f) y ∧ ∀ x, K.directionalDerivative11 k x (weightedPullback D h k f) y = weightedPullback D h k (K.directionalDerivative11 k (h *ᵥ x) f) y
def ConjugationDataLaws : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D) (c : HasBoundedDuplicationModel D), K.lam c ≠ 0 ∧ Function.Bijective c.τ ∧
  (∀ x, (D.pm c.y *ᵥ x = 0 ↔ D.pm c.y' *ᵥ (c.τ (0, x)).2 = 0) ∧ (D.pm c.y *ᵥ x = 0 →
    c.σ (D.bracket2 c.y * ad D.L ℂ x).trace = (D.bracket2 c.y' * ad D.L ℂ (c.τ (0, x)).2).trace)) ∧
  (∀ k f f', K.J c k f f' → isChartAnalyticAt D f c.y ∧ isChartAnalyticAt D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    (∀ f'', K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'') ∧ ∀ l g g' a, K.J c l g g' → K.J c (k + l) (f * g) (f' * g') ∧
      (k = l → K.J c k (a • f + g) (c.σ a • f' + g'))) ∧
  (∀ (κ : Type) k j (θ θ' : Vec2 D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), K.IsComponentwiseRelated c k θ θ' → P.IsHomogeneous j →
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ))) ∧
  (∀ t ≠ 0, ∃ d : HasBoundedDuplicationModel D, d.σ = c.σ ∧ d.y = c.y ∧ d.y' = c.y' ∧ d.h = c.h ∧ d.s = c.s * t ∧ ∀ k f f', K.J d k f f' ↔ K.J c k f (t ^ k • f')) ∧
  (∃ d : HasBoundedDuplicationModel D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧ c.σ (K.lam d) * K.lam c = 1 ∧
    ∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧
  (∀ d : HasBoundedDuplicationModel D, d.y = c.y' → ∃ e : HasBoundedDuplicationModel D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧ ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'') ∧
  (c.σ = .refl ℂ → N.movesTo D c.h c.y c.y' ∧ ∀ k f f', K.J c k f f' ↔
    isChartAnalyticAt D f' c.y' ∧ f =ᶠ[𝓝[D.X] c.y] K.lam c ^ k • weightedPullback D c.h k f') ∧
  ∀ h, N.isAutomorphismMatrix D h → ∀ y ∈ D.X, ∀ y', N.movesTo D h y y' → ∃ d : HasBoundedDuplicationModel D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = 1
def CompactProjectionLaws : Prop := ∀ (D : Datum2) e, IsCompactFactorProjection D e → e * e = e ∧ (∀ x, e.map ofReal * ad D.L ℂ x = ad D.L ℂ (e.map ofReal *ᵥ x) ∧
    ad D.L ℂ x * e.map ofReal = ad D.L ℂ (e.map ofReal *ᵥ x)) ∧
  (∀ c : HasBoundedDuplicationModel D, (∀ i j, c.σ (e i j) = e i j) → c.h * e.map ofReal = e.map ofReal * c.h) ∧ ∀ y ∈ D.X,
    (∀ h h', h * e.map ofReal = h' * e.map ofReal → modularAction D h y = modularAction D h' y ∧ D.idx5 h y = D.idx5 h' y) ∧
    ∀ h, N.isAutomorphismMatrix D h → (∀ᶠ x in 𝓝[D.X] y, N.movesTo D h x x) → h * e.map ofReal = e.map ofReal
def ChartAnalyticityLaws : Prop := ∀ (D : Datum2) f, (D.IsHolomorphicAtIdentity f ↔ ∀ y ∈ D.X, isChartAnalyticAt D f y) ∧ (∀ y ∈ D.X, isChartAnalyticAt D f y → ContinuousWithinAt f D.X y ∧
    (∀ᶠ x in 𝓝[D.X] y, isChartAnalyticAt D f x) ∧ ∀ g, isChartAnalyticAt D g y → f * g =ᶠ[𝓝[D.X] y] 0 → f =ᶠ[𝓝[D.X] y] 0 ∨ g =ᶠ[𝓝[D.X] y] 0) ∧
  ∀ g S, PolynomialAction D S → IsPreconnected S → (∀ y ∈ S, isChartAnalyticAt D f y ∧ isChartAnalyticAt D g y) → ∀ y ∈ S, f =ᶠ[𝓝[D.X] y] g → Set.EqOn f g S

def ModularAlgebraicityLaws : Prop := ForAllExpansions fun {D} _ k {r} θ => (∀ j f, (TaggedMatrixRank D (k * j) f → ∀ g, padicGL D g → TaggedMatrixRank D (k * j) (certificateBoxes D (realMatrix g) (k * j) f)) ∧
    ∀ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic → D.IsHolomorphicAtIdentity f →
      (∀ s, ∀ x ∈ D.X, (P.map (MvPolynomial.eval (s • θ x))).eval (s ^ j * f x) = 0) → TaggedMatrixRank D (k * j) f) ∧
  ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → ComplexFunction2 D), (∀ i, TaggedMatrixRank D (k * j i) (f i)) → ∀ y ∈ D.X, ∃ (j₁ : ℕ) (f₁ : ComplexFunction2 D)
    (𝒪 : Finset (IntGL D.n)) (P : Polynomial (MvPolynomial (Fin r) ℂ)) (Q R : ι → Polynomial (MvPolynomial (Fin r) ℂ)),
    TaggedMatrixRank D (k * j₁) f₁ ∧ 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ D.level2 3) ∧ Set.InjOn (EntrywiseAnalyticAt.certificateBoxes D · (k * j₁) f₁ y) 𝒪 ∧
    (∀ γ ∈ D.level2 3, ∃ β ∈ 𝒪, ∀ x ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D γ (k * j₁) f₁ x = EntrywiseAnalyticAt.certificateBoxes D β (k * j₁) f₁ x ∧
      ∀ i, EntrywiseAnalyticAt.certificateBoxes D γ (k * j i) (f i) x = EntrywiseAnalyticAt.certificateBoxes D β (k * j i) (f i) x) ∧ (∀ i, (R i).Monic) ∧ ∀ s, ∀ x ∈ D.X,
    P.map (MvPolynomial.eval (s • θ x)) = ∏ β ∈ 𝒪, (Polynomial.X - Polynomial.C (s ^ j₁ * EntrywiseAnalyticAt.certificateBoxes D β (k * j₁) f₁ x)) ∧ ∀ i,
      ((R i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j i * f i x) = 0 ∧
      s ^ j i * f i x * (P.derivative.map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x) =
        ((Q i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x)
def AdaptedProfileScheme : Prop := ForAllExpansions fun {D} K k {r} θ => (∃ 𝒢 : Set (ℕ × (Vec2 D.n ℝ → SquareMatrix D.n ℂ)), 𝒢.Finite ∧ (∀ a ∈ 𝒢, IsEquivariantMatrixForm D (k * a.1) a.2) ∧
    ∀ y ∈ D.X, ∃ a ∈ 𝒢, (a.2 y).det ≠ 0) ∧ ∀ m G, IsEquivariantMatrixForm D (k * m) G →
  let H := fun j (f : ComplexFunction2 D) => ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
  H (m * D.n) (fun y => (G y).det) ∧ H (k * m * K.N + 1) (fun y => (K.A.map star * G y * K.B.map star).det ^ k) ∧ ∀ a,
    (∀ i, H (m + 1) fun y => ∑ l, G y l a * K.directionalDerivative11 k (Pi.single l 1) (θ · i) y) ∧ ∀ i j,
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * of fun i j => ∑ l, G y l a * K.directionalDerivative11 (k * m) (Pi.single l 1) (G · i j) y) i j) ∧
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * ad D.L ℂ (fun l => G y l a) * G y) i j) ∧
    ∀ m' G', IsEquivariantMatrixForm D (k * m') G' → H (m * (D.n - 1) + m') fun y => ((G y).adjugate * G' y) i j
def ValuationLowerBound2 : Prop := ForAllExpansions fun {D} K k {_} _ => ∀ y ∈ D.X, ∀ j, (∀ f, TaggedMatrixRank D (k * j) f → IsPolynomialExpressible K.V (1, K.cd y) (K.hat (k * j) f)) ∧
  ∀ G, IsEquivariantMatrixForm D (k * j) G → ∀ a b, IsPolynomialExpressible K.V (1, K.cd y) (K.hat (k * j) (G · a b))
def BoundedGenericLift2 : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D) k f, ∀ y ∈ D.X, IsPolynomialExpressible K.V (1, K.cd y) (K.hat k f) → (∀ c : HasBoundedDuplicationModel D, c.y = y → ∃ f', K.J c k f f') ∧
  (∃ b : Finset ℂ, ∀ c : HasBoundedDuplicationModel D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f) ∧
  ∀ c : (ℂ ≃+* ℂ) → HasBoundedDuplicationModel D, (∀ᶠ σ in hProd5, (c σ).σ = σ ∧ (c σ).y = y ∧ (c σ).y' = y ∧ (c σ).s = 1) → Tendsto (fun σ => (c σ).h) hProd5 (𝓝 1) →
    ∃ O ∈ 𝓝[D.X] y, ∃ f', (∀ᶠ σ in hProd5, K.J (c σ) k f (f' σ) ∧ ∀ x ∈ O, isChartAnalyticAt D (f' σ) x) ∧ TendstoUniformlyOn f' f hProd5 O
def LocalAlgebraicChart.parameterFiber {D : Datum2} (K : LocalAlgebraicChart D) (p : ℂ × (Fin K.N → ℂ)) := D.e2 (K.B *ᵥ p.2) * K.B.map star
def factorization3 : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D) (c : HasBoundedDuplicationModel D), let n := fun p => (K.A.map star).map c.σ * c.h⁻¹ * K.parameterFiber p
  (n (c.s, K.cd c.y')).det ≠ 0 ∧ (∀ i a, K.G c (K.parameterFiber · i a) fun p => (c.h⁻¹ * K.parameterFiber p * (n p)⁻¹) i a) ∧
    K.G c Prod.fst fun p => p.1 / ((n p).det * K.lam c)
def ModelTransitionBounds : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ (c : HasBoundedDuplicationModel D) θ' m G (G' : Vec2 D.n ℝ → SquareMatrix D.n ℂ) S, IsEquivariantMatrixForm D (k * m) G → K.IsComponentwiseRelated c k θ θ' →
  (∀ a b, K.J c (k * m) (G · a b) (G' · a b)) → PolynomialAction D S → IsPreconnected S → c.y' ∈ S →
  (∀ x ∈ S, (∀ i, isChartAnalyticAt D (θ' · i) x) ∧ ∀ a b, isChartAnalyticAt D (G' · a b) x) → ∀ x ∈ S,
    (∀ 𝒯, D.Base 3 θ 𝒯 → (∃ T ∈ 𝒯, ∏ i ∈ T, θ' x i ≠ 0) → θ' x ≠ 0 → ∃ y ∈ D.X, NonzeroScalarProportional (θ' x) (c.σ ∘ θ y)) ∧
    ∀ y ∈ D.X, (G' x).det ≠ 0 → NonzeroScalarProportional (θ' x) (c.σ ∘ θ y) → ∃ d : HasBoundedDuplicationModel D, d.σ = c.σ ∧ d.y = y ∧ d.y' = x ∧ K.IsComponentwiseRelated d k θ θ' ∧
      d.h * (G y).map c.σ = d.s ^ (k * m) • (c.h * G' x) ∧ K.lam d ^ k = K.lam c ^ k
def LocalImmersionStatement : Prop := ForAllExpansions fun {D} K _ {r} θ => ∀ y ∈ D.X, ∃ I : Fin (K.N + 1) → Fin r,
  Function.Injective (fderiv ℂ (fun p a => K.hat 1 (θ · (I a)) p) (1, K.cd y)) ∧ ∀ i, ∃ (j : ℕ) (P : MvPolynomial (Option (Fin (K.N + 1))) ℂ),
    P.IsHomogeneous j ∧ (∀ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) P = 0) ∧
      ∃ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) (MvPolynomial.pderiv none P) ≠ 0
def PolyGrowthCongruentIsUnipotent : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ e (c d : HasBoundedDuplicationModel D) θ', IsCompactFactorProjection D e → K.IsComponentwiseRelated c k θ θ' → d.σ = c.σ → d.y' = c.y' → K.IsComponentwiseRelated d k θ θ' →
  K.lam d ^ k = K.lam c ^ k ∧ ∃ β ∈ D.level2 3, d.y = act2 β c.y ∧ c.h * (e.map ofReal).map c.σ = d.h * domainActionMatrix D β * (e.map ofReal).map c.σ ∧
    ∀ j f f', K.J d (k * j) f f' ↔ K.J c (k * j) (EntrywiseAnalyticAt.certificateBoxes D β (k * j) f) f'
def FieldInequalityAt {D : Datum2} (K : LocalAlgebraicChart D) (k : ℕ) {r : ℕ} (θ θ' : Vec2 D.n ℝ → Fin r → ℂ) (σ : ℂ ≃+* ℂ) (x : Vec2 D.n ℝ) (d : HasBoundedDuplicationModel D) : Prop :=
  d.σ = σ ∧ d.y' = x ∧ K.IsComponentwiseRelated d k θ θ'
def ContinuationAlongContractible : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ (c : HasBoundedDuplicationModel D) θ' S (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → ComplexFunction2 D), PolynomialAction D S →
  ContractibleSpace S → (∀ x ∈ S, ∃ d, FieldInequalityAt K k θ θ' c.σ x d) → c.y' ∈ S → K.IsComponentwiseRelated c k θ θ' → (∀ i, TaggedMatrixRank D (k * j i) (f i)) →
  ∃ f' : ι → ComplexFunction2 D, (∀ i, K.J c (k * j i) (f i) (f' i)) ∧ ∀ x ∈ S, ∃ d, FieldInequalityAt K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * j i) (f i) (f' i)
def existsGoodWronskianScalar : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ σ θ', (∀ x ∈ D.X, ∃ d, FieldInequalityAt K k θ θ' σ x d) → ∀ x d x' d',
  FieldInequalityAt K k θ θ' σ x d → FieldInequalityAt K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k

end PureShimura2.scaleFactor5
