/- Reading edition
Defines Taylor series data, weight-supported vectors, frame charts and many
proposition-valued statements about local power series solutions, ℓ-adic valuation decay
and Hecke coset finiteness, with their implication assemblies.
-/

import P.PureShimura.S.SemisimplicityAndGeneralPositionStatements
import P.PureShimura.D.DifferentialRingAndWronskianSpecs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence
open Matrix PureShimura2.LatticeModel Filter Topology
open Transfer4 (RulePiece logT Eqv queryKey CoordDual IsAdaptedPoint digitIndex)

def IsTaylorSeriesAtZero (φ : ℂ → ℂ) (S : PowerSeries ℂ) : Prop :=
  AnalyticAt ℂ φ 0 ∧ ∀ n, PowerSeries.coeff n S = iteratedDeriv n φ 0 / n.factorial
section
variable {D : Datum2} (s : TaggedSlotIndex)
abbrev Frame2 (D : Datum2) := Matrix (Fin s.s.N) (Fin D.n) ℂ
def productCoeff (E : Frame2 s D) (Z : Vec2 s.s.N ℂ) (x : Vec2 D.n ℝ) : Prop := x ∈ D.X ∧ normProduct.Frame s.s x (ex s.H (-Z) * E)
def IsNilpotentFrameCurve (E : Frame2 s D) (Z : Vec2 s.s.N ℂ) (w : ℂ → Vec2 D.n ℝ) : Prop := ad s.H.L ℂ Z ^ 3 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), productCoeff s E (z • Z) (w z)
def TriBits (Λ : FiniteGrowthAlgebra.AuxVar2 s.l) (E : Frame2 s D) : Set (Vec2 D.n ℝ) := {x | ∃ Z, ActiveKeysBounded s.H s.μ Λ Z ∧ productCoeff s E Z x}
def ControlAssignment (Λ : FiniteGrowthAlgebra.AuxVar2 s.l) (E : Frame2 s D) (S : Set (Vec2 D.n ℝ)) : Prop :=
  ∀ Z w, ActiveKeysBounded s.H s.μ Λ Z → IsNilpotentFrameCurve s E Z w → ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S
def perm2 (Λ : FiniteGrowthAlgebra.AuxVar2 s.l) : Set (Vec2 s.s.N ℂ) := {a | ∀ i, a i ≠ 0 → s.H.wt i ∈ Λ}
def IsAdaptedChartData (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (y : Vec2 D.n ℝ) (Λ : FiniteGrowthAlgebra.AuxVar2 s.l) (E : Frame2 s D) : Prop :=
  GeneralPosition2 D U t y ∧ productCoeff s E 0 y ∧ E.mulVec '' compatibleVectors D U t y = perm2 s Λ
def negOneWeightCard (Λ : FiniteGrowthAlgebra.AuxVar2 s.l) : ℕ := Nat.card {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
end
def ForAllSystems (Q : ∀ (D : Datum2) (s : TaggedSlotIndex), Frame2 s D → Vec2 D.n ℝ → Prop) : Prop := ∀ D s E y, productCoeff s E 0 y → Q D s E y
def FrameRigidityStatement : Prop := ForAllSystems fun D s E y => (∀ x, productCoeff s E 0 x → x = y) ∧ (∀ q, Lie.isAutomorphismMatrix s.H.L q → isWeightTriangular s.H s.μ q → productCoeff s (q * E) 0 y) ∧
  (∀ E', productCoeff s E' 0 y → ∃ q, Lie.isAutomorphismMatrix s.H.L q ∧ isWeightTriangular s.H s.μ q ∧ E' = q * E) ∧
  (∀ d α E', normProduct.IsBoundedIsogeny D D d α → E' * normProduct.ratMatrixToComplex α = E → productCoeff s E' 0 (normProduct.translateWitt α y)) ∧ ∀ Z, ad s.H.L ℂ Z ^ 3 = 0 → (∃ w, IsNilpotentFrameCurve s E Z w) ∧
    ∀ w, IsNilpotentFrameCurve s E Z w → AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 ∧ (fun z => w z - y) =O[𝓝 0] fun z => z
def SpecialLocusAlgebraicity : Prop := ForAllSystems fun D s E _ => ∀ V y₁, D.TorsionMatrixCompatibility V y₁ → ∃ T : Set (MvPolynomial (Fin s.s.N) ℂ), ∀ Z x,
  ActiveKeysBounded s.H s.μ ⊤ Z → productCoeff s E Z x → (x ∈ D.subspaceSlice V y₁ ↔ ∀ P ∈ T, MvPolynomial.eval Z P = 0)
def EquivariantFiberLiftExists : Prop := ForAllSystems fun D s E _ => ∀ Λ M U y₀, D.TorsionMatrixCompatibility U y₀ → ControlAssignment s Λ E (orbitSet (D.level2 M) (D.subspaceSlice U y₀)) →
  ∃ γ ∈ D.level2 M, TriBits s Λ E ⊆ act2 γ '' D.subspaceSlice U y₀
def GroupTranslatesControlled : Prop := ForAllSystems fun _ s E _ => ∀ Λ, ∀ q ∈ FiniteGrowthAlgebra.G s.H Λ ⊤, isWeightTriangular s.H s.μ q → ControlAssignment s Λ (q * E) (TriBits s Λ E)
def ChartFillsSpecialLocus : Prop := ∀ (D : Datum2) s U t y Λ (E : Frame2 s D), IsAdaptedChartData s U t y Λ E → TriBits s Λ E ⊆ D.subspaceSlice U y ∧ negOneWeightCard s Λ = D.hFinMod U y ∧
  ∀ᶠ x in 𝓝[D.subspaceSlice U y] y, x ∈ TriBits s Λ E

variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ}
def budget (C : D.ThetaFamilyData) (v : RulePiece p) (κ : ℕ) (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : ℝ := v.ν (f y) / digitIndex C v y ^ κ
def diagonalEqualizer (D : Datum2) {p : ℕ} (j M : ℕ) (k : SquareMatrix D.n (HasBoundedProjectiveCoords p)) : Set (SquareMatrix D.n ℚ) := {α | normProduct.IsBoundedIsogeny D D (p ^ j) α ∧ congruentModAwayFromP M (auxWidth p α) k}
def ThetaCoordinateCompatibility : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) p (v : RulePiece p) k M, HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k → 0 < M → 3 ∣ M →
  (∀ κ f, (CoordDual C v M κ f → D.IsAutomorphicForm M (k * κ) f) ∧ (D.IsAutomorphicForm M (k * κ) f → ∃ a : ℂ, a ≠ 0 ∧ CoordDual C v M κ (a • f))) ∧
  (∀ y ∈ D.X, ∃ (κ : ℕ) (g : Vec2 D.n ℝ → ℂ), g y ≠ 0 ∧ ∀ a, CoordDual C v M κ fun x => g x * C.θ M x a) ∧
  (∀ S, LinearGroup.approxClosure D M S → ∀ y ∈ D.X, y ∉ S → ∃ κ f, CoordDual C v M κ f ∧ f y ≠ 0 ∧ ∀ x ∈ S, f x = 0) ∧
  ∀ (w : normProduct.Place2 p) κ f i, (∀ x, x ∈ w.V ↔ v.ν x ≤ 1) → CoordDual C v M κ f → normProduct.Control w C M i fun x => f x / C.θ 3 x i ^ κ
def ModularFunctionAlgebraicity : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) k M κ f i, Top.IsVariableOrZero D → HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k → 0 < M → 3 ∣ M → D.IsAutomorphicForm M (k * κ) f →
  ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → ∃ (n : ℕ) (g : Bool → Vec2 D.n ℝ → ℂ), (∀ x ∈ D.X, f x * C.θ 3 x i ^ n = g true x - g false x) ∧
    ∀ b, D.IsAutomorphicForm M (k * (κ + n)) (g b) ∧ ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ),
      (∀ x ∈ D.X, C.θ 3 x i ≠ 0 → P.eval₂ (MvPolynomial.eval (Siegel2.F.embed2 (C.θ 3) i x)) (g b x / C.θ 3 x i ^ (κ + n)) = 0) ∧
      P.derivative.eval₂ (MvPolynomial.eval (Siegel2.F.embed2 (C.θ 3) i y)) (g b y / C.θ 3 y i ^ (κ + n)) ≠ 0
def HeckeCosetFiniteness : Prop := ∀ (D : Datum2) (d M : ℕ), 0 < M → (∃ T : Finset (SquareMatrix D.n ℚ), ∀ α, normProduct.IsBoundedIsogeny D D d α → ∃ β ∈ T, ∃ γ ∈ D.level2 M,
    α = castMap2 γ * β) ∧ ∀ (p j : ℕ) (k : SquareMatrix D.n (HasBoundedProjectiveCoords p)), M.Coprime p → ∃ T : Finset (SquareMatrix D.n ℚ), T.card ≤ p ^ (2 * j * D.n ^ 2) ∧
    ↑T ⊆ diagonalEqualizer D j M k ∧ ∀ α ∈ diagonalEqualizer D j M k, ∃! β, β ∈ T ∧ ∃ γ ∈ D.level2 M, α = castMap2 γ * β
def BlockDiagonalFactorization : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (p : ℕ) [Fact p.Prime] (v : RulePiece p) j a M κ f (k : SquareMatrix D.n (HasBoundedProjectiveCoords p)), logT p M → HeightBounded C v j a →
  CoordDual C v M κ f → (diagonalEqualizer D j M k).Nonempty →
  ∃ (n : ℕ) (Ψ : Vec2 D.n ℝ → ℂ), 0 < n ∧ n ≤ p ^ (2 * j * D.n ^ 2) ∧ CoordDual C v M (n * κ) Ψ ∧ ∀ y ∈ D.X,
    (∀ β ∈ diagonalEqualizer D j M k, budget C v (n * κ) Ψ y ≤ budget C v κ f (normProduct.translateWitt β y) ∧ ∀ m, IsAdaptedPoint D f (normProduct.translateWitt β y) m → IsAdaptedPoint D Ψ y m) ∧
    ∃ β ∈ diagonalEqualizer D j M k, budget C v κ f (normProduct.translateWitt β y) ^ n ≤ p ^ ((a + 1) * κ * n) * budget C v (n * κ) Ψ y
def HeckeFinitenessAssembly : Prop := ThetaCoordinateCompatibility → HeckeCosetFiniteness → DigitBoundsExist

def MatchedBasic (s : TaggedSlotIndex) {m : ℕ} {R A : Type} [CommRing R] [CommRing A] (t : Fin m → R) (B : Fin m → Vec2 s.s.N R)
    (ψ : R →+* PowerSeries A) (Z : Vec2 s.s.N A) : Prop := ∃ Y : SquareMatrix s.s.N (PowerSeries A),
  Y.map PowerSeries.constantCoeff = 1 ∧ isWeightTriangular s.H s.μ (Y * ex s.H fun i => .X * .C (Z i)) ∧
    Y.map PowerSeries.derivativeFun = ad s.H.L _ (∑ j, (ψ (t j)).derivativeFun • fun c => ψ (B j c)) * Y
def PowerSeriesSolutionUniqueness : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (s : TaggedSlotIndex) K N (g : normProduct.GlobalChartModel C s.s K N) (ψ ψ' : g.R →+* PowerSeries ℂ) Z,
  (∀ r, (ψ r).constantCoeff = (ψ' r).constantCoeff) → (∀ a, ψ (g.o a) = ψ' (g.o a)) → MatchedBasic s g.t g.A ψ Z → MatchedBasic s g.t g.A ψ' Z → ψ = ψ'
def PowerSeriesSolutionExistence : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (s : TaggedSlotIndex) K N (g : normProduct.GlobalChartModel C s.s K N) x y E Z w, g.On2 x y E → IsNilpotentFrameCurve s E Z w →
  ∃ ψ : g.R →+* PowerSeries ℂ, (∀ r, (ψ r).constantCoeff = x r) ∧ (∀ a, ψ (g.o a) = .C (x (g.o a))) ∧ MatchedBasic s g.t g.A ψ Z ∧
    ∀ j, IsTaylorSeriesAtZero (fun z => Siegel2.F.embed2 (C.θ 3) g.i (w z) j) (ψ (g.f j))
def PadicSolutionExistence : Prop := ForAllPrimes fun {p} e _ => ∀ (R : Type) [CommRing R] (a : LocalAlgebraicChart e.s.N e.s.m R) (x : R →+* e.w.V) (Z : Vec2 e.s.N e.w.V),
  a.withinBounds p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ MatchedBasic e.toTaggedSlotIndex a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, IsPrimrecBoundedIndex e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      isWeightTriangular e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
def PadicEvaluationProperties : Prop := ∀ p (e : Loc p) (m : ℕ), (∀ τ : Fin m → e.w.V, (∀ i, e.v.ν (τ i).1 < 1) →
    ∃! ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ∀ i, ev (.X i) = τ i) ∧
  (∀ evalHom14 : MvPowerSeries (Fin m) e.W →+* e.w.V, (∀ x, evalHom14 (.C x) = e.ι x) →
    ∃ ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ev.toRingHom.comp (MvPowerSeries.map e.ι) = evalHom14) ∧
  ∀ (G : MvPowerSeries (Fin m) e.w.V) (ev altEval : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V) (A ρ : ℝ) (B : ℕ), 0 < B →
    (p : ℝ)⁻¹ ^ B ≤ ρ → ρ < 1 → (∀ i, e.v.ν (altEval (.X i) - ev (.X i)).1 ≤ ρ) → (∀ evalShift : _ →ₐ[e.w.V] e.w.V,
      (∀ i, e.v.ν (evalShift (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → e.v.ν (evalShift G).1 ≤ p ^ (-A)) → e.v.ν (altEval G).1 ≤ ρ ^ (A / B)

variable [Fact p.Prime] {e : Environment D C p}
def HasLocalFactorNetwork (M : ℕ) (k : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (P : CoordinateFamily e) (y : Vec2 D.n ℝ) (E : EnvironmentMatrix e) : Prop :=
  k ∈ levelCongruenceSet D p 3 ∧ ∃ a ∈ levelCongruenceSet D p M, LatticeModel.Eq P ⟨y, a * k, E⟩
def HasCompatibleGaloisLift (P : CoordinateFamily e) (h : SquareMatrix e.s.N ℂ) : Prop := IsUnit h ∧ ∃ c x, ∃ k : SquareMatrix e.s.N e.w.V, Lie.isAutomorphismMatrix e.H.L k ∧ isWeightTriangular e.H e.μ k ∧
  FieldInequalityAt P c x (h * k.map e.w.V.subtype)
def SlotIndex (P : CoordinateFamily e) (h : SquareMatrix e.s.N ℂ) (Z : Vec2 e.s.N ℂ) (Q : CoordinateFamily e) : Prop := FormAlgebra P Q ∧ productCoeff e.toTaggedSlotIndex (h⁻¹ * Q.E) Z Q.y
variable (e) in
def Condition (B : ℕ) (Z : Vec2 e.s.N ℂ) : Prop := ad e.H.L ℂ Z ^ 3 = 0 ∧ ∀ i, e.v.ν (Z i) ≤ (p : ℝ)⁻¹ ^ B
def GlobalPositivityFromOnePoint : Prop := forAllLargePrimeData fun {D _ p _} e _ => (∀ P : CoordinateFamily e, P.withinBounds → ∃ k y E, ∀ M, HasLocalFactorNetwork M k P y E) ∧
  (∀ M k (P : CoordinateFamily e) y E, logT p M → HasLocalFactorNetwork M k P y E →
    (∀ y' E', HasLocalFactorNetwork M k P y' E' ↔ ∃ γ ∈ D.level2 M, y' = act2 γ y ∧ E' * normProduct.ratMatrixToComplex (castMap2 γ) = E) ∧
    (∀ Q, IntegralChangeOfBasis P Q → Q.withinBounds → ∃ y' E', HasLocalFactorNetwork M k Q y' E') ∧ ∀ j Q k' y' E', SingleStepContraction (p ^ j) P Q → HasLocalFactorNetwork M k' Q y' E' →
      ∃ α ∈ diagonalEqualizer D j M (k' * k⁻¹), y' = normProduct.translateWitt α y ∧ E' * normProduct.ratMatrixToComplex α = E) ∧
  ∀ (P : CoordinateFamily e) h, HasCompatibleGaloisLift P h → (∀ M k y E, HasLocalFactorNetwork M k P y E → productCoeff e.toTaggedSlotIndex (h⁻¹ * E) 0 y) ∧ ∀ Z, Condition e 1 Z →
    (∃ Q, SlotIndex P h Z Q) ∧ ∀ Q, SlotIndex P h Z Q → HasCompatibleGaloisLift Q (h * ex e.H Z) ∧ ∀ Q', SlotIndex P h Z Q' → LatticeModel.Eq Q Q'
def PoincareSeriesConvergence : Prop := forAllLargePrimeData fun {_ C p _} e _ => ∀ M k (P : CoordinateFamily e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), logT p M →
  FieldInequalityAt P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, normProduct.ThetaRatioCoordinates c i f₀ → ∀ κ f, CoordDual C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, IntegralChangeOfBasis P Q →
      FieldInequalityAt Q c (ev.toRingHom.comp F) h' → HasLocalFactorNetwork M k Q y E → normProduct.LocalAlgebraicChart e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def LinearRelationBound : Prop := forAllLargePrimeData fun {_ C p _} e _ => ∀ M k (P : CoordinateFamily e) h y E Z w, logT p M → HasCompatibleGaloisLift P h → HasLocalFactorNetwork M k P y E → Condition e 1 Z →
  IsNilpotentFrameCurve e.toTaggedSlotIndex (h⁻¹ * E) Z w → ∃ i, normProduct.LocalAlgebraicChart e.w C i y ∧ ∀ κ f, CoordDual C e.v M κ f → ∃ S : PowerSeries e.w.V,
    IsTaylorSeriesAtZero (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      SlotIndex P h ((ev .X).1 • Z) Q → HasLocalFactorNetwork M k Q y' E' → normProduct.LocalAlgebraicChart e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def LocalExpansionAssembly : Prop := LatticeModel.AdaptedPolynomialBasis → tubeRelationProperties → frobeniusLiftsExist → FrameRigidityStatement → ThetaCoordinateCompatibility → ModularFunctionAlgebraicity → PowerSeriesSolutionUniqueness → PowerSeriesSolutionExistence → PadicSolutionExistence → PadicEvaluationProperties → GlobalPositivityFromOnePoint → PoincareSeriesConvergence → LinearRelationBound
def PadicDiscPropagation : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ∀ Λ (P : CoordinateFamily e) (Δ : IsUniformizerLike Λ P), (HasCompatibleGaloisLift P (e.C Δ.h) → ∃ ev, Δ.On2 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.On2 ρ U ev g → HasCompatibleGaloisLift U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, Condition e 1 Z → SlotIndex U g Z Q → Z ∈ perm2 e.toTaggedSlotIndex Λ →
    ∃ altEval g', Δ.On2 ρ Q altEval g') ∧ ∀ (B : ℕ) (altEval : _ →+* e.w.V), 0 < B → (∀ x, altEval (.C x) = e.ι x) →
      (∀ i, e.v.ν (altEval (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', ActiveKeysBounded e.H e.μ Λ Z ∧ Condition e B Z ∧ SlotIndex U g Z Q ∧ Δ.On2 ρ Q altEval g')
def PadicValuationDecayBound : Prop := forAllLargePrimeData fun {D C p _} e _ => ∀ M k Λ (P : CoordinateFamily e) (Δ : IsUniformizerLike Λ P) ρ U ev g y E U' altEval g' y' E', logT p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.On2 ρ U ev g → HasLocalFactorNetwork M k U y E → Δ.On2 ρ U' altEval g' → HasLocalFactorNetwork M k U' y' E' →
  (∀ S, LinearGroup.approxClosure D M S → ControlAssignment e.toTaggedSlotIndex Λ (g⁻¹ * E) S → ControlAssignment e.toTaggedSlotIndex Λ (g'⁻¹ * E') S) ∧ ∀ κ f, CoordDual C e.v M κ f →
    (∀ m, IsAdaptedPoint D f y m → budget C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, ActiveKeysBounded e.H e.μ Λ Z → Condition e B Z →
      SlotIndex U g Z Q → HasLocalFactorNetwork M k Q x F → budget C e.v κ f x ≤ p ^ (-A)) → budget C e.v κ f y' ≤ ρ ^ (A / B)
def ValuationDecayAssembly : Prop := LatticeModel.AdaptedPolynomialBasis → FrameRigidityStatement → ThetaCoordinateCompatibility → PadicEvaluationProperties → GlobalPositivityFromOnePoint → PoincareSeriesConvergence → LinearRelationBound → PadicDiscPropagation → PadicValuationDecayBound
def HeckeCompatibilityOfPoints : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : CoordinateFamily e) h h' y E y' E' d α Z x F x' F', logT p M → HasCompatibleGaloisLift U h → HasCompatibleGaloisLift U' h' →
  HasLocalFactorNetwork M k U y E → HasLocalFactorNetwork M k' U' y' E' → normProduct.IsBoundedIsogeny D D d α → y' = normProduct.translateWitt α y → E' * normProduct.ratMatrixToComplex α = E → Condition e 2 Z → Condition e 2 ((h'⁻¹ * h) *ᵥ Z) →
  SlotIndex U h Z Q → SlotIndex U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → HasLocalFactorNetwork M k Q x F → HasLocalFactorNetwork M k' Q' x' F' →
    ∃ γ ∈ D.level2 M, ∃ γ' ∈ D.level2 M, x' = act2 γ' (normProduct.translateWitt α (act2 γ x))
def HeckeCompatibilityAssembly : Prop := FrameRigidityStatement → ThetaCoordinateCompatibility → PadicEvaluationProperties → GlobalPositivityFromOnePoint → LinearRelationBound → HeckeCompatibilityOfPoints
def HeckeOrbitValuationBound : Prop := forAllLargePrimeData fun {D C p _} e c => ∀ M k k' Λ (P P' : CoordinateFamily e) (Δ : IsUniformizerLike Λ P) (Δ' : IsUniformizerLike Λ P') (r j a : ℕ) A U U' A' hAdm4 hDisc5 embeddings
  hAOn g₁ g₂ g₃ g₄ y E y' E', logT p M → 0 < r → HeightBounded C e.v j a → Δ.On2 (p ^ (-1 / r : ℝ)) A hAdm4 g₁ → Δ.On2 (p ^ (-1 / r : ℝ)) U hDisc5 g₂ →
  Δ'.On2 (p ^ (-1 / r : ℝ)) U' embeddings g₃ → Δ'.On2 (p ^ (-1 / r : ℝ)) A' hAOn g₄ → SingleStepContraction (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → HasLocalFactorNetwork M k A y E → HasLocalFactorNetwork M k' A' y' E' → ∀ κ f m, CoordDual C e.v M κ f → IsAdaptedPoint D f y m →
    ∃ β ∈ diagonalEqualizer D j M (k * k'⁻¹), budget C e.v κ f (normProduct.translateWitt β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def HeckeValuationAssembly : Prop := LatticeModel.AdaptedPolynomialBasis → FrameRigidityStatement → BlockDiagonalFactorization → GlobalPositivityFromOnePoint → PadicDiscPropagation → PadicValuationDecayBound → HeckeCompatibilityOfPoints → HeckeOrbitValuationBound
def PadicApproximationOfOrbits : Prop := ∀ (D : Datum2) (p : ℕ) [Fact p.Prime] U t y j z, ∀ k ∈ levelCongruenceSet D p 3, 3 < p → GeneralPosition2 D U t y →
  (∀ M, logT p M → ∃ x ∈ D.subspaceSlice U y, ∃ β ∈ diagonalEqualizer D j M k, z = normProduct.translateWitt β x) →
  ∃ x ∈ D.subspaceSlice U y, ∃ (w : ℕ → IntGL D.n), ∃ β₀ ∈ diagonalEqualizer D j 3 k, z = normProduct.translateWitt β₀ x ∧ HasTaggedMatrixLimit (fun M => (w M).1) (k⁻¹ * auxWidth p β₀) ∧
    ∀ M, logT p M → (w M ∈ D.level2 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, queryKey (w M).1 *ᵥ a ∈ U) ∧
      ∃ β ∈ diagonalEqualizer D j M k, z = normProduct.translateWitt β (act2 (w M) x)
def MainPadicAssembly : Prop := LatticeModel.AdaptedPolynomialBasis → OrderDiscriminantBound → tubeRelationProperties → FrameRigidityStatement → EquivariantFiberLiftExists → GroupTranslatesControlled → ChartFillsSpecialLocus → BlockDiagonalFactorization → GlobalPositivityFromOnePoint → PadicDiscPropagation → PadicValuationDecayBound → HeckeOrbitValuationBound → PadicApproximationOfOrbits → EigenDecomposition

end PureShimura2.TangentSymplecticCorrespondence
