/- Reading edition
Defines geometric realizations of marked curve atlases and formulates conditions for
connectedness, nodal differentials, étale markings, ample presentations and specialization
to prescribed curves.
-/

import P.Arithmetic.S.SemistableReductionStatementPackage
import P.Curves.P.PresentedFamilyHeights
import P.Curves.M.MainResultAssembly

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing Polynomial IntermediateField Module TensorProduct CategoryTheory AlgebraicGeometry SmoothCurveData
open scoped Classical Polynomial.Bivariate

structure ProperIntegralModel (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  b : X ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper b]
  ι : X.functionField →+* F

attribute [instance] ProperIntegralModel.integral ProperIntegralModel.proper

namespace ProperIntegralModel
variable {F : Type} [Field F] (M : ProperIntegralModel F)

def CoordPolynomial (y : M.X) : Subring F := (localRing2 y).map M.ι

def IsAffineChart (U : M.X.Opens) (A : Subring F) : Prop := IsAffineOpen U ∧ genericPoint M.X ∈ U ∧
  M.ι '' regularFunctions U = A ∧ ∀ y, y ∈ U ↔ A ≤ M.CoordPolynomial y

end ProperIntegralModel

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

structure ProperAtlasModel {Q : Fin m → Place2 K L} {d : Derivation K L L} {k : ℕ} (A : FiniteChartCover Q d k) : Type 1 where
  X : ProperIntegralModel L
  T : ProperIntegralModel K
  π : X.X ⟶ T.X
  [proper : IsProper π]
  V : Fin A.n → T.X.Opens
  U : Fin A.n → Bool → X.X.Opens
  chart2 : ∀ j ∈ A.J, T.IsAffineChart (V j) (wittForm A.ρ j) ∧ (∀ b, X.IsAffineChart (U j b) ((A.Δ j).ring (wittForm A.ρ j) b)) ∧
    π ⁻¹ᵁ V j = U j false ⊔ U j true
  cover : ∀ t, ∃ j ∈ A.J, t ∈ V j
  compat : ∀ (y : X.X) (a : T.X.presheaf.stalk (π y)),
    X.ι (algebraMap _ _ (π.stalkMap y a)) = algebraMap K L (T.ι (algebraMap _ _ a))
  chartCover : ∀ y, ∃ j ∈ A.J, ∃ b, ∃ c ∈ (A.Δ j).toImportedCharts b, ∃ O, y ∈ O ∧ O ≤ U j b ∧ X.IsAffineChart O (c.ring (wittForm A.ρ j))

def ProperAtlasModel.IsChartCompatible {Q : Fin m → Place2 K L} {d : Derivation K L L} {k : ℕ} {A : FiniteChartCover Q d k} (S : ProperAtlasModel A) (l : L)
    (g : S.X.X → S.X.X.functionField) (w : GaussianRayAgreement K L m → L) : Prop := ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).toImportedCharts b, ∀ y,
  c.ring (wittForm A.ρ j) ≤ S.X.CoordPolynomial y → IsSubringUnit (S.X.CoordPolynomial y) (l * S.X.ι (g y) / w c)

structure RelativeHeightBounds (Δ : ChartFamily K L m) (R : Subring K) (Q : Fin m → Place2 K L) (E : Type) {M : Type} [Field E] [Field M]
    [Algebra E M] (P : Set (ValuationSubring M)) : Type where
  ψ : R →+* E
  χ : ∀ b, Δ.ring R b →+* M
  x : M
  tr : Transcendental E x
  const : ∀ b a, χ b (algebraMap R _ a) = algebraMap E M (ψ a)
  overlap : ∀ (y : Δ.ring R false) (y' : Δ.ring R true) (n : ℕ), y.1 = y'.1 * Δ.f ^ n → χ false y = χ true y' * x ^ n
  range : ∀ b, gen (⊤ : Subring E) (Set.range (χ b)) = hScaleBound10 (⊤ : Subring E) (if b then x⁻¹ else x)
  inj : ∀ b, letI := ψ.toAlgebra; ∀ Λ : E ⊗[R] Δ.ring R b →+* M, (∀ a y, Λ (a ⊗ₜ y) = algebraMap E M a * χ b y) →
    Function.Injective Λ
  marks : ∀ b, ∀ c ∈ Δ.toImportedCharts b, ∀ (h a : Δ.ring R b) (O : ValuationSubring M), h.1 = c.val c.h → a.1 = c.residualTerm Q →
    Over E O → (if b then x⁻¹ else x) ∈ O → O.valuation (χ b h) = 1 → (O.valuation (χ b a) < 1 ↔ O ∈ P)

structure PointedAtlas (m : ℕ) : Type 1 where
  K : Type
  L : Type
  [small : Field K]
  [closed : IsAlgClosed K]
  [zero : CharZero K]
  [exists_section_attaining_component_bound : Field L]
  [algebra : Algebra K L]
  [fn : hasGraphSizeBound K L]
  Q : Fin m → Place2 K L
  d : Derivation K L L
  ne : d ≠ 0
  A : FiniteChartCover Q d 16
  j : Fin A.n
  mem : j ∈ A.J

attribute [instance] ProperAtlasModel.proper PointedAtlas.small PointedAtlas.closed PointedAtlas.zero PointedAtlas.exists_section_attaining_component_bound PointedAtlas.algebra PointedAtlas.fn

def PointedAtlas.HasRelativeHeightBounds (σ : PointedAtlas m) (E : Type) {M : Type} [Field E] [Field M] [Algebra E M] (P : Set (ValuationSubring M)) :
    Prop := Nonempty (RelativeHeightBounds (σ.A.Δ σ.j) (wittForm σ.A.ρ σ.j) σ.Q E P)

structure BoundedMarkedPlanePresentation (N : ℕ) (P : Fin m → Place2 K L) (x y : L) (G : K[X][Y]) (a b : Fin m → K) : Prop where
  tr : Transcendental K x
  monic : G.Monic
  degree : G.natDegree = finrank K⟮x⟯ L
  le : G.natDegree ≤ N ∧ ∀ i, (G.coeff i).natDegree ≤ N
  root : aevalAeval x y G = 0
  top : K⟮x, y⟯ = ⊤
  point : ∀ j (P' : Place2 K L), P' = P j ↔ P'.1 (x - algebraMap K L (a j)) < 1 ∧ P'.1 (y - algebraMap K L (b j)) < 1

def ForAllAtlasSpaces (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → Place2 K L} {d : Derivation K L L}
    {k : ℕ} {A : FiniteChartCover Q d k}, ProperAtlasModel A → Prop) : Prop := ForallCurveFields fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → Place2 K L)
  (d : Derivation K L L) (k : ℕ) (A : FiniteChartCover Q d k) (S : ProperAtlasModel A), d ≠ 0 → 0 < k → P S

def VarietyChartAndMorphismExistence : Prop := ∀ (F : Type) [Field F] [CharZero F], (∀ (ι : Type) [Fintype ι] (ρ : ι → F), ρ ≠ 0 →
  ∃ (M : ProperIntegralModel F) (U : ι → M.X.Opens), (∀ j, ρ j ≠ 0 → M.IsAffineChart (U j) (wittForm ρ j)) ∧ ∀ y, ∃ W : ValuationSubring F,
    M.CoordPolynomial y ≤ W.toSubring ∧ ∀ j, ρ j ≠ 0 → wittForm ρ j ≤ W.toSubring → y ∈ U j) ∧ ∀ M : ProperIntegralModel F,
  (∀ U A, M.IsAffineChart U A → ∀ h ∈ A, h ≠ 0 → ∃ O ≤ U, M.IsAffineChart O (Subring.closure (insert h⁻¹ A))) ∧
    ∀ (F' : Type) [Field F'] (i : F →+* F') (M' : ProperIntegralModel F'), (∀ y, ∃ U A, M.IsAffineChart U A ∧ A.map i ≤ M'.CoordPolynomial y) →
      ∃ π : M'.X ⟶ M.X, IsProper π ∧ ∀ (y : M'.X) (a : M.X.presheaf.stalk (π y)),
        M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))

def AtlasSpaceExistence : Prop := ForallCurveFields fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → Place2 K L) (d : Derivation K L L) (k : ℕ)
  (A : FiniteChartCover Q d k), Nonempty (ProperAtlasModel A)

def AtlasGeometricConnectedness : Prop := ForAllAtlasSpaces fun S => GeometricallyConnected S.π

def NodalChartMarkedIdealCriterion : Prop := ForallCurveFields fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → Place2 K L) (R : Subring K) (c : GaussianRayAgreement K L m),
  c.Good R Q → (∃ δ : Derivation R (c.ring R) (c.ring R), IsDualising2 δ ∧ IsNodal2 δ ∧ ∀ y : c.ring R, y.1 = c.φ →
    IsSubringUnit (c.ring R) ((δ y).1 / c.val (derivative c.G))) ∧ ∃ a : c.ring R, a.1 = c.residualTerm Q ∧ a ≠ 0 ∧
      Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
        ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1

def NodalDifferentialExistence : Prop := ForAllAtlasSpaces fun {_ L} _ _ _ {_ _ d _ _} S => ∃ (θ : Ω[S.X.X.functionField⁄Base S.π])
  (c : S.X.X → S.X.X.functionField) (l : L), θ ≠ 0 ∧
  (∀ y, ∃ U e, y ∈ U ∧ IsNodalChart2 S.π U (e • θ) ∧ ∀ z ∈ U, IsUnitAt2 z (e / c z)) ∧
    S.IsChartCompatible l c fun c => d c.φ / c.val (derivative c.G)

def EtaleMarkingExistence : Prop := ForAllAtlasSpaces fun {_ _} _ _ _ {_ Q _ _ _} S => ∃ (Z : Scheme.{0}) (z : Z ⟶ S.X.X)
  (f : S.X.X → S.X.X.functionField), IsClosedImmersion z ∧ Etale (z ≫ S.π) ∧ (∀ y, ∃ (U : S.X.X.affineOpens)
    (h : genericPoint S.X.X ∈ U.1) (a : Γ(S.X.X, U.1)), y ∈ U.1 ∧ z.ker.ideal U = Ideal.span {a} ∧
      ∀ w ∈ U.1, IsUnitAt2 w ((S.X.X.presheaf.germ U.1 _ h a : S.X.X.functionField) / f w)) ∧
    S.IsChartCompatible 1 f (fun c => c.residualTerm Q) ∧ ∀ y, y ∈ Set.range z ↔ ¬ IsUnitAt2 y (f y)

def LogAmplePresentation : Prop := ForAllAtlasSpaces fun {_ L} _ _ _ {_ Q d k _} S => ∀ (l : L) g, S.IsChartCompatible l g (fun c => c.chartRatio Q d) →
  IsAmple2 S.π g ∧ ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), IsPresentation2 g s r k

def MarkedCurveFiberRealization : Prop := ForAllAtlasSpaces fun {_ _} _ _ _ {_ Q _ _ A} S => ∀ j ∈ A.J, ∀ (E : Type) [Field E] [CharZero E]
  (C : SmoothCurveData E) (P : Set (ValuationSubring C.field)) f, RelativeHeightBounds (A.Δ j) (wittForm A.ρ j) Q E P →
  S.IsChartCompatible 1 f (fun c => c.residualTerm Q) → ∃ (t : Spec (.of E) ⟶ S.T.X) (i : C.X ⟶ S.X.X), IsPullback i C.hom S.π t ∧
    ∀ p : C.X, ¬ IsUnitAt2 (i p) (f (i p)) ↔ ∃ O ∈ P, O.toSubring = localRing2 p

def UniformBoundedPlanePresentation : Prop := ∀ g m : ℕ, ∃ N, ForallCurveFields fun K L _ _ _ => ∀ P : Fin m → Place2 K L, genus2 K L = g → Function.Injective P →
  ∃ x y G a b, BoundedMarkedPlanePresentation N P x y G a b

def ValuationSpecializationProperties : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → Place2 K L) d k (Δ : ChartFamily K L m) (R : Subring K),
  d ≠ 0 → Δ.Good R Q d k → (∀ b, ∀ c ∈ Δ.toImportedCharts b, c.PartialDerivativesGenerateUnitIdeal ⊤) ∧ (R ≤ W.toSubring →
    (∀ b, ∀ c ∈ Δ.toImportedCharts b, c.PartialDerivativesGenerateUnitIdeal R) → ∀ V, residualTranscendenceLocus W Δ.f = {V} → Nonempty (RelativeHeightBounds Δ R Q (ResidueField W)
      {O | ∃ j P, O = P.1.valuationSubring ∧ GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ Δ.f = localizedCoordinateSubring W Δ.f (compositeValuationSubring W (Q j))}))

def PlaneModelResidueRealization : Prop := ForallRationalValuation fun {K} L _ _ _ W => ∀ (k M : Type) [Field k] [IsAlgClosed k] [Field M] [Algebra k M] [hasGraphSizeBound k M]
  (ψ : W →+* k) (x y : L) (G : W[X][Y]) (x' y' : M), Function.Surjective ψ → Transcendental K x → G.Monic →
  K⟮x, y⟯ = ⊤ → aevalAeval x y (G.map (mapRingHom W.subtype)) = 0 → Transcendental k x' → k⟮x', y'⟯ = ⊤ →
  G.natDegree = finrank k⟮x'⟯ M → aevalAeval x' y' (G.map (mapRingHom ψ)) = 0 → genus2 k M ≤ genus2 K L ∧
    ∃ (V : ResidualTranscendentalValuation L W) (e : ResidueField W ≃+* k) (e' : V.residueField4 ≃+* M), residualTranscendenceLocus W x = {V} ∧ y ∈ V.V ∧ e' (V.reduce2 x) = x' ∧
      e' (V.reduce2 y) = y' ∧ (∀ a, e (residue W a) = ψ a) ∧ (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧
      G.natDegree = finrank K⟮x⟯ L

def ModelValuationProperties : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (σ : Fin N → PointedAtlas m), ∀ (M : Type) [Field M]
  [Algebra (AlgebraicClosure ℚ) M] [hasGraphSizeBound (AlgebraicClosure ℚ) M] (P : Fin m → Place2 (AlgebraicClosure ℚ) M),
  genus2 (AlgebraicClosure ℚ) M = g → Function.Injective P →
    ∃ i, (σ i).HasRelativeHeightBounds (AlgebraicClosure ℚ) (Set.range fun j => (P j).1.valuationSubring)

def SplitPairRelativeHeightBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (m : ℕ), P.degree3 = m → ∃ (M : Type)
  (_ : Field M) (_ : Algebra (AlgebraicClosure ℚ) M) (_ : hasGraphSizeBound (AlgebraicClosure ℚ) M)
  (y : Fin m → Place2 (AlgebraicClosure ℚ) M), genus2 (AlgebraicClosure ℚ) M = P.C.genus2 ∧ Function.Injective y ∧
  ∀ σ : PointedAtlas m, σ.HasRelativeHeightBounds (AlgebraicClosure ℚ) (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra F E) (τ : P.Split2 E m),
      σ.HasRelativeHeightBounds E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing2 (τ.y j).centre2}

end ArithmeticCore.Pipeline
