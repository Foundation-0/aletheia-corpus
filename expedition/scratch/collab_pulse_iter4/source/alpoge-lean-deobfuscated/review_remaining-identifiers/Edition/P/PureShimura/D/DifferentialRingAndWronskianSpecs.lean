/- Reading edition
Defines pointed differential rings, jet evaluations, weighted-homogeneous polynomials, and
twisted Wronskians, then formulates the modular hypotheses and top-level assembly
specifications for special-point stabilizer descent.
-/

import P.PureShimura.S.SmallPrimeLevelGaloisStructures
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.W.WronskianJacobianDeterminants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule
open Matrix Complex MvPolynomial PureShimura2.Datum2 PureShimura2.H
open Siegel2.FrobeniusProjectiveFiltration (IsBoundedMonic intPolyEval)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix)
open PureShimura2.N (SizeAtMost2)
open PureShimura2.LinearGroup (chartJetDet IsKilledByAd)

structure PointedDifferentialAlgebra (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) where
  d : Fin N → Derivation ℂ A A
  ev : A →ₐ[ℂ] ℂ
namespace PointedDifferentialAlgebra
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : PointedDifferentialAlgebra A N)
def jets : List (Fin N) → A → ℂ
  | [], f => R.ev f
  | a :: w, f => jets w (R.d a f)
def towerCombinationSystem {ι : Type} (G : ι → A) (M : ℕ) : Set ℂ := {z | ∃ t w, w.length ≤ M ∧ z = R.jets w (G t)}
def Flat (M : ℕ) (f : A) : Prop := ∀ w, w.length ≤ M → R.jets w f = 0
def cVar (f : Fin (N + 1) → A) : Matrix (Fin (N + 1)) (Fin (N + 1)) A := of fun i => Fin.cons (f i) fun p => R.d p (f i)
def Loc : Prop := ∀ a, R.ev a ≠ 0 → IsUnit a
def Sub (ψ : A →ₐ[ℂ] A) (T : SquareMatrix N ℂ) : Prop := ∀ x, R.ev (ψ x) = R.ev x ∧ ∀ a, R.d a (ψ x) = ∑ b, T b a • ψ (R.d b x)
end PointedDifferentialAlgebra
def ForAllDifferentialAlgebras (P : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ), PointedDifferentialAlgebra A N → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) (R : PointedDifferentialAlgebra A N), P A N R
abbrev flagWeightsSatisfy (z : ℂ) : Prop := IsAlgebraic ℚ z
def isWeightedHomogeneous {σ S : Type} [CommRing S] (j : ℕ) (p : Polynomial (MvPolynomial σ S)) : Prop :=
  ∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e))

def DifferentialJetSizeBound : Prop := ForAllDifferentialAlgebras fun A _ _ N R => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → A) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ), (∀ ν, flagWeightsSatisfy (P.coeff ν) ∧ ∀ t r, flagWeightsSatisfy ((Q t r).coeff ν)) → flagWeightsSatisfy l →
  (∀ a, flagWeightsSatisfy (Λ a) ∧ ∀ r, flagWeightsSatisfy (R.jets [a] (G (b r)))) → (∀ t, flagWeightsSatisfy (R.ev (G t))) → R.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * R.d a (G t) = ∑ r, aeval G (Q t r) * R.d a (G (b r))) →
  (∀ w r, R.jets w (G (b' r)) = l * (w.map Λ).prod * R.jets w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : SquareMatrix n ℂ) - of fun r s => R.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  ∃ (K : ComplexSubfield) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, SizeAtMost2 K (R.towerCombinationSystem G M) (2 ^ (M + 2) ^ c)
def HomogeneousZeroEstimate : Prop := ForAllDifferentialAlgebras fun A _ _ N R => IsDomain A → R.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → A) (I : Fin (N + 1) → κ),
  R.ev (R.cVar (φ ∘ I)).det ≠ 0 → (∀ a, ∃ (e : ℕ) (P : MvPolynomial (Option (Fin (N + 1))) ℂ), P ≠ 0 ∧ P.IsHomogeneous e ∧
    aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  ∃ c : ℕ, ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → R.Flat (c * e) (aeval φ P) → aeval φ P = 0
def HeightBoundedSubspaces : Prop := ∀ (K : ComplexSubfield) (r : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ, ForAllDifferentialAlgebras fun A _ _ _ R => ∀ (ι : Type) (t : Fin r → A) (f : ι → A)
  (j d M H : ℕ) (p : Polynomial (MvPolynomial (Fin r) ℂ)), SizeAtMost2 K (R.towerCombinationSystem t M ∪ R.towerCombinationSystem f M) (2 ^ H) → p.Monic → p.natDegree ≤ d →
  isWeightedHomogeneous j p → (∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) → ∃ (n : ℕ) (p' : Polynomial (MvPolynomial (Fin r) ℤ)), 0 < n ∧
    IsBoundedMonic p' ((M + H + j + d + 2) ^ c) ∧ p'.natDegree ≤ c * d ∧ isWeightedHomogeneous j p' ∧
    ∀ a, R.Flat M (p'.eval₂ (eval₂Hom (Int.castRingHom A) t) (n * f a))
def WronskianJetSizeBound : Prop := ∀ (K : ComplexSubfield) (N k : ℕ), ∃ c : ℕ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (R : PointedDifferentialAlgebra A N) (κ ι : Type) (φ : κ → A)
  (ψ : ι → A →ₐ[ℂ] A) (T : ι → SquareMatrix N ℂ) (z : ℂ) (M H : ℕ), (∀ g, R.Sub (ψ g) (T g)) →
  SizeAtMost2 K (R.towerCombinationSystem φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}) (2 ^ H) →
  SizeAtMost2 K (R.towerCombinationSystem φ M ∪ R.towerCombinationSystem (fun p : ι × (Fin (N + 1) → κ) × Fin (N + 1) × κ => z •
    ((R.cVar (Function.update (φ ∘ p.2.1) p.2.2.1 ((T p.1).det ^ k • ψ p.1 (φ p.2.2.2)))).det * (R.cVar (φ ∘ p.2.1)).det ^ (k - 1))) M)
      (2 ^ (M + H + 2) ^ c)
def SimultaneousDiagonalization : Prop := ∀ (N : ℕ) (J W : SquareMatrix (N + 1) ℂ) (T : SquareMatrix N ℂ), (∀ i j, flagWeightsSatisfy (J i j)) → (∀ i, flagWeightsSatisfy (W i 0)) → W.det ≠ 0 →
  J * W = W * matrixBlock 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : SquareMatrix N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, flagWeightsSatisfy (Λ a)) ∧ ∀ i j, flagWeightsSatisfy ((W * matrixBlock 1 0 P) i j)

abbrev ratMatrixToComplex {n : ℕ} (α : SquareMatrix n ℚ) : SquareMatrix n ℂ := α.map Rat.cast
def DomainSizeBound (D : Datum2) (q : ℕ) (α : SquareMatrix D.n ℚ) : Prop := HasBoundedDenominator D q α ∧ HasBoundedDenominator D q α⁻¹ ∧ ∀ a, (∀ x ∈ D.X, IsKilledByAd D x a) → α *ᵥ a = a
def scaledIntegralityTransitivity : Prop := ∀ (D : Datum2) y, D.IsSpecialPoint y → (∀ i j, flagWeightsSatisfy (D.bracket2 y i j)) ∧ ∀ N₀ : ℕ, 0 < N₀ → ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, DomainSizeBound D q g ∧ modularAction D g y = y ∧ ∀ i j,
      O.valuation ((ratMatrixToComplex g * (D.bracket2 y).map σ : SquareMatrix D.n ℂ) i j) < 1 ∧ ((1 - (D.bracket2 y).map σ) * ratMatrixToComplex g⁻¹ : SquareMatrix D.n ℂ) i j ∈ O
def SpecialPointExpandingStabilizer : Prop := ∀ (D : Datum2) y, D.IsSpecialPoint y → ∃ g, D.EquivariantBasisChanges D g ∧ modularAction D g y = y ∧ ⨆ μ, Module.End.eigenspace (ratMatrixToComplex g).mulVecLin μ = ⊤ ∧
  ∃ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 < γ ∧ ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → ratMatrixToComplex g *ᵥ v = μ • v → O.valuation μ = γ

def FiniteCosetRepresentatives : Prop := ∀ (D : Datum2) (q : ℕ), 0 < q → ∃ T : Finset (SquareMatrix D.n ℚ), T.card ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧ (∀ t ∈ T, DomainSizeBound D q t) ∧
  ∀ α, DomainSizeBound D q α → (∃ t ∈ T, ∃ δ ∈ D.level2 3, α = castMap2 δ * t) ∧ ∀ γ ∈ D.level2 3, DomainSizeBound D q (α * castMap2 γ)
def BoundedLocalDataPrimes : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ x x' u y y' v α β q, C.GaloisCompatibleData σ x x' u → C.GaloisCompatibleData σ y y' v → IsRationallyIntertwined u v α β → D.EquivariantBasisChanges D β →
  DomainSizeBound D q α → DomainSizeBound D q β
variable {D : Datum2}
structure BoxInputIndex (C : D.ThetaFamilyData) (ζ : ℂ) (l q j Y : ℕ) (𝒜 : Set (SquareMatrix D.n ℚ)) {m : ℕ} (b : SquareMatrix D.n ℚ → Fin m → Vec2 D.n ℝ → ℂ) : Prop where
  coordWeight : 0 < q ∧ l ∣ q ∧ (3 * q ^ 3) ^ D.n ^ 2 ≤ Y
  den : ∀ α ∈ 𝒜, DomainSizeBound D q α ∧ ∀ a, b α a ∈ D.polynomialGrowthFunctions
  sigma_equivariant : ∀ α ∈ 𝒜, ∀ γ ∈ D.level2 3, α * castMap2 γ ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b (castMap2 γ * α) a x = b α a x ∧
    ∀ i, b α a (act2 γ x) * C.θ 3 x i ^ j = b (α * castMap2 γ) a x * C.θ 3 (act2 γ x) i ^ j
  is_galois_of_algebraic_alg_closed : ∀ σ x x' u, σ ζ = ζ → C.GaloisCompatibleData σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ y y' v, C.GaloisCompatibleData σ y y' v ∧ IsRationallyIntertwined u v α β) ∧
    ∀ i a, σ (b α a x / C.θ 3 x i ^ j) = b β a x' / C.θ 3 x' i ^ j
  small : ∃ p, IsBoundedMonic p Y ∧ ∀ α ∈ 𝒜, ∀ i, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (intPolyEval (Siegel2.F.embed2 (C.θ 3) i x)) (b α a x / C.θ 3 x i ^ j) = 0
  sep : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b α a x = b β a x) → ∃ δ ∈ D.level2 3, β = castMap2 δ * α
  core : ∀ w : SquareMatrix D.n ℤ, IsCoprime w.det q → (∀ a, sameValueAt q (w * ad D.L ℤ a) (ad D.L ℤ (w *ᵥ a) * w)) →
    (∀ a, (∀ x ∈ D.X, IsKilledByAd D x (matrixCentralizer a)) → ∀ i, (q : ℤ) ∣ (w *ᵥ a - a) i) → (∀ α ∈ 𝒜, ∃ s, α * countable4 w = countable4 s * α) → sameValueAt l w 1
def WitnessOfCongruenceData : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) ζ l q j Y 𝒜 m (b : _ → Fin m → _), BoxInputIndex C ζ l q j Y 𝒜 b → Nonempty (BoxOutputIndex C ζ m l Y)

def exists_lattice_matrix_factorization (α : SquareMatrix D.n ℚ) (k : ℕ) (f : Vec2 D.n ℝ → ℂ) (x : Vec2 D.n ℝ) : ℂ := f (modularAction D α x) / D.idx5 (ratMatrixToComplex α) x ^ k
def ExistsLocalDifferentialModel : Prop := ∀ (D : Datum2) (c : ThetaCoordinateChange D), ∀ y ∈ D.X, ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : PointedDifferentialAlgebra A c.N) (τ : relMatrix D →ₐ[ℂ] A)
  (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ) (G : Matrix (Fin c.N) (Fin D.n) ℂ), IsDomain A ∧ R.Loc ∧ G * B = 1 ∧ B * G = D.pm y ∧
  R.ev e ≠ 0 ∧ (∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)) ∧
  (∀ k (f : Fin (c.N + 1) → relMatrix D) (w : relMatrix D), w.1 = chartJetDet c (fun i => (f i).1) →
    e ^ ((c.N + 1) * k + 1) * τ w = (R.cVar fun i => e ^ k * τ (f i)).det) ∧
  ∀ g, D.EquivariantBasisChanges D g → modularAction D g y = y → ∃ ψ, R.Sub ψ (G * ratMatrixToComplex g * B) ∧
    ∀ k (f f' : relMatrix D), f'.1 = exists_lattice_matrix_factorization g k f.1 → e ^ k * τ f' = (G * ratMatrixToComplex g * B).det ^ k • ψ (e ^ k * τ f)
def AuxiliaryPolynomialExistence4 : Prop := ∀ (D : Datum2) (M k j : ℕ) (κ : Type) (θ : Vec2 D.n ℝ → κ → ℂ) (S : Finset (D.X → ℂ)), HasLocalProductExpansion.LaurentPoly D M θ k →
  (∀ f ∈ S, ∃ F ∈ D.polynomialGrowthFunctions, f = D.X.restrict F ∧ ∀ γ ∈ D.level2 M, D.X.restrict (EntrywiseAnalyticAt.certificateBoxes D γ (k * j) F) ∈ S) →
  ∃ p : Polynomial (MvPolynomial κ ℂ), p.Monic ∧ p.natDegree = S.card ∧ isWeightedHomogeneous j p ∧
    ∀ (x : D.X) (Y : ℂ), p.eval₂ (eval (θ x)) Y = ∏ f ∈ S, (Y - f x)
section
variable (C : D.ThetaFamilyData) (c : ThetaCoordinateChange D) (k : ℕ)
abbrev LayeredIndex := (Fin (c.N + 1) → Fin (C.r 3)) × Fin (c.N + 1) × Fin (C.r 3)
def exceptionRateNNReal (i : Fin (C.r 3)) (x : Vec2 D.n ℝ) : ℂ := C.θ 3 x i
def wronskianProductTerm (α : SquareMatrix D.n ℚ) (a : LayeredIndex C c) (x : Vec2 D.n ℝ) : ℂ :=
  chartJetDet c (Function.update (exceptionRateNNReal C ∘ a.1) a.2.1 (exists_lattice_matrix_factorization α k (exceptionRateNNReal C a.2.2))) x * chartJetDet c (exceptionRateNNReal C ∘ a.1) x ^ (k - 1)
def ConjugationCompatible (ζ z : ℂ) : Prop := zFamily C ζ ∧ z ≠ 0 ∧ ∀ σ u α β M, σ ζ = ζ → D.EquivariantBasisChanges D α → D.EquivariantBasisChanges D β → 0 < M →
  (∀ x x', C.IsConjugateAtLevel σ u M x x' → ∃ v, C.GaloisCompatibleData σ (modularAction D α x) (modularAction D β x') v) → ∀ x x', C.IsConjugateAtLevel σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧
    (∀ i, exceptionRateNNReal C i x' = s * σ (exceptionRateNNReal C i x) ∧ exists_lattice_matrix_factorization β k (exceptionRateNNReal C i) x' = s * σ (exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) x)) ∧
    ∀ a, z * wronskianProductTerm C c k β a x' = s ^ ((c.N + 1) * k + 1) * σ (z * wronskianProductTerm C c k α a x)
end
def ForallLevelThreeData (P : ∀ (D : Datum2) (_ : D.ThetaFamilyData) (_ : ThetaCoordinateChange D), ℕ → Prop) : Prop := ∀ D C c k, HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k → P D C c k
def ExistsWronskianGaloisScalar : Prop := ForallLevelThreeData fun _ C c k => ∃ ζ z, ConjugationCompatible C c k ζ z
def TwistedWronskianAutomorphy : Prop := ForallLevelThreeData fun D C c k => ∀ α, D.EquivariantBasisChanges D α → ∀ a, wronskianProductTerm C c k α a ∈ D.polynomialGrowthFunctions ∧ ∀ γ ∈ D.level2 3, ∀ x ∈ D.X,
  wronskianProductTerm C c k (castMap2 γ * α) a x = wronskianProductTerm C c k α a x ∧ wronskianProductTerm C c k (α * castMap2 γ) a x = EntrywiseAnalyticAt.certificateBoxes D γ (k * ((c.N + 1) * k + 1)) (wronskianProductTerm C c k α a) x
def TorsionReductionRigidity : Prop := ForallLevelThreeData fun D C c k => ∀ q α β, DomainSizeBound D q α → DomainSizeBound D q β → ∀ x ∈ D.X, (∀ a, wronskianProductTerm C c k α a x = wronskianProductTerm C c k β a x) →
  ∃ δ ∈ D.level2 3, β = castMap2 δ * α
def auxiliaryConstruction : Prop := ForallLevelThreeData fun D C c k => ∀ ζ z y, ConjugationCompatible C c k ζ z → D.IsSpecialPoint y → ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : PointedDifferentialAlgebra A c.N)
  (τ : relMatrix D →ₐ[ℂ] A) (e : A) (K : ComplexSubfield) (c₀ : ℕ) (t : Fin (C.r 3) → relMatrix D), IsDomain A ∧ R.Loc ∧ e ≠ 0 ∧ FiniteDimensional ℚ K ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = exceptionRateNNReal C i) ∧ (∃ I, R.ev (R.cVar ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → SizeAtMost2 K (R.towerCombinationSystem (fun i => e * τ (t i)) M ∪ R.towerCombinationSystem (fun f : {f : relMatrix D // ∃ g a, HasBoundedDenominator D q g ∧ modularAction D g y = y ∧
    f.1 = z • wronskianProductTerm C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def DoubleCoverWithSmallBoundary : Prop := ForallLevelThreeData fun D C c k => ∀ ζ z y, ConjugationCompatible C c k ζ z → D.IsSpecialPoint y → ∃ c₀ : ℕ, ∀ q, 0 < q → ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧
  IsBoundedMonic p ((q + 2) ^ c₀) ∧ isWeightedHomogeneous ((c.N + 1) * k + 1) p ∧ ∀ g, DomainSizeBound D q g → modularAction D g y = y → ∀ a, ∀ x ∈ D.X,
    p.eval₂ (intPolyEval (C.θ 3 x)) (n * (z * wronskianProductTerm C c k g a x)) = 0
def AnnihilatingPolyAssembly : Prop := N.BoundedFrobeniusPrime → F.CanonicalHeights2 → F.SpecialLieStructure → F.IndependentFormCountBound → EntrywiseAnalyticAt.automorphicFormsClosure → EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → HomogeneousZeroEstimate → HeightBoundedSubspaces → FiniteCosetRepresentatives → AuxiliaryPolynomialExistence4 → TwistedWronskianAutomorphy → auxiliaryConstruction → DoubleCoverWithSmallBoundary
def mainImplication : Prop := F.CanonicalHeights2 → F.SpecialPointCountabilityAndDensity → FunctionalTranscendence.PeriodCoordinateTopology → EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → LinearGroup.FrobeniusNorm → LinearGroup.hasSizeBound → LinearGroup.ProjectiveHeightLaws → uniformLevelBound → scaledIntegralityTransitivity → FiniteCosetRepresentatives → BoundedLocalDataPrimes → WitnessOfCongruenceData → ExistsWronskianGaloisScalar → TwistedWronskianAutomorphy → TorsionReductionRigidity → DoubleCoverWithSmallBoundary →
  ∀ S, uniformCoordinateSystemBound S
end PureShimura2.heightSubmodule
