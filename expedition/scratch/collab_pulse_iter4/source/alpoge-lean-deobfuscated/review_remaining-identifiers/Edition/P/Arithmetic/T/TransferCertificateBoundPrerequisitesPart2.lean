/- Reading edition
Defines bounds for quotient substitution, Cramer solutions and tangent coordinates
alongside vanishing transfer, box naturality, agreement counting and nonsingular row
selection.
-/

module
public import P.Arithmetic.U.UniversalBoxCoordinatesAndTransferBoundsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)

def QuotientOfSizeTransfer : Prop := PolynomialBoundProperties → ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize2 e w (q f)) → Bounded2 g P → Bounded2 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize2 (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def BoundedVanishingExtension : Prop := PolynomialBoundProperties → ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) → (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  BoundedVanishingTransfer (2 * (g + 1) * (card Ψ * e + 1)) y w → BoundedVanishingTransfer g (Sum.elim y q) (Sum.elim w q')

def BoundedLinearSystemSolution : Prop := PolynomialBoundProperties → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K] (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K), (∀ i j, Bounded2 g (M i j)) →
  (∀ i, Bounded2 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j, QuotOfSize2 ((card ι + 1) * (g + card ι + 1)) w (y j)

def ImplicitDerivativeQuotientBound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalPolynomialData σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.Size2 g → 𝓛.FieldInequalityAt x V A →
  ∀ l, (∀ i, QuotOfSize2 (liftedSizeBound2 (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, QuotOfSize2 (liftedSizeBound2 (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def CertificateMapCompatibility : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ) (κ : GaussianRayAgreement σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : GaussianRayData (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.leadingMinor (z.map f) i = f (κ.leadingMinor z i)) ∧ κ.base_proof (z.map f) = f (κ.base_proof z) ∧
    (∀ i, κ.systemVarData (z.map f) i = Prod.map f (Prod.map f id) (κ.systemVarData z i)) ∧
    κ.coordinateProductMinorRatioTuple (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.coordinateProductMinorRatioTuple z D W l')

def CertificateSizeBounds : Prop := PolynomialBoundProperties → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
  (κ : GaussianRayAgreement σ s s' r), s' ≤ card σ → κ.IsAdmissible12 W →
  let z := universalBox (σ ⊕ Fin r) s s' r'
  let b := boxPolynomialSizeBound (card σ + r) W D l'
  (∀ i, Bounded2 b (κ.leadingMinor z i)) ∧ Bounded2 b (κ.base_proof z) ∧
    (∀ i, Bounded2 b (κ.systemVarData z i).1 ∧ Bounded2 b (κ.systemVarData z i).2.1) ∧
    Bounded2 b (κ.coordinateProductMinorRatioTuple z D W l').1 ∧ Bounded2 b (κ.coordinateProductMinorRatioTuple z D W l').2.1

def AdmissibleFiniteness : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W}.Finite ∧
    Set.ncard {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W} ≤ agreementCountBound (card σ + r) s' W

def ExistsNonzeroMinorOfSpanningRows : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def ImplicitDerivativeBoundReduction : Prop := PolynomialBoundProperties → BoundedLinearSystemSolution → ImplicitDerivativeQuotientBound

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
