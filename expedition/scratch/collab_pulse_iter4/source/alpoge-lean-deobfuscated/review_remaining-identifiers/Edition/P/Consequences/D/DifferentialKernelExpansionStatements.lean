/- Reading edition
Defines differential kernels and their generating series, then formulates local expansion,
determinant congruence and coefficient bounds together with implications connecting these
statements.
-/

module
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Module IntermediateField Finset

def frobeniusRootMatrix {R : Type} [CommRing R] [Algebra ℚ R] (δ : R → R) (f : R) : PowerSeries R :=
  PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • (fun g => δ g + f * g)^[m] 1

def weightedCoeffDerivative {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ i, MvPolynomial.X i * ∑ β ∈ p.support, MvPolynomial.monomial β (D i (p.coeff β))

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]

structure IndependentDifferentialExtension (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) : Type 1 where
  E : Type
  [field : Field E]
  [charZero : CharZero E]
  [algebra : Algebra k E]
  [algebra' : Algebra P.L E]
  [expTower : IsScalarTower k P.L E]
  y : K →ₐ[k] E
  independent : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent P.L (y ∘ f)
  adjoin_eq : adjoin P.L (Set.range y) = ⊤
  pd : 𝓑.Index2 ⊕ ι → Derivation k E E
  pd_algebraMap : ∀ j c, pd j (algebraMap P.L E c) = algebraMap P.L E (P.pd j c)
  hPdYZero : ∀ j f, pd j (y f) = 0

attribute [instance] IndependentDifferentialExtension.field IndependentDifferentialExtension.charZero IndependentDifferentialExtension.algebra IndependentDifferentialExtension.algebra' IndependentDifferentialExtension.expTower

variable {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P)

def IndependentDifferentialExtension.chartDisplacement (p : 𝓑.Index2 ⊕ ι) : Y.E := Y.y 𝓑.t - algebraMap P.L Y.E (P.x p 𝓑.t)

def IndependentDifferentialExtension.kernel (p : 𝓑.Index2 ⊕ ι) : Y.E := (∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l)) / Y.chartDisplacement p

def kernelCorrectionCoeff (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (i : ι) (j : 𝓑.Index2) : P.L :=
  ∑ a, coordinateValue P (.inr i) a * coordinateDerivation P a (P.x (.inl j) 𝓑.t)

def IndependentDifferentialExtension.normalizedKernelTaylorCoeff (i : ι) (n : ℕ) : Y.E :=
  ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr i))^[n] (Y.kernel (.inr i) - ∑ j, kernelCorrectionCoeff P i j • Y.kernel (.inl j))

def IndependentDifferentialExtension.kernelSeries {M : Type} [Fintype M] (p : M → ι) : PowerSeries (MvPolynomial M Y.E) :=
  frobeniusRootMatrix (weightedCoeffDerivative fun i g => ∑ j, kernelCorrectionCoeff P (p i) j • Y.pd (.inl j) g)
    (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.normalizedKernelTaylorCoeff (p i) 0))

structure KernelLocalData : Type 1 where
  Λ : Type
  O : Λ → Subalgebra P.L Y.E
  pt : 𝓑.Index2 ⊕ ι ↪ Λ
  inf : Λ
  pt_ne_inf : ∀ p, pt p ≠ inf
  const : ∀ f, (∀ l, f ∈ O l) → ∃ c, algebraMap P.L Y.E c = f
  bounded_images_form_sublattice : ∀ j l, ∀ f ∈ O l, Y.pd j f ∈ O l
  kernelMem : ∀ p l, l ≠ pt p → l ≠ inf → Y.kernel p ∈ O l
  kernel_sub_inv_mem : ∀ p, Y.kernel p - (Y.chartDisplacement p)⁻¹ ∈ O (pt p)
  kernel_sum_mem_iff : ∀ r : 𝓑.Index2 ⊕ ι →₀ P.L, (r.sum fun p c => c • Y.kernel p) ∈ O inf ↔ (r.sum fun p c => c • coordinateValue P p) = 0
  inf_split : ∀ (r : 𝓑.Index2 ⊕ ι →₀ P.L) (h : Y.E), (∀ l, l ≠ inf → h ∈ O l) →
    (r.sum fun p c => c • Y.kernel p) + h ∈ O inf → ∃ c, algebraMap P.L Y.E c = h
  tensorEval : ∀ p, O (pt p) →ₐ[P.L] PowerSeries P.L
  paramValue_ne_zero : ∀ p, Y.chartDisplacement p ≠ 0
  paramValue_mem_coord_subalgebra : ∀ p, Y.chartDisplacement p ∈ O (pt p)
  inv_mem : ∀ p p', p ≠ p' → (Y.chartDisplacement p')⁻¹ ∈ O (pt p)
  hOmegaMem17 : ∀ p l, Y.y (𝓑.ω l) ∈ O (pt p)
  tensorEval_param_eq_X : ∀ p, tensorEval p ⟨_, paramValue_mem_coord_subalgebra p⟩ = PowerSeries.X
  coeff_tensorEval : ∀ p l n, PowerSeries.coeff n (tensorEval p ⟨_, hOmegaMem17 p l⟩) =
    ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l))
  div_mem : ∀ p f, PowerSeries.constantCoeff (tensorEval p f) = 0 → (f : Y.E) / Y.chartDisplacement p ∈ O (pt p)

open Classical in
def KernelLocalData.coeff {Y : IndependentDifferentialExtension P} (𝒪 : KernelLocalData Y) (p : 𝓑.Index2 ⊕ ι) (n : ℕ) (f : Y.E) : P.L :=
  if h : f ∈ 𝒪.O (𝒪.pt p) then PowerSeries.coeff n (𝒪.tensorEval p ⟨f, h⟩) else 0

def IndependentDifferentialExtension.regularKernelPart (l : ι) (n : ℕ) (i : ι) : Y.E :=
  Y.normalizedKernelTaylorCoeff l n - if l = i then (Y.chartDisplacement (.inr i))⁻¹ ^ (n + 1) else 0

structure RelativeHeightBounds (e : ℕ) where
  O : Subalgebra P.L Y.E
  mat : O →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L
  bounded_images_form_sublattice : ∀ j, ∀ f ∈ O, Y.pd j f ∈ O
  matPd : ∀ j (f : O), mat ⟨_, bounded_images_form_sublattice j f f.2⟩ = (mat f).map (P.pd j)
  kernelMem : ∀ p, Y.kernel p ∈ O
  entryMem : ∀ p a b, mat ⟨_, kernelMem p⟩ a b ∈ P.sub2 {p}
  traceEq : ∀ p, (mat ⟨_, kernelMem p⟩).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹

open Classical in
def RelativeHeightBounds.matrixValue {Y : IndependentDifferentialExtension P} {e : ℕ} (Φ : RelativeHeightBounds Y e) (f : Y.E) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  if h : f ∈ Φ.O then Φ.mat ⟨f, h⟩ else 0

def IndependentDifferentialExtension.IsKernelSeriesExpansion {M : Type} [Fintype M] (p : M → ι) (κ : PowerSeries (MvPolynomial M P.L))
    (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)) : Prop :=
  (∀ l n, PowerSeries.X ^ (n + 1) ∣ γ l n) ∧ ∀ m β, (PowerSeries.coeff m (Y.kernelSeries p)).coeff β =
    algebraMap P.L Y.E ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ n ∈ range m, (PowerSeries.coeff m (γ l n)).coeff β • Y.normalizedKernelTaylorCoeff (p l) n
end Defs

def DifferentialSeriesIdentities : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (δ : Derivation ℚ R R),
  (∀ f g, frobeniusRootMatrix δ (f + g) = frobeniusRootMatrix δ f * frobeniusRootMatrix δ g) ∧ (∀ f, δ f = 0 → frobeniusRootMatrix δ f = expSeries2 f) ∧
  (∀ f z m, δ z = f * z → z * PowerSeries.coeff m (frobeniusRootMatrix δ f) = ((m.factorial : ℚ)⁻¹) • δ^[m] z) ∧
  ∀ (R₀ ι : Type) [CommRing R₀] [Algebra ℚ R₀] [Fintype ι] [DecidableEq ι] (δ₀ : Derivation ℚ R₀ R₀)
    (Φ : R →+* Matrix ι ι R₀), (∀ g, Φ (δ g) = (Φ g).map δ₀) → ∀ f,
      (Matrix.of fun a b => PowerSeries.mk fun m => Φ (PowerSeries.coeff m (frobeniusRootMatrix δ f)) a b).det =
        frobeniusRootMatrix δ₀ (Φ f).trace

def WeightedDerivativeProperties : Prop := ∀ (E M : Type) [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E),
  (∃ δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E), ∀ p, δ p = weightedCoeffDerivative (fun i => D i) p) ∧
  ∀ (E' : Type) [CommRing E'] [Algebra ℚ E'] (D' : M → Derivation ℚ E' E') (φ : E →+* E'),
    (∀ i g, D' i (φ g) = φ (D i g)) → ∀ f m,
      PowerSeries.coeff m (frobeniusRootMatrix (weightedCoeffDerivative fun i => D' i) (MvPolynomial.map φ f)) =
        MvPolynomial.map φ (PowerSeries.coeff m (frobeniusRootMatrix (weightedCoeffDerivative fun i => D i) f))

def KernelLocalDataExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K) (ι : Type)
  [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P), Nonempty (KernelLocalData Y)

def KernelMatrixRepresentation : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K) (ι : Type)
  [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P) (e : ℕ), Nonempty (RelativeHeightBounds Y e)

def KernelPrincipalPartExpansion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι : Type) [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P) (𝒪 : KernelLocalData Y),
    (∀ l n i, Y.regularKernelPart l n i ∈ 𝒪.O (𝒪.pt (.inr i))) ∧
    (∀ l n v, v ∉ Set.range 𝒪.pt → Y.normalizedKernelTaylorCoeff l n ∈ 𝒪.O v) ∧
    (∀ l j, Y.normalizedKernelTaylorCoeff l 0 + kernelCorrectionCoeff P l j • (Y.chartDisplacement (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ (I : Finset ι) (m : ℕ) (f : Y.E), (∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v) →
      (∀ j, Y.chartDisplacement (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) → (∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i))) →
      (∀ i ∈ I, Y.chartDisplacement (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) → ∃ c : P.L, f = algebraMap P.L Y.E c +
        ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.chartDisplacement (.inr i) ^ m * f) • Y.normalizedKernelTaylorCoeff i n

def KernelSeriesLocalProperties : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P) (𝒪 : KernelLocalData Y) (p : M ↪ ι),
    (∀ m β v, (∀ j, v ≠ 𝒪.pt (.inl j)) → (∀ i, v ≠ 𝒪.pt (.inr (p i))) →
      (PowerSeries.coeff m (Y.kernelSeries p)).coeff β ∈ 𝒪.O v) ∧
    (∀ m β j, Y.chartDisplacement (.inl j) * (PowerSeries.coeff m (Y.kernelSeries p)).coeff β ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ i, ∃ χ : PowerSeries (MvPolynomial M Y.E), (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      Y.kernelSeries p = expSeries2 (MvPolynomial.X i * MvPolynomial.C (Y.chartDisplacement (.inr (p i)))⁻¹) * χ

def CompatibleKernelExpansionExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P) (𝒪 : KernelLocalData Y) (p : M ↪ ι),
    ∃ κ γ χ, Y.IsKernelSeriesExpansion p κ γ ∧ SeriesMatchingConditions MvPolynomial.X
      (fun l n i j => MvPolynomial.C (𝒪.coeff (.inr (p i)) j (Y.regularKernelPart (p l) n (p i)))) κ γ χ

def KernelDeterminantCongruence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P) (e : ℕ) (Φ : RelativeHeightBounds Y e)
  (p : M ↪ ι) (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
    Y.IsKernelSeriesExpansion p κ γ → ∀ n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (shiftedParameterProduct P e)) *
        (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
          γ l j • (Φ.matrixValue (Y.normalizedKernelTaylorCoeff (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
      expSeries2 (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) * restrictedTaylorSeries P p (shiftedParameterProduct P e)

def KernelCoefficientBounds : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P)
  (p : M ↪ ι),
    (∀ 𝒪 : KernelLocalData Y, ∃ Γ, ∀ S, AdmissibleCurveFiltration P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      𝒪.coeff (.inr (p i)) j (Y.regularKernelPart (p l) n (p i)) ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3) ∧
    ∀ (e : ℕ) (Φ : RelativeHeightBounds Y e), ∃ Γ, ∀ S, AdmissibleCurveFiltration P p Γ S → ∀ (l : M) (n : ℕ) a b,
      Φ.matrixValue (Y.normalizedKernelTaylorCoeff (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def SeriesIdentitiesFromDetDerivative : Prop := DeterminantDerivativeFormula → DifferentialSeriesIdentities
def PrincipalPartsFromKernelHypotheses : Prop := DifferentialBasisProperties → IndependentEvaluationDetNonzero → KernelPrincipalPartExpansion
def LocalSeriesFromPrincipalParts : Prop := DifferentialSeriesIdentities → WeightedDerivativeProperties → KernelPrincipalPartExpansion → KernelSeriesLocalProperties
def ExpansionFromLocalSeries : Prop := KernelPrincipalPartExpansion → KernelSeriesLocalProperties → CompatibleKernelExpansionExistence
def DetCongruenceFromSeriesIdentities : Prop := DifferentialSeriesIdentities → WeightedDerivativeProperties → KernelDeterminantCongruence
def KernelExpansionAssembly : Prop :=
  CurveBaseChangeWithDerivations → KernelLocalDataExistence → KernelMatrixRepresentation → CompatibleKernelExpansionExistence → KernelDeterminantCongruence → KernelCoefficientBounds → FilteredTaylorSeriesRepresentation

end ArithmeticResults.Curves2
