/- Reading edition
Defines residue kernel entries, inverse evaluation matrices, admissible finite sets of
functions and constants, and states the compatibility, existence and local bound
propositions used to specialize Hankel-type polynomials.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds Finset

section Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def residueKernelEntry (𝓑 : IntegralBasisData k K) (e : ℕ) (a b : Fin (𝓑.m + 1)) : K :=
  (∑ l, 𝓑.dual l * algebraMap k K ((𝓑.table l b a).eval (e : k))) / (algebraMap k K (e : k) - 𝓑.t)

end Table

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def inverseEvaluationMatrix (𝓑 : IntegralBasisData F K) (q : 𝓑.Index2 → points2 F K) : Matrix 𝓑.Index2 𝓑.Index2 F :=
  (Matrix.of fun j b => residueValue (q j) (𝓑.s b))⁻¹

def dualEvaluationElement (𝓑 : IntegralBasisData F K) (q : 𝓑.Index2 → points2 F K) (j : 𝓑.Index2) : K :=
  ∑ a, algebraMap F K (inverseEvaluationMatrix 𝓑 q a j) * 𝓑.s a

def polarBasisElement (𝓑 : IntegralBasisData F K) (q : 𝓑.Index2 → points2 F K) (j : 𝓑.Index2) : K :=
  (∑ l, algebraMap F K (residueValue (q j) (𝓑.dual l)) * 𝓑.ω l) / (𝓑.t - algebraMap F K (residueValue (q j) 𝓑.t))

def IsSpecialConstant (𝓑 : IntegralBasisData F K) (q : 𝓑.Index2 → points2 F K) (c : F) : Prop :=
  (∃ j f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ Fintype.card 𝓑.Index2, ∃ a b, f = residueKernelEntry 𝓑 e a b) ∧ c = residueValue (q j) f) ∨
    (∃ a j, c = inverseEvaluationMatrix 𝓑 q a j) ∨
    ∃ e ≤ Fintype.card 𝓑.Index2, (∃ j, c = ((e : F) - residueValue (q j) 𝓑.t)⁻¹) ∨
      c = ∏ j, ((e : F) - residueValue (q j) 𝓑.t) ∨ c = (∏ j, ((e : F) - residueValue (q j) 𝓑.t))⁻¹

def IsAdmissibleFunctionSet (𝓑 : IntegralBasisData F K) (q : 𝓑.Index2 → points2 F K) (Γ : Finset K) : Prop :=
  𝓑.t ∈ Γ ∧ (∀ l, 𝓑.ω l ∈ Γ ∧ 𝓑.dual l ∈ Γ) ∧ (∀ a, 𝓑.s a ∈ Γ) ∧
    (∀ j, dualEvaluationElement 𝓑 q j ∈ Γ ∧ polarBasisElement 𝓑 q j ∈ Γ) ∧
    (∀ e ≤ Fintype.card 𝓑.Index2, ∀ a b, residueKernelEntry 𝓑 e a b ∈ Γ) ∧
    ∀ c, IsSpecialConstant 𝓑 q c → algebraMap F K c ∈ Γ

end Defs

def AsymptoticRestrictionPullback : Prop := ∀ (L F M : Type) [Field L] [CharZero L] [Field F] [CharZero F] (N : ℕ)
  (S : LeveledWeightedFiltration F M N) (z : RationalPoint2 L F), (∀ j : ℕ, j ≤ N → (j : L)⁻¹ ∈ z.A ∧ z.val (j : L)⁻¹ = (j : F)⁻¹) →
    ∃ S' : LeveledWeightedFiltration L M N, ∀ α ρ l a, a ∈ S'.V α ρ l ↔ a ∈ z.A ∧ z.val a ∈ S.V α ρ l

def SpecializedHankelCoeffCompatibility : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (q : 𝓑.Index2 → points2 F K) (M : Type) [Fintype M] [DecidableEq M] (x : M → points2 F K)
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (z : RationalPoint2 P.L F) (P' : IndependentCurveCopies 𝓑.D
      (𝓑.Index2 ⊕ M)) (z' : RationalPoint2 P'.L F),
    CurveCopiesEmbedding → (∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) → IsAdmissiblePointFamily 𝓑 q → (∀ j b, 𝓑.s b ∈ (q j).1) →
      (∀ i a, 𝓑.s a ∈ (x i).1) →
      CompatibleSpecialization P z (Sum.elim q Empty.elim) → CompatibleSpecialization P' z' (Sum.elim q x) → ∀ (e D : ℕ) (β : M →₀ ℕ),
        (segmentPoint (fun i => coordinateValue P' (.inr i)) (taylorHankelDet P' e D)).coeff β ∈ z'.A ∧
          z'.val ((segmentPoint (fun i => coordinateValue P' (.inr i)) (taylorHankelDet P' e D)).coeff β) =
            (segmentPoint (fun i a => residueValue (x i) (𝓑.s a)) (projectiveForm2 z (taylorHankelDet P e D))).coeff β

def AdmissibleSetExistence : Prop := ∀ G : ℕ → ℕ, Good G → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.Index2 → points2 F K),
    BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) → IsAdmissiblePointFamily 𝓑 q → ∃ Γ : Finset K, Γ.card ≤ G g ∧
      (∀ f ∈ Γ, DegreeCompatible F 𝓑.t y (G (G g)) (G (G g) * (1 + H)) f) ∧ IsAdmissibleFunctionSet 𝓑 q Γ ∧ 𝓑.m ≤ G g

def MixedDerivativeRestriction : Prop := PlaceResidueProperties → SumIntDetClosure → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : IntegralBasisData F K) (y : K) (H : ℝ) (q : 𝓑.Index2 → points2 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → points2 F K) (L : ℕ) (S : LeveledWeightedFiltration F M L) (P :
      IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (z : RationalPoint2 P.L F)
  (Y : IndependentDifferentialExtension P) (𝒪 : KernelLocalData Y), (∀ j, IsGoodPoint 𝓑 y H (q j)) →
      IsAdmissiblePointFamily 𝓑 q → IsAdmissibleFunctionSet 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → CompatibleSpecialization P z (Sum.elim q x) → SpecializationRestrictions 𝓑 q x Γ S →
      ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.regularKernelPart l n i) ∈ z.A ∧
        z.val (𝒪.coeff (.inr i) j (Y.regularKernelPart l n i)) ∈
          S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.Index2 + n + j + 4))

def RelativeKernelMatrixExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)
  (ι : Type) [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)) (Y : IndependentDifferentialExtension P) (e : ℕ),
    ∃ Φ : RelativeHeightBounds Y e, ∀ p a b, Φ.matrixValue (Y.kernel p) a b = P.x p (residueKernelEntry 𝓑 e a b)

def InterpolationDerivativeRestriction : Prop := PlaceResidueProperties → SumIntDetClosure →
    ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : IntegralBasisData F K) (y : K) (H : ℝ) (q : 𝓑.Index2 → points2 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → points2 F K) (L : ℕ) (S : LeveledWeightedFiltration F M L) (P :
      IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (z : RationalPoint2 P.L F)
  (Y : IndependentDifferentialExtension P) (e : ℕ) (Φ : RelativeHeightBounds Y e), (∀ j, IsGoodPoint 𝓑 y H (q j)) →
      IsAdmissiblePointFamily 𝓑 q → IsAdmissibleFunctionSet 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → CompatibleSpecialization P z (Sum.elim q x) → SpecializationRestrictions 𝓑 q x Γ S →
    e ≤ Fintype.card 𝓑.Index2 → (∀ p a b, Φ.matrixValue (Y.kernel p) a b = P.x p (residueKernelEntry 𝓑 e a b)) →
      ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.matrixValue (Y.normalizedKernelTaylorCoeff l n) a b ∈ z.A ∧
        z.val (Φ.matrixValue (Y.normalizedKernelTaylorCoeff l n) a b) ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (16 *
            (𝓑.m + Fintype.card 𝓑.Index2 + n + 4))

def HankelCoeffLocalBound : Prop := ∀ G : ℕ → ℕ, Good G → SimultaneousPadeBound G → HankelDetRestrictionBound →
    SumIntDetClosure → PolynomialRestrictionExtension →
  CompatibleKernelExpansionExistence → KernelDeterminantCongruence → TaylorHomAndHankelProperties →
      ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (𝓑 : IntegralBasisData k K) (M : Type) [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M))
      (Y : IndependentDifferentialExtension P)
  (𝒪 : KernelLocalData Y) (e : ℕ) (Φ : RelativeHeightBounds Y e) (Φ₀ : RelativeHeightBounds Y 0) (c k' D L :
      ℕ) (S : LeveledWeightedFiltration P.L M L),
    G^[2] (Fintype.card M + 𝓑.m + k') ≤ D → 4 * D ≤ L →
    (∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.regularKernelPart l n i) ∈
      S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j))) →
    (∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.matrixValue (Y.normalizedKernelTaylorCoeff l n) a b ∈ S.V (Pi.single l (n + 1 :
        ℤ)) 6 (c + 16 * n) ∧
      Φ₀.matrixValue (Y.normalizedKernelTaylorCoeff l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n)) →
    (∀ i, (P.x (.inr i) 𝓑.t - (e : P.L))⁻¹ ∈ S.V (Pi.single i 1) 0 0 ∧
      (P.x (.inr i) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 0) →
    shiftedParameterProduct P e / shiftedParameterProduct P 0 ∈ S.V 0 2 c → shiftedParameterProduct P 0 /
        shiftedParameterProduct P e ∈ S.V 0 2 c → ∀ β : M →₀ ℕ,
      (segmentPoint (fun i => coordinateValue P (.inr i)) (taylorHankelDet P e D)).coeff β ∈
        S.V (fun i => β i) ((D : ℝ) ^ 2 / (k' + 1)) (G^[3] (c + Fintype.card M + 𝓑.m + D))

def CurveRestrictionBounds : Prop := PlaceResidueProperties → AsymptoticRestrictionPullback →
    SpecializedHankelCoeffCompatibility → AdmissibleSetExistence →
  MixedDerivativeRestriction → RelativeKernelMatrixExistence → InterpolationDerivativeRestriction →
      HankelCoeffLocalBound → PadeEliminationAssembly

end ArithmeticResults.Curves2
