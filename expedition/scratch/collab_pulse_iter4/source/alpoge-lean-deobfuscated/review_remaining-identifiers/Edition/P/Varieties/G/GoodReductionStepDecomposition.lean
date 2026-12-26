/- Reading edition
Defines the intermediate statements about integral models over discrete valuation rings,
bundles their implications, and combines them to prove good reduction of smooth projective
ideals away from a finite set of places.
-/

import P.Varieties.S.SmoothReductionFinitenessStatements
import P.Varieties.H.HypothesisPackagesAndMainAssembly

noncomputable section

open MvPolynomial NumberField SmoothHypersurfaces2 ProjectiveVarieties2.SmoothCase2 ProjectiveVarieties2.FieldCase2

namespace ProjectiveVarieties2.F

def Hom {N : ℕ} {A : Type} [CommRing A] (I : Ideal (Poly2 N A)) : Prop := ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I

def IsGoodPrimeOver {N : ℕ} {A : Type} [CommRing A] (I P : Ideal (Poly2 N A)) : Prop := P.IsPrime ∧ Hom P ∧ I ≤ P ∧ (∃ l, X l ∉ P) ∧
  ∃ (e : ℕ) (a : Fin N → Poly2 N A), ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, IsSaturated2 I (a l * f)

def DvrReductionStatement (Q : ∀ (N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : O) (_ : Ideal (Poly2 N K))
    (_ : Ideal (Poly2 N O)), Prop) : Prop := ∀ (N n : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (π : O)
  (I : Ideal (Poly2 N K)), IsDiscreteValuationRing O → Irreducible π → ImportedIsSmooth n I → hom_isSaturated I = I → Hom I →
    FieldCase2.ProjectiveSmoothnessCondition n (I.comap (map O.subtype)) → Q N n K O π I (I.comap (map O.subtype))

def HomogeneousRegularityExists : Prop := ∀ (N : ℕ) (k : Type) [Field k] (I : Ideal (Poly2 N k)), Hom I → ∃ e, IsRegularFrom e I

def IntegralModelIsLci : Prop := DvrReductionStatement fun N n _ _ O _ _ J => ∀ (q : ℕ) (G : Fin q → Poly2 N O), gen G = J →
  IsLocalCompleteIntersection (N - (n + 1)) G

def GoodPrimeExistence : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [IsAlgClosed k] [Fintype J] (G : J → Poly2 N k) (x : Fin N → k),
  Hom (gen G) → IsLocalCompleteIntersection c G → On2 (gen G) (RingHom.id k) x → ∃ P, IsGoodPrimeOver (gen G) P

def ComplementVariablesIndependent : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → Poly2 N k) (κ : Fin c → Fin N) (P : Ideal (Poly2 N k)),
  P.IsPrime → gen G ≤ P → jacobianMinor G id κ ∉ P → (∀ f ∈ P, ∃ h ∉ P, h * f ∈ gen G) →
    ∀ f : MvPolynomial {i // i ∉ Set.range κ} k, rename Subtype.val f ∈ P → f = 0

def BoundedTorsionExponent : Prop := DvrReductionStatement fun N _ _ _ O π _ J => ∀ P, IsGoodPrimeOver (J ⊔ Ideal.span {C π}) P → ∀ m, ∃ j₀, ∀ (f h : Poly2 N O) (j : ℕ),
  f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀

def GoodPrimeUniqueness : Prop := DvrReductionStatement fun _ _ _ _ _ π _ J => ∀ P, IsGoodPrimeOver (J ⊔ Ideal.span {C π}) P → P = hom_isSaturated (J ⊔ Ideal.span {C π})

def PrimeStableUnderBaseChange : Prop := ∀ (N : ℕ) (k k₀ k₁ : Type) [Field k] [Field k₀] [IsAlgClosed k₀] [Field k₁] (φ₀ : k →+* k₀)
  (φ₁ : k →+* k₁) (I : Ideal (Poly2 N k)), (I.map (map φ₀)).IsPrime → (I.map (map φ₁)).IsPrime

def IrreducibilityStatement : Prop := DvrReductionStatement fun _ _ K _ O _ _ J => ∀ [NumberField K] (k : Type) [Field k] (φ : O →+* k),
  (hom_isSaturated (J.map (map φ))).IsPrime

def IsIntegralNormalizingMatrix {N : ℕ} {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (Poly2 N K)) (g : GL (Fin N) K) : Prop :=
  (∀ i j, g.val i j ∈ O) ∧ ∀ i l, ∃ (e : ℕ) (f : Poly2 N O), f.IsHomogeneous (e + 1) ∧
    X l ^ e * ∑ j, C ((g⁻¹).val i j) * X j - map O.subtype f ∈ I

def HeightTransfer2 : Prop := DvrReductionStatement fun _ n _ _ O _ I _ => ∀ g, IsIntegralNormalizingMatrix O I g → FieldCase2.ProjectiveSmoothnessCondition n ((move g I).comap (map O.subtype))

def IntegralNormalizationStatement : Prop := DvrReductionStatement fun N _ _ _ O π I J => (hom_isSaturated (J ⊔ Ideal.span {C π})).IsPrime → ∃ g, IsIntegralNormalizingMatrix O I g ∧
  ∀ l : Fin N → O, IsSaturated2 ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (∑ i, C (l i) * X i) → ∀ i, π ∣ l i

def GoodReductionAwayFromS : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S) (I : Ideal (Poly2 N K)), ImportedIsSmooth n I →
  (∀ f, f ∈ I ↔ IsSaturated2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) → GoodOutside2 n S I →
    ∀ v ∉ S, HasSmoothModelAt n (v.valuation K).valuationSubring I

structure GoodReductionInputs : Prop extends DirectionsIncluded where
  additionLawsExistIff : W.SmoothnessLaws
  cutInput : W.localizedPrimeAtPoint
  proper : D.SmoothOrbitRelationClosed
  summand : D.homogeneousIntegralSpan

structure GoodReductionSteps : Prop where
  exponent8 : GoodReductionInputs → HomogeneousRegularityExists
  baseData8 : GoodReductionInputs → IntegralModelIsLci
  split : GoodReductionInputs → GoodPrimeExistence
  auxData5 : GoodReductionInputs → ComplementVariablesIndependent
  combineData2 : GoodReductionInputs → IntegralModelIsLci → ComplementVariablesIndependent → BoundedTorsionExponent
  prime_eq_saturation_of_bounded : GoodReductionInputs → HomogeneousRegularityExists → BoundedTorsionExponent → GoodPrimeUniqueness
  primeMap : GoodReductionInputs → PrimeStableUnderBaseChange
  connected : GoodReductionInputs → IntegralModelIsLci → GoodPrimeExistence → GoodPrimeUniqueness → PrimeStableUnderBaseChange → IrreducibilityStatement
  transfer : GoodReductionInputs → HeightTransfer2
  maximal : GoodReductionInputs → BoundedTorsionExponent → IntegralNormalizationStatement
  natural : GoodReductionInputs → IrreducibilityStatement → HeightTransfer2 → IntegralNormalizationStatement → GoodReductionAwayFromS

theorem good_reduction_of_steps (o : GoodReductionInputs) (q : GoodReductionSteps) : GoodReductionAwayFromS :=
  have hExponent3 := q.exponent8 o
  have hBaseData6 := q.baseData8 o
  have hSplit := q.split o
  have hAuxData3 := q.auxData5 o
  have hCombinedData := q.combineData2 o hBaseData6 hAuxData3
  have hStepA := q.prime_eq_saturation_of_bounded o hExponent3 hCombinedData
  have hPrimeMap2 := q.primeMap o
  have hConnected := q.connected o hBaseData6 hSplit hStepA hPrimeMap2
  have hTransfer := q.transfer o
  have hMaximal9 := q.maximal o hCombinedData
  have hNatural := q.natural o hConnected hTransfer hMaximal9
  hNatural

theorem smooth_case_of_good_reduction (l : W.SmoothnessLaws) (h : GoodReductionAwayFromS) {a b : ℕ} {c : ℕ → ℕ → ℕ → ℕ} (w : SmoothCase2.FiniteModelClassification a b c) :
    FieldCase2.FiniteModelClassification a b c := fun N n d K _ _ S =>
  (w N n d K S).imp fun _ t => ⟨t.1, t.2.1, fun I m ln g => t.2.2 I m ln (h N n d K S I ((l N n K I).1 d a b m).1 m.cut g)⟩

theorem cases_of_input_bound (l : W.SmoothnessLaws) (h : GoodReductionAwayFromS) : (SmoothCase2.Torsion2 → FieldCase2.Torsion2) ∧ (SmoothCase2.ComputableModelFiniteness → FieldCase2.ComputableModelFiniteness) ∧
    (MainTheorems.ComputableFinitenessBound → FieldCase2.ImportedGeneralCase) :=
  ⟨Exists.imp fun _ t => ⟨t.1, fun a ha => smooth_case_of_good_reduction l h (t.2 a ha)⟩,
    Exists.imp fun _ t => ⟨t.1, fun a b ha hb => smooth_case_of_good_reduction l h (t.2 a b ha hb)⟩,
    Exists.imp fun _ t => ⟨t.1, fun N n d K _ _ S κ e =>
      ⟨fun I i g => (t.2 N n d K S κ e).1 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩, (t.2 N n d K S κ e).2.imp
        fun _ u => ⟨u.1, fun I i g => u.2 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩⟩⟩⟩⟩

end ProjectiveVarieties2.F
