/- Reading edition
Builds integer polynomials for stage factors, cleared numerators and representatives over
a shared variable set, and states degree bounds and evaluation identities used to
reconstruct stage data after clearing denominators.
-/

import P.Arithmetic.W.WittSubstitutionFiltrationLemmas

noncomputable section
namespace ArithmeticCore.FixedDegree2.ClearedStageSections
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

abbrev SectionInputIndex (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))

abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ SectionInputIndex s r φ) ℤ

abbrev FactorIndex (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit

variable {s r : ℕ} {φ γ : Type}

def coord2 (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
def tangentVariable (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
def unitFactorVariable (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
def triangular (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
def kindOneTerm (P : Wiring s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0

def genericRepresentatives : SystemData2 s r φ (Poly γ s r φ) :=
  ⟨coord2, tangentVariable, unitFactorVariable, size, 0, 0, 0, triangular, 0⟩

def stageMinorDet (P : Wiring s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.eventual_base_mem (genericRepresentatives (γ := γ)) j).submatrix finSumFinEquiv.symm id).det

def jacobianDetPoly (𝓛 : RationalPolynomialData (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (jacobianDet9 fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def stageFactorPoly (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) : FactorIndex s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim coord2 <| Sum.elim unitFactorVariable <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => stageMinorDet P j) <| Sum.elim (fun q => triangular q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => jacobianDetPoly 𝓛

def denominatorExponent4 (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def boundaryFactor [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, stageFactorPoly P 𝓛 i ^ denominatorExponent4 g

def scaledPoly [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ) (k : FactorIndex s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, stageFactorPoly P 𝓛 i ^ (denominatorExponent4 g - k i)

instance instDecidableEqFactorIndex [DecidableEq φ] : DecidableEq (FactorIndex s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance inferInstance))

instance instDecidableEqSectionInputVars [DecidableEq φ] : DecidableEq (SectionInputIndex s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))

section WithDecEq
variable [DecidableEq φ]
def of_single (i : FactorIndex s r φ) (n : ℕ) : FactorIndex s r φ → ℕ := fun i' => if i' = i then n else 0
def unitFactorIndex (a : Bool) : FactorIndex s r φ := .inr (.inl a)
def sizeFactorIndex : FactorIndex s r φ := .inr (.inr (.inl ()))
def coordFactorIndex (l : Fin s ⊕ Fin r) : FactorIndex s r φ := .inl l
def radialFactorIndex (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : FactorIndex s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end WithDecEq

section Values
variable [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (D W T e t g : ℕ)

def shiftedCoordPoly (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  coord2 l * unitFactorVariable (P.shape f).real ^ (-(P.shape f).e l).toNat
def inverseUnitPoly (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  unitFactorVariable (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
def scaledWiringMatrix (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => unitFactorVariable (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.eventual_base_mem (genericRepresentatives (γ := 𝓛.γ)) j l k
def triangularMatrix (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => triangular j f (i, k)
def shapeNumeratorPoly (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (scaledWiringMatrix P 𝓛 j f * (triangularMatrix 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * kindOneTerm P j f i * ∏ i', triangular j f (i', i')
def stageProductPoly (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, coord2 l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
      triangular j f (i, i)) ^ (T - 2 * P.y j - 1)
def leadingCoordPowerPoly (f : φ) : Poly 𝓛.γ s r φ :=
  coord2 P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def numeratorExponents (j : Fin (s + 1)) (f : φ) : FactorIndex s r φ → ℕ :=
  of_single (unitFactorIndex (P.shape f).real) 1 + ∑ i, of_single (radialFactorIndex j f i) 1
def stageExponents (j : Fin (s + 1)) (f : φ) : FactorIndex s r φ → ℕ :=
  of_single (unitFactorIndex (P.shape f).real) ((P.shape f).sideLength2 D W) +
    if (P.shape f).real then of_single sizeFactorIndex (P.G j) else 0

def entryNumeratorPoly (j : Fin (s + 1)) (f : φ) : SystemVarIndex s r → Poly 𝓛.γ s r φ :=
  let fr := scaledPoly P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (unitFactorVariable κ.real)) fun l => fr (of_single (unitFactorIndex κ.real) (κ.e l).toNat)
      (shiftedCoordPoly P 𝓛 f l))
    (fun l => fr (of_single (coordFactorIndex l) 1 + of_single (unitFactorIndex κ.real) (-κ.e l).toNat)
        (inverseUnitPoly P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (kindOneTerm P j f q.2)) fun l =>
        fr (numeratorExponents P j f) (shapeNumeratorPoly P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (triangular j f q)

def betaNumeratorPoly (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (scaledPoly P 𝓛 g 0 (leadingCoordPowerPoly P 𝓛 e t f)) fun j =>
    scaledPoly P 𝓛 g (stageExponents P D W j f) (stageProductPoly P 𝓛 D T j f)

open Classical in
def tangentEquation (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (coord2 l * tangentVariable l a)

def basis2 : IsBasis2 𝓛.γ (SectionInputIndex s r φ) (SystemVarIndex s r) φ (Option (Fin (s + 1)))
    (Fin r × Option (Fin s)) :=
  ⟨boundaryFactor P 𝓛 g, fun o f => entryNumeratorPoly P 𝓛 g (o.getD 0) f, fun o f =>
      betaNumeratorPoly P 𝓛 D W T e t g o f,
    tangentEquation 𝓛⟩

def clearedRepresentatives {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R) :
    SystemData2 s r φ R :=
  let ev := evalParamsVars c x
  ⟨fun l => ev (coord2 l), fun l k => ev (tangentVariable l k), fun a => ev (unitFactorVariable a), fun a => ev (size a),
    fun f l => E * ev (entryNumeratorPoly P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (entryNumeratorPoly P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (triangular j f q), fun o f => E * ev (betaNumeratorPoly P 𝓛 D W T e t g o f)⟩
end Values

def tailCoords {F : Type} (z : SystemData2 s r φ F) : SectionInputIndex s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end ArithmeticCore.FixedDegree2.ClearedStageSections

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open Fintype (card)

def StageParameterHypotheses {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : Wiring s r φ)
    (𝓛 : RationalPolynomialData (Fin s) r) : Prop :=
  P.CutParameters W T θ g ∧ 𝓛.Size2 g ∧ s + r + D + W + T + e + t + card φ ≤ g

def SectionInputCardBound : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (SectionInputIndex s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def ComplementaryPowerProductBound : Prop := PolynomialBoundProperties → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), Bounded2 b a → (∀ i, Bounded2 B (F i)) →
    Bounded2 (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def StageFactorPolynomialBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    ∀ i, Bounded2 (3 * (g + 2) ^ 2) (stageFactorPoly P 𝓛 i)

def ClearedNumeratorBound : Prop := PolynomialBoundProperties → ComplementaryPowerProductBound → StageFactorPolynomialBound →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
    StageParameterHypotheses D W T θ e t g P 𝓛 → Bounded2 ((g + 2) ^ 20) (boundaryFactor P 𝓛 g) ∧
      ∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a)

def ShapeMonomialBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, Bounded2 ((g + 2) ^ 4) (coord2 (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), Bounded2 ((g + 2) ^ 4) (tangentVariable (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, Bounded2 ((g + 2) ^ 4) (unitFactorVariable (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, Bounded2 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        Bounded2 ((g + 2) ^ 4) (triangular (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, Bounded2 ((g + 2) ^ 4) (kindOneTerm (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, Bounded2 ((g + 2) ^ 4) (shiftedCoordPoly P 𝓛 f l)) ∧
    (∀ f l, Bounded2 ((g + 2) ^ 4) (inverseUnitPoly P 𝓛 f l)) ∧ ∀ f,
        Bounded2 ((g + 2) ^ 4) (leadingCoordPowerPoly P 𝓛 e t f)

def ShapeCoordinateNumeratorBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    ∀ j f l i, Bounded2 ((g + 2) ^ 4) (shapeNumeratorPoly P 𝓛 j f l i)

def StageCoordinateProductBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    ∀ j f, Bounded2 ((g + 2) ^ 4) (stageProductPoly P 𝓛 D T j f)

def UnivariateRelationBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    ∀ i, Bounded2 ((g + 2) ^ 20) (tangentEquation (φ := φ) 𝓛 i)

def ClearedStageNumeratorBounds : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
    (∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a)) →
    (∀ a, Bounded2 ((g + 2) ^ 4) (unitFactorVariable (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, Bounded2 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        Bounded2 ((g + 2) ^ 4) (triangular (γ := 𝓛.γ) j f q)) →
    (∀ j f i, Bounded2 ((g + 2) ^ 4) (kindOneTerm (γ := 𝓛.γ) P j f i)) →
    (∀ f l, Bounded2 ((g + 2) ^ 4) (shiftedCoordPoly P 𝓛 f l)) →
    (∀ f l, Bounded2 ((g + 2) ^ 4) (inverseUnitPoly P 𝓛 f l)) →
        (∀ f, Bounded2 ((g + 2) ^ 4) (leadingCoordPowerPoly P 𝓛 e t f)) →
    (∀ j f l i, Bounded2 ((g + 2) ^ 4) (shapeNumeratorPoly P 𝓛 j f l i)) →
    (∀ j f, Bounded2 ((g + 2) ^ 4) (stageProductPoly P 𝓛 D T j f)) →
    (∀ j f i, Bounded2 ((g + 2) ^ 20) (entryNumeratorPoly P 𝓛 g j f i)) ∧
      ∀ o f, Bounded2 ((g + 2) ^ 20) (betaNumeratorPoly P 𝓛 D W T e t g o f)

def ComplementaryPowerCancellation : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def StageFactorEvaluation : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : Wiring s r φ) (c : γ → R)
  (x : SectionInputIndex s r φ → R) (z : SystemData2 s r φ R), (∀ l k, z.ν l k = evalParamsVars c x (tangentVariable l k)) →
    (∀ j l k, evalParamsVars c x (P.eventual_base_mem (genericRepresentatives (γ := γ)) j l k) = P.eventual_base_mem z j l k) ∧
      ∀ j, evalParamsVars c x (stageMinorDet (γ := γ) P j) = ((P.eventual_base_mem z j).submatrix finSumFinEquiv.symm id).det

def DependentJacobianSpecialization : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : RationalPolynomialData (Fin s) r)
  (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R),
    eval (fun l => evalParamsVars c x (coord2 l)) (jacobianDet9 fun i => subst c (𝓛.ρ i)) =
      evalParamsVars c x (jacobianDetPoly (φ := φ) 𝓛)

def DifferenceChartEquationEvaluation : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : RationalPolynomialData (Fin s) r)
  (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (z : SystemData2 s r φ R), (∀ l, z.x l = evalParamsVars c x (coord2 l)) →
    (∀ l k, z.ν l k = evalParamsVars c x (tangentVariable l k)) →
      ∀ i, differenceChartEquations (fun i => subst c (𝓛.ρ i)) z i = evalParamsVars c x (tangentEquation (φ := φ) 𝓛 i)

def StageRescalingIdentities : Prop := ComplementaryPowerCancellation → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1 → let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def ShapeDenominatorClearing : Prop := ComplementaryPowerCancellation → StageFactorEvaluation → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
      StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1 → let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.eventual_base_mem z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def StageDenominatorCancellation : Prop := ComplementaryPowerCancellation → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1 → let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.sideLength2 D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
            z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def StageFactorBoundsTransfer : Prop := ComplementaryPowerCancellation → StageFactorEvaluation → DependentJacobianSpecialization → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
  StageParameterHypotheses D W T θ e t g P 𝓛 →
  (∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ SectionInputIndex s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * evalParamsVars c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    P.HoldsOnWiringData z q' ∧ q' (eval z.x (jacobianDet9 fun i => subst c (𝓛.ρ i)))

def StageEntryPolynomialRepresentation : Prop := ComplementaryPowerCancellation → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  (∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a)) →
  (∀ j f i, Bounded2 ((g + 2) ^ 20) (entryNumeratorPoly P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ SectionInputIndex s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * evalParamsVars c x A
    P.allEntriesSatisfy (clearedRepresentatives P 𝓛 D W T e t g c x E) q

def StageInputReconstruction : Prop := ComplementaryPowerCancellation → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evalParamsVars c x (boundaryFactor P 𝓛 g) * E = 1 → let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * evalParamsVars c x (betaNumeratorPoly P 𝓛 D W T e t g j f) ∧
      ∀ i, P.variableAssignment z j f i = E * evalParamsVars c x (entryNumeratorPoly P 𝓛 g (j.getD 0) f i)

def SectionInputsOfAllEntries : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : Wiring s r φ) (z : SystemData2 s r φ F)
  (q : F → Prop), P.allEntriesSatisfy z q → ∀ l, q (tailCoords z l)

def StageDenominatorNonvanishing : Prop := StageFactorEvaluation → DependentJacobianSpecialization → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
      StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : SystemData2 s r φ F), P.HoldsOnWiringData z (· ≠ 0) →
    eval z.x (jacobianDet9 fun i => subst c (𝓛.ρ i)) ≠ 0 → evalParamsVars c (tailCoords z) (boundaryFactor P 𝓛 g) ≠ 0

def ClearedEvaluationBound : Prop := ComplementaryPowerCancellation → StageFactorEvaluation → DependentJacobianSpecialization → StageDenominatorNonvanishing →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
  StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : SystemData2 s r φ F), P.AdmissibleScale z D W T e t →
      P.HoldsOnWiringData z (· ≠ 0) →
    eval z.x (jacobianDet9 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := evalParamsVars c (tailCoords z); let δ := ev (boundaryFactor P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inl (.inl o)))) / δ =
          P.variableAssignment z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inl (.inr l)))) / δ =
          P.variableAssignment z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inr (none, i)))) / δ =
          P.variableAssignment z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (entryNumeratorPoly P 𝓛 g j f (.inr o)) / δ = P.variableAssignment z j f (.inr o)) ∧
      ∀ o, ev (betaNumeratorPoly P 𝓛 D W T e t g o f) / δ = z.β o f

def CoordinateQuotientBound : Prop := ComplementaryPowerCancellation → StageFactorEvaluation → DependentJacobianSpecialization → StageDenominatorNonvanishing →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
  StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : SystemData2 s r φ F), P.AdmissibleScale z D W T e t →
      P.HoldsOnWiringData z (· ≠ 0) →
    eval z.x (jacobianDet9 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := evalParamsVars c (tailCoords z); let δ := ev (boundaryFactor P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections

theorem assemble_polynomial_parametrization (hcard : SectionInputCardBound) (hfb : ComplementaryPowerProductBound)
    (hUpperBound7 : StageFactorPolynomialBound) (hdb : ClearedNumeratorBound) (hln : ShapeMonomialBound)
    (hComparison5 : ShapeCoordinateNumeratorBound) (hgn : StageCoordinateProductBound) (hFinalBound11 : UnivariateRelationBound) (hEntryAux : ClearedStageNumeratorBounds)
    (hfe : ComplementaryPowerCancellation) (hfr : StageFactorEvaluation) (hJacobianSpec : DependentJacobianSpecialization) (hChartEval : DifferenceChartEquationEvaluation)
    (hul : StageRescalingIdentities) (huf : ShapeDenominatorClearing) (hDenomCancel : StageDenominatorCancellation)
    (hFactorTransfer : StageFactorBoundsTransfer) (hEntryBounds : StageEntryPolynomialRepresentation) (hReconstruct : StageInputReconstruction) (hfp : SectionInputsOfAllEntries)
    (hfd : StageDenominatorNonvanishing) (hfl : ClearedEvaluationBound) (hfc : CoordinateQuotientBound) : ParametrizationFromPolynomialBounds := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have hData : StageParameterHypotheses D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, hBound⟩ := hdb hL hfb hUpperBound7 s r D W T θ e t g φ P 𝓛 hData
  obtain ⟨-, -, hu, hv, hTriangle, hMemRadical, hloc, hinv, productConfig⟩ := hln hL s r D W T θ e t g φ P 𝓛 hData
  obtain ⟨hLower, hUpper⟩ := hEntryAux s r D W T θ e t g φ P 𝓛 hBound hu hv hTriangle hMemRadical hloc hinv productConfig
    (hComparison5 hL s r D W T θ e t g φ P 𝓛 hData) (hgn hL s r D W T θ e t g φ P 𝓛 hData)
  refine ⟨SectionInputIndex s r φ, inferInstance, basis2 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => hLower _ _ _, fun j f => hUpper _ _, hFinalBound11 hL s r D W T θ e t g φ P 𝓛 hData⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 hData R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 hData R c x E hE
    have hEst := hDenomCancel hfe s r D W T θ e t g φ P 𝓛 hData R c x E hE
    have hu' := hFactorTransfer hfe hfr hJacobianSpec s r D W T θ e t g φ P 𝓛 hData hBound R c x E hE
    refine ⟨clearedRepresentatives P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        hEst f j⟩⟩⟩, hu'.1, hu'.2,
      hEntryBounds hfe s r D W T θ e t g φ P 𝓛 hData hBound hLower R c x E hE,
      hReconstruct hfe s r D W T θ e t g φ P 𝓛 hData R c x E hE,
      hChartEval s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU hzMem hE
    have hδ := hfd hfr hJacobianSpec s r D W T θ e t g φ P 𝓛 hData F c z hU hzMem
    have hResult := hfl hfe hfr hJacobianSpec hfd s r D W T θ e t g φ P 𝓛 hData F c z hF hU hzMem
    have hcol := hfc hfe hfr hJacobianSpec hfd s r D W T θ e t g φ P 𝓛 hData F c z hF hU hzMem
    refine ⟨tailCoords z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(hResult (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (hChartEval s r φ F 𝓛 c (tailCoords z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (hResult (j.getD 0) f).1 o
      · exact (hResult (j.getD 0) f).2.1 l
      · exact (hResult (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (hResult (j.getD 0) f).2.2.2.1 o
    · simp [coord2, tailCoords, evalParamsVars]
    · simp [tangentVariable, tailCoords, evalParamsVars]

end ArithmeticCore.FixedDegree2

end
