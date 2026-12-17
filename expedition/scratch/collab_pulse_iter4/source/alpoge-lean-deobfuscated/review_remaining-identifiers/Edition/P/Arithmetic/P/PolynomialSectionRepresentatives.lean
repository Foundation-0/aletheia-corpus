/- Reading edition
Constructs polynomial representatives for adapted rescaling coordinates and stage factors
using a common denominator, triangular matrices, adjugates and the equations of a rational
tangent system.
-/

import P.Arithmetic.S.StageChainSmallTangentRelations

noncomputable section
namespace ArithmeticCore.FixedDegree2.Indices2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Main7.SubstMap (subst)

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
    (jacobian5 fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def stageFactorPoly (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) : FactorIndex s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim coord2 <| Sum.elim unitFactorVariable <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => stageMinorDet P j) <| Sum.elim (fun q => triangular q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => jacobianDetPoly 𝓛

def weight13 (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def exists_shift_large_norm_denominator [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, stageFactorPoly P 𝓛 i ^ weight13 g

def scaledPoly [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ) (k : FactorIndex s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, stageFactorPoly P 𝓛 i ^ (weight13 g - k i)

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
  (∏ l, coord2 l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, triangular j f (i, i)) ^ (T - 2 * P.y j - 1)
def leadingCoordPowerPoly (f : φ) : Poly 𝓛.γ s r φ :=
  coord2 P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def numeratorExponents (j : Fin (s + 1)) (f : φ) : FactorIndex s r φ → ℕ :=
  of_single (unitFactorIndex (P.shape f).real) 1 + ∑ i, of_single (radialFactorIndex j f i) 1
def stageExponents (j : Fin (s + 1)) (f : φ) : FactorIndex s r φ → ℕ :=
  of_single (unitFactorIndex (P.shape f).real) ((P.shape f).kindExponent D W) +
    if (P.shape f).real then of_single sizeFactorIndex (P.G j) else 0

def entryNumeratorPoly (j : Fin (s + 1)) (f : φ) : SystemVarIndex s r → Poly 𝓛.γ s r φ :=
  let fr := scaledPoly P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (unitFactorVariable κ.real)) fun l => fr (of_single (unitFactorIndex κ.real) (κ.e l).toNat)
      (shiftedCoordPoly P 𝓛 f l))
    (fun l => fr (of_single (coordFactorIndex l) 1 + of_single (unitFactorIndex κ.real) (-κ.e l).toNat) (inverseUnitPoly P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (kindOneTerm P j f q.2)) fun l => fr (numeratorExponents P j f) (shapeNumeratorPoly P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (triangular j f q)

def betaNumeratorPoly (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (scaledPoly P 𝓛 g 0 (leadingCoordPowerPoly P 𝓛 e t f)) fun j =>
    scaledPoly P 𝓛 g (stageExponents P D W j f) (stageProductPoly P 𝓛 D T j f)

open Classical in
def tangentEquation (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (coord2 l * tangentVariable l a)

def basis2 : IsBasis2 𝓛.γ (SectionInputIndex s r φ) (SystemVarIndex s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) :=
  ⟨exists_shift_large_norm_denominator P 𝓛 g, fun o f => entryNumeratorPoly P 𝓛 g (o.getD 0) f, fun o f => betaNumeratorPoly P 𝓛 D W T e t g o f,
    tangentEquation 𝓛⟩

def clearedRepresentatives {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R) : SystemData2 s r φ R :=
  let ev := evaluationHom2 c x
  ⟨fun l => ev (coord2 l), fun l k => ev (tangentVariable l k), fun a => ev (unitFactorVariable a), fun a => ev (size a),
    fun f l => E * ev (entryNumeratorPoly P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (entryNumeratorPoly P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (triangular j f q), fun o f => E * ev (betaNumeratorPoly P 𝓛 D W T e t g o f)⟩
end Values

def tailCoords {F : Type} (z : SystemData2 s r φ F) : SectionInputIndex s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end ArithmeticCore.FixedDegree2.Indices2
