/- Reading edition
Defines the endomorphism ring, Legendre-normalised coordinates, relation modules, ranks
and transcendence invariants for points on a complex elliptic curve, then assembles
imported hypotheses to derive the rank bound for algebraic sequences.
-/

import Mathlib
import P.AdditionalResults.M.ModularZilberPinkProofSkeleton
import P.AdditionalResults.L.LegendreCurvePrimeIdealDefect
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticZilberPink

open Filter NumberField IsDedekindDomain ModularUnlikelyIntersections CyclicIsogenyBounds
open ModularFiniteness.Z (hyp)
open TorusUnlikelyIntersections (rangeTrDeg intStep germTrDeg2 degree4 totalAffineHeight)

noncomputable section

variable (E : LegendreCurve)

def endomorphismRing2 : Subring ℂ where
  carrier := {α | ∀ w ∈ E.L.lattice, α * w ∈ E.L.lattice}
  mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha w hw => by rw [neg_mul]; exact neg_mem (ha w hw)

def latticeSubmodule : Submodule (endomorphismRing2 E) ℂ where
  carrier := E.L.lattice
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem E.L.lattice
  smul_mem' := fun c _ hx => c.2 _ hx

abbrev baseMultiplicity : Type := ℂ ⧸ latticeSubmodule E

variable {E}

open Classical in
def xCoord3 (P : baseMultiplicity E) : ℂ := if P = 0 then 0 else shiftedWeierstrassX3 E (Quotient.out P)
open Classical in
def yCoord2 (P : baseMultiplicity E) : ℂ := if P = 0 then 0 else weierstrassY3 E (Quotient.out P)
def co {ι : Type} (P : ι → baseMultiplicity E) : ι ⊕ ι → ℂ := Sum.elim (fun i => xCoord3 (P i)) fun i => yCoord2 (P i)
def linearCombination7 {ι : Type} [Fintype ι] (a : ι → endomorphismRing2 E) (P : ι → baseMultiplicity E) : baseMultiplicity E := ∑ i, a i • P i
def combineRows {ι κ : Type} [Fintype ι] (b : κ → ι → endomorphismRing2 E) (P : ι → baseMultiplicity E) : κ → baseMultiplicity E := fun l => linearCombination7 (b l) P
def CoordsIn (F : Set ℂ) (Q : baseMultiplicity E) : Prop := xCoord3 Q ∈ F ∧ yCoord2 Q ∈ F
def IsAlgebraicPoint (Q : baseMultiplicity E) : Prop := IsAlgebraic ℚ (xCoord3 Q) ∧ IsAlgebraic ℚ (yCoord2 Q)
def pointRelationSpan {ι : Type} [Fintype ι] (P : ι → baseMultiplicity E) : Submodule (endomorphismRing2 E) (ι → endomorphismRing2 E) :=
  Submodule.span (endomorphismRing2 E) {a | linearCombination7 a P = 0}
def fieldRelations (F : Set ℂ) {ι : Type} [Fintype ι] (P : ι → baseMultiplicity E) : Submodule (endomorphismRing2 E) (ι → endomorphismRing2 E) :=
  Submodule.span (endomorphismRing2 E) {a | CoordsIn F (linearCombination7 a P)}
def algebraicRelations {ι : Type} [Fintype ι] (P : ι → baseMultiplicity E) : Submodule (endomorphismRing2 E) (ι → endomorphismRing2 E) :=
  Submodule.span (endomorphismRing2 E) {a | IsAlgebraicPoint (linearCombination7 a P)}
def eventualRelationLattice {ι : Type} [Fintype ι] (P : ℕ → ι → baseMultiplicity E) : Submodule (endomorphismRing2 E) (ι → endomorphismRing2 E) :=
  Submodule.span (endomorphismRing2 E) {a | ∀ᶠ m in hyp, linearCombination7 a (P m) = 0}
def eventualConstantRelationLattice {ι : Type} [Fintype ι] (P : ℕ → ι → baseMultiplicity E) : Submodule (endomorphismRing2 E) (ι → endomorphismRing2 E) :=
  Submodule.span (endomorphismRing2 E) {a | ∀ᶠ m in hyp, IsAlgebraicPoint (linearCombination7 a (P m))}
abbrev hBoundAux6 {ι : Type} (L : Submodule (endomorphismRing2 E) (ι → endomorphismRing2 E)) : ℕ := Module.finrank (endomorphismRing2 E) L
def latticeSpan (C : IntermediateField AlgNumbers ℂ) {ι : Type} (L : Submodule (endomorphismRing2 E) (ι → endomorphismRing2 E)) :
    Submodule C (ι → ℂ) :=
  Submodule.span C ((fun (a : ι → endomorphismRing2 E) (i : ι) => (a i : ℂ)) '' (L : Set (ι → endomorphismRing2 E)))
def CoeffsBounded {ι : Type} (a : ι → endomorphismRing2 E) (S : ℝ) : Prop := ∀ i, ‖(a i : ℂ)‖ ≤ S
def noSmallOrthogonalVector {ι : Type} [Fintype ι] (P : ι → baseMultiplicity E) (S : ℝ) : Prop :=
  ∀ e : ι → endomorphismRing2 E, CoeffsBounded e S → (∀ a ∈ pointRelationSpan P, a ⬝ᵥ e = 0) → e = 0
def germTrDeg {ι : Type} (P : ℕ → ι → baseMultiplicity E) : ℕ := rangeTrDeg ℚ (intStep fun m => co (P m))
def logDeriv2 (δ : ℂ → ℂ) (P : baseMultiplicity E) : ℂ := δ (xCoord3 P) / yCoord2 P
def norm2 (P : baseMultiplicity E) : ℝ := Real.sqrt (limUnder atTop fun k : ℕ => affineHeight2 (xCoord3 ((2 ^ k : ℕ) • P)) / 4 ^ k)
def totalHeight {ι : Type} [Fintype ι] (P : ι → baseMultiplicity E) : ℝ := ∑ i, norm2 (P i)

def FinSumIndex (E : LegendreCurve) {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ i, IsAlgebraic ℚ (κ i)) ∧ E.l ∈ Set.range κ ∧ ∃ (ρ : endomorphismRing2 E) (A B : Polynomial ℂ), ρ ≠ 0 ∧ IsCoprime A B ∧
    (ρ : ℂ) ∈ Set.range κ ∧ (∀ i, A.coeff i ∈ Set.range κ ∧ B.coeff i ∈ Set.range κ) ∧
    (∀ α : endomorphismRing2 E, ∃ u v : ℤ, α = u + v * ρ ∧ ((ρ : ℂ).im = 0 → v = 0)) ∧ ∀ P : baseMultiplicity E, P ≠ 0 →
      (ρ • P = 0 ↔ B.eval (xCoord3 P) = 0) ∧ (ρ • P ≠ 0 → xCoord3 (ρ • P) * B.eval (xCoord3 P) = A.eval (xCoord3 P) ∧
        ρ * yCoord2 (ρ • P) * B.eval (xCoord3 P) ^ 2 =
          yCoord2 P * (Polynomial.derivative A * B - A * Polynomial.derivative B).eval (xCoord3 P))

abbrev hG7 {s : ℕ} (κ : Fin s → ℂ) : Type := ℂ ≃ₐ[IntermediateField.adjoin ℚ (Set.range κ)] ℂ

open Classical in
def act2 (σ : ℂ → ℂ) (P : baseMultiplicity E) : baseMultiplicity E :=
  if h : ∃ Q : baseMultiplicity E, (Q = 0 ↔ P = 0) ∧ xCoord3 Q = σ (xCoord3 P) ∧ yCoord2 Q = σ (yCoord2 P) then h.choose else 0
def mapPoints2 {ι : Type} (σ : ℂ → ℂ) (P : ι → baseMultiplicity E) : ι → baseMultiplicity E := fun i => act2 σ (P i)
def fieldDegree {s : ℕ} (κ : Fin s → ℂ) {ι : Type} (P : ι → baseMultiplicity E) : ℕ := degree4 (Sum.elim κ (co P))

variable (E)

open Classical in
def WeierstrassStructure : Prop :=
  (∀ z : ℂ, z ∉ E.L.lattice → xCoord3 (Submodule.Quotient.mk z : baseMultiplicity E) = shiftedWeierstrassX3 E z ∧
    yCoord2 (Submodule.Quotient.mk z : baseMultiplicity E) = weierstrassY3 E z) ∧
  (∀ P : baseMultiplicity E, yCoord2 P ^ 2 = xCoord3 P * (xCoord3 P - 1) * (xCoord3 P - E.l) ∧ (yCoord2 P = 0 ↔ (2 : ℕ) • P = 0) ∧
    xCoord3 (-P) = xCoord3 P ∧ yCoord2 (-P) = -yCoord2 P) ∧
  (∀ P Q : baseMultiplicity E, P ≠ 0 → Q ≠ 0 → xCoord3 P = xCoord3 Q → yCoord2 P = yCoord2 Q → P = Q) ∧
  (∀ x y : ℂ, y ^ 2 = x * (x - 1) * (x - E.l) → ∃ P : baseMultiplicity E, P ≠ 0 ∧ xCoord3 P = x ∧ yCoord2 P = y) ∧
  (∃ e : baseMultiplicity E ≃+ (legendreCurveAt E.l).toAffine.Point, ∀ P, pointX2 (e P) = xCoord3 P ∧ CyclicIsogenyBounds.F.hInvLogMulLe (e P) = yCoord2 P) ∧
  (∀ r : ℕ, 0 < r → {P : baseMultiplicity E | r • P = 0}.Finite ∧ {P : baseMultiplicity E | r • P = 0}.ncard = r ^ 2 ∧
    ∀ P : baseMultiplicity E, r • P = 0 → IsAlgebraicPoint P)

def hPowLe14 : Prop :=
  Module.Finite ℤ (endomorphismRing2 E) ∧ IsNoetherianRing (endomorphismRing2 E) ∧
  (∀ α : endomorphismRing2 E, IsAlgebraic ℚ (α : ℂ) ∧ (α ≠ 0 → 1 ≤ ‖(α : ℂ)‖) ∧ ∃ (β : endomorphismRing2 E) (N : ℕ),
    (β : ℂ) = starRingEnd ℂ α ∧ β * α = N) ∧ (∀ S : ℝ, {α : endomorphismRing2 E | ‖(α : ℂ)‖ ≤ S}.Finite) ∧
  (∃ c : ℝ, ∀ u v : ℤ, |(u : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖ ∧ |(v : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖) ∧
  ∃ c : ℝ, ∀ (n Q : ℕ) (a : Fin n → endomorphismRing2 E) (hJCastNonneg : Fin n), 1 ≤ Q → a hJCastNonneg ≠ 0 → CoeffsBounded a ‖(a hJCastNonneg : ℂ)‖ →
    ∃ (u : ℕ) (b : Fin n → endomorphismRing2 E), b hJCastNonneg ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ CoeffsBounded b (c * (Q : ℝ) ^ (2 * n)) ∧
      CoeffsBounded (a hJCastNonneg • b - (u : endomorphismRing2 E) • a) (c * ‖(a hJCastNonneg : ℂ)‖ / Q)

def HasAdmissibleParameters : Prop := ∃ (s : ℕ) (κ : Fin s → ℂ), FinSumIndex E κ

def domainAutomorphismProperties : Prop :=
  (∀ (ι : Type) [Fintype ι] (u v : ι → ℂ), (∀ G : MvPolynomial ι ℤ,
    MvPolynomial.aeval u G = 0 ↔ MvPolynomial.aeval v G = 0) → ∃ σ : ℂ ≃+* ℂ, ∀ i, σ (u i) = v i) ∧
  (∀ (C A F : Type) [Field C] [CommRing A] [Field F] [CharZero C] [Algebra C A] [Algebra C F]
    [Algebra A F] [IsScalarTower C A F], Function.Injective (algebraMap A F) → ∀ D : Derivation C A F,
      ∃ D' : Derivation C F F, ∀ a, D' (algebraMap A F a) = D a) ∧
  ∃ θ : ModularFiniteness.Z.Germs ℂ ≃+* ℂ, ∀ c : ℂ, IsAlgebraic ℚ c → θ (ModularFiniteness.Z.constGerm c) = c

def GaloisCompatibility2 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ σ : ℂ →+* ℂ, (∀ i, σ (κ i) = κ i) → ∀ (P Q : baseMultiplicity E) (α : endomorphismRing2 E), (act2 σ P = 0 ↔ P = 0) ∧
    xCoord3 (act2 σ P) = σ (xCoord3 P) ∧ yCoord2 (act2 σ P) = σ (yCoord2 P) ∧ act2 σ (P + Q) = act2 σ P + act2 σ Q ∧
    act2 σ (α • P) = α • act2 σ P) ∧
  (∀ (σ τ : hG7 κ) (P : baseMultiplicity E), act2 (σ * τ : hG7 κ) P = act2 σ (act2 τ P) ∧ act2 (1 : hG7 κ) P = P) ∧
  (∀ F : Subfield ℂ, (∀ i, κ i ∈ F) → ∀ (P Q : baseMultiplicity E) (α : endomorphismRing2 E), CoordsIn F (0 : baseMultiplicity E) ∧ (CoordsIn F P →
    CoordsIn F (α • P) ∧ (CoordsIn F Q → CoordsIn F (P + Q))) ∧ (α ≠ 0 → CoordsIn F (α • P) →
      IsAlgebraic F (xCoord3 P) ∧ IsAlgebraic F (yCoord2 P))) ∧
  (∀ (ι : Type) [Fintype ι], (∀ (P : ι → baseMultiplicity E) (a : ι → endomorphismRing2 E), (a ∈ pointRelationSpan P ↔ linearCombination7 a P = 0) ∧
      (a ∈ algebraicRelations P ↔ IsAlgebraicPoint (linearCombination7 a P)) ∧ ∀ C : IntermediateField AlgNumbers ℂ, a ∈ fieldRelations C P ↔ CoordsIn C (linearCombination7 a P)) ∧
    ∀ P : ℕ → ι → baseMultiplicity E, (∀ a, a ∈ eventualRelationLattice P ↔ ∀ᶠ m in hyp, linearCombination7 a (P m) = 0) ∧
      (∀ a, a ∈ eventualConstantRelationLattice P ↔ ∀ᶠ m in hyp, IsAlgebraicPoint (linearCombination7 a (P m))) ∧ (∀ᶠ m in hyp, eventualRelationLattice P ≤ pointRelationSpan (P m)) ∧
      ∀ᶠ m in hyp, eventualConstantRelationLattice P ≤ algebraicRelations (P m)) ∧
  ∀ (ι : Type) [Fintype ι] (P : ι → baseMultiplicity E), (∀ i, IsAlgebraicPoint (P i)) →
    (Set.range fun σ : hG7 κ => mapPoints2 σ P).Finite ∧ 1 ≤ fieldDegree κ P ∧
    (Set.range fun σ : hG7 κ => mapPoints2 σ P).ncard * degree4 κ = fieldDegree κ P ∧
    ∀ σ : hG7 κ, pointRelationSpan (mapPoints2 σ P) = pointRelationSpan P ∧ fieldDegree κ (mapPoints2 σ P) = fieldDegree κ P ∧ ∀ i, IsAlgebraicPoint (mapPoints2 σ P i)

def boundedRepresentatives {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (S : ℕ) (a : ι → endomorphismRing2 E) (P P' : ι → baseMultiplicity E), 2 ≤ S → CoeffsBounded a S →
    (∀ i, P i = 0 ↔ P' i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, CyclicIsogenyBounds.G.KernelTestBounds G (S ^ c) →
      (MvPolynomial.aeval (Sum.elim κ (co P)) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co P')) G = 0)) →
    (linearCombination7 a P = 0 ↔ linearCombination7 a P' = 0) ∧ ∃ X Y Z : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ,
      CyclicIsogenyBounds.G.KernelTestBounds X (S ^ c) ∧ CyclicIsogenyBounds.G.KernelTestBounds Y (S ^ c) ∧ CyclicIsogenyBounds.G.KernelTestBounds Z (S ^ c) ∧ ∀ U ∈ ({P, P'} : Set (ι → baseMultiplicity E)),
        MvPolynomial.aeval (Sum.elim κ (co U)) Z ≠ 0 ∧
        xCoord3 (linearCombination7 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) X ∧
        yCoord2 (linearCombination7 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) Y

def HasUltrapowerLift : Prop :=
  ∃ (θ : ModularFiniteness.Z.Germs ℂ ≃+* ℂ) (hat : (ℕ → baseMultiplicity E) →ₗ[endomorphismRing2 E] baseMultiplicity E),
    (∀ c : ℂ, IsAlgebraic ℚ c → θ (ModularFiniteness.Z.constGerm c) = c) ∧ ∀ Q : ℕ → baseMultiplicity E,
      (hat Q = 0 ↔ ∀ᶠ m in hyp, Q m = 0) ∧ xCoord3 (hat Q) = θ (Germ.ofFun fun m => xCoord3 (Q m)) ∧
        yCoord2 (hat Q) = θ (Germ.ofFun fun m => yCoord2 (Q m))

def DerivationProperties : Prop :=
  ∀ (C : IntermediateField AlgNumbers ℂ) (δ δ' : Derivation C ℂ ℂ) (P Q : baseMultiplicity E) (α : endomorphismRing2 E),
    logDeriv2 δ (P + Q) = logDeriv2 δ P + logDeriv2 δ Q ∧ logDeriv2 δ (α • P) = α * logDeriv2 δ P ∧ δ (xCoord3 P) = logDeriv2 δ P * yCoord2 P ∧
      logDeriv2 (⁅δ, δ'⁆ : Derivation C ℂ ℂ) P = δ (logDeriv2 δ' P) - δ' (logDeriv2 δ P)

def LogDerivativeRigidity : Prop :=
  ∀ (C : IntermediateField AlgNumbers ℂ) (δ : Derivation C ℂ ℂ) (P : baseMultiplicity E), δ (xCoord3 P) ≠ 0 →
    (∀ Q : baseMultiplicity E, CoordsIn (IntermediateField.adjoin C {xCoord3 P, yCoord2 P}) Q → ∃ α : endomorphismRing2 E, logDeriv2 δ Q = α * logDeriv2 δ P) ∧
    ∀ w ∈ IntermediateField.adjoin C {xCoord3 P, yCoord2 P}, ∀ c ∈ C, δ w = c * logDeriv2 δ P → c = 0

def uniformHeightOrSubspace {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ (∀ P Q : baseMultiplicity E, IsAlgebraicPoint P → IsAlgebraicPoint Q → norm2 (P + Q) ≤ norm2 P + norm2 Q ∧
    (∀ k : ℤ, norm2 (k • P) = |(k : ℝ)| * norm2 P) ∧ (∀ α : endomorphismRing2 E, norm2 (α • P) ≤ c * ‖(α : ℂ)‖ * norm2 P) ∧
    |norm2 P ^ 2 - affineHeight2 (xCoord3 P)| ≤ c ∧ affineHeight2 (yCoord2 P) ≤ 2 * affineHeight2 (xCoord3 P) + c ∧ ∀ σ : hG7 κ, norm2 (act2 σ P) = norm2 P) ∧
    ∀ (n Q : ℕ) (y : Fin n → baseMultiplicity E) (a : Fin n → endomorphismRing2 E), (∀ i, IsAlgebraicPoint (y i)) → 1 ≤ Q → a ≠ 0 → linearCombination7 a y = 0 →
      ∃ b : Fin n → endomorphismRing2 E, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ CoeffsBounded b (c * (Q : ℝ) ^ (2 * n)) ∧
        norm2 (linearCombination7 b y) ≤ c * totalHeight y / Q

def SmallTorsion {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℕ, ∀ (P : baseMultiplicity E) (d : ℕ), IsAlgebraicPoint P → fieldDegree κ ![P] ≤ d → norm2 P * ((d : ℝ) + 1) ^ c ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (d + 1) ^ c ∧ k • P = 0

def AdaptedPolynomialBasis : Prop :=
  ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (φ : F →+* ℂ)
    (l x y x' y' t : F) (Q Q' : baseMultiplicity E), φ l = E.l → v 2 = 1 → v l = 1 → v (1 - l) = 1 → Q ≠ 0 → Q' ≠ 0 →
    Q ≠ Q' → φ x = xCoord3 Q → φ y = yCoord2 Q → φ x' = xCoord3 Q' → φ y' = yCoord2 Q' → φ t = xCoord3 (Q' - Q) →
    ((v x ≤ 1 ∧ v (x' - x) < 1 ∧ v (y' - y) < 1) ∨ (1 < v x ∧ 1 < v x')) → 1 < v t

def hMonoParams : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule (endomorphismRing2 E) (ι → endomorphismRing2 E)),
    hBoundAux6 (B ⊔ L) + hBoundAux6 (B ⊓ L) = hBoundAux6 B + hBoundAux6 L ∧
    (∃ b : Fin (hBoundAux6 B) → ι → endomorphismRing2 E, LinearIndependent (endomorphismRing2 E) b ∧ (∀ l, b l ∈ B) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ a ∈ B, r • a ∈ Submodule.span (endomorphismRing2 E) (Set.range b)) ∧
    (∃ J : Finset ι, J.card + hBoundAux6 B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ hBoundAux6 B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → endomorphismRing2 E, r • a ∈ B) ∧
    ((∀ a ∈ L, ∃ q : endomorphismRing2 E, q ≠ 0 ∧ q • a ∈ B) → hBoundAux6 L ≤ hBoundAux6 B) ∧
    (∀ C : IntermediateField AlgNumbers ℂ, Module.finrank C (latticeSpan C B) = hBoundAux6 B) ∧
    ∀ (τ : Type) [Fintype τ] (a : τ → ι → endomorphismRing2 E),
      (∀ v ∈ L, ∃ q : endomorphismRing2 E, q ≠ 0 ∧ q • v ∈ Submodule.span (endomorphismRing2 E) (Set.range a)) →
      ∃ T : Finset τ, hBoundAux6 (B ⊔ L) ≤ T.card + hBoundAux6 B ∧ ∀ (C : IntermediateField AlgNumbers ℂ) (lam : τ → C),
        (∑ l ∈ T, lam l • fun i => (a l i : ℂ)) ∈ latticeSpan C B → ∀ l ∈ T, lam l = 0) ∧
  (∀ (k n : ℕ) (L : Submodule (endomorphismRing2 E) (Fin k × Fin n → endomorphismRing2 E)), ∃ rowSpaces : Fin k → Submodule (endomorphismRing2 E) (Fin n → endomorphismRing2 E),
    hBoundAux6 L = ∑ i, hBoundAux6 (rowSpaces i) ∧ ∀ i a, a ∈ rowSpaces i ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
  ∀ (n : ℕ) (L : Submodule (endomorphismRing2 E) (Fin n → endomorphismRing2 E)) (S : ℝ), 1 ≤ S →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ CoeffsBounded b S) →
    (∃ b : Fin n → Fin n → endomorphismRing2 E, (∀ l, b l ∈ L ∧ CoeffsBounded (b l) S) ∧
      ∀ v ∈ L, ∃ q : endomorphismRing2 E, q ≠ 0 ∧ q • v ∈ Submodule.span (endomorphismRing2 E) (Set.range b)) ∧
    (hBoundAux6 L < n → ∃ e : Fin n → endomorphismRing2 E, e ≠ 0 ∧ CoeffsBounded e (S ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

structure Base {s : ℕ} (κ : Fin s → ℂ) : Prop where
  ackermannBound2 : FinSumIndex E κ
  q0 : WeierstrassStructure E
  powBound3 : hPowLe14 E
  aut : domainAutomorphismProperties
  act : GaloisCompatibility2 E κ
  con : boundedRepresentatives E κ
  hat : HasUltrapowerLift E
  om : DerivationProperties E
  ht : uniformHeightOrSubspace E κ
  b2 : hMonoParams E

def AxLogarithmicRelation : Prop :=
  ∀ (C : IntermediateField AlgNumbers ℂ) [IsAlgClosed C] (ι : Type) [Fintype ι] (P : ι → baseMultiplicity E) (γ : ι → C) (w : ℂ),
    (∀ δ : Derivation C ℂ ℂ, δ w = ∑ i, (γ i : ℂ) * logDeriv2 δ (P i)) → (fun i => (γ i : ℂ)) ∈ latticeSpan C (fieldRelations C P)

def AxTranscendenceBound : Prop :=
  ∀ (C : IntermediateField AlgNumbers ℂ) [IsAlgClosed C] (ι L Z : Type) [Fintype ι] [Fintype L] [Fintype Z]
    (Δ : Set (Derivation C ℂ ℂ)) (P : ι → baseMultiplicity E) (c : L → ι → C) (w : L → ℂ) (D : Z → Derivation C ℂ ℂ)
    (finiteIndex : Z → ι), (∀ f : ℂ, (∀ δ ∈ Δ, δ f = 0) → f ∈ C) →
    (∀ lam : L → C, (∑ l, lam l • fun i => (c l i : ℂ)) ∈ latticeSpan C (fieldRelations C P) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, (c l i : ℂ) * logDeriv2 δ (P i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (xCoord3 (P (finiteIndex k'))) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ rangeTrDeg C (Sum.elim (co P) w)

def GermRankTrDegBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → baseMultiplicity E),
    ∀ᶠ m in hyp, hBoundAux6 (algebraicRelations (P m)) + rangeTrDeg AlgNumbers (co (P m)) ≤ hBoundAux6 (eventualConstantRelationLattice P) + germTrDeg2 AlgNumbers fun m => co (P m)

def UnlikelyIntersectionBound (n : ℕ) : Prop :=
  ∀ P : ℕ → Fin n → baseMultiplicity E, (∀ m i, IsAlgebraicPoint (P m i)) → eventualRelationLattice P = ⊥ → ∀ᶠ m in hyp, hBoundAux6 (pointRelationSpan (P m)) ≤ germTrDeg P

variable {E}

def errorSubspace {n : ℕ} (P : ℕ → Fin n → baseMultiplicity E) : Prop :=
  0 < n ∧ (∀ m i, IsAlgebraicPoint (P m i)) ∧ eventualRelationLattice P = ⊥ ∧ ∀ (k : ℕ) (b : Fin k → Fin n → endomorphismRing2 E), k < n →
    LinearIndependent (endomorphismRing2 E) b → ∀ᶠ m in hyp, germTrDeg P + k <
      germTrDeg (fun m => combineRows b (P m)) + hBoundAux6 (Submodule.span (endomorphismRing2 E) (Set.range b) ⊔ pointRelationSpan (P m))

def HasBoundedAlgCoords {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → baseMultiplicity E) (m : ℕ) : ℕ := fieldDegree κ (P m) + 2

def IsSpecialApproximant {n : ℕ} (P η : Fin n → baseMultiplicity E) : Prop :=
  hBoundAux6 (algebraicRelations η) < n ∧ hBoundAux6 (algebraicRelations η ⊔ pointRelationSpan P) ≤ hBoundAux6 (algebraicRelations η) + rangeTrDeg AlgNumbers (co η) ∧ ∀ b ∈ algebraicRelations η, linearCombination7 b η = linearCombination7 b P

def HasConjugateSpecialization2 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → baseMultiplicity E) : Prop :=
  ∃ (σ : ℕ → hG7 κ) (η : ℕ → Fin n → baseMultiplicity E),
    (∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (co (P m)) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (co (η m)) G = 0) ∧ ∀ᶠ m in hyp, IsSpecialApproximant (mapPoints2 (σ m) (P m)) (η m)

def HasAnalyticArcAt {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (a : Fin c → Fin k → ℂ) (p : Fin k → ℂ) : Prop :=
  ∃ (d : ℂ → Fin c × Fin e → ℂ) (ζ : ℂ → Fin k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ t in nhds (0 : ℂ), ζ t = p) ∧
    (∀ᶠ t in nhds (0 : ℂ), ζ t ∈ Z ∧ ∀ l, ∑ j, a l j * ζ t j = ∑ r, β r * d t (l, r)) ∧
    ∀ u u' : Fin c × Fin e, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval ![d t u, d t u'] H = 0

def IsLocallyAnalytic {k : ℕ} (Z : Set (Fin k → ℂ)) : Prop :=
  ∀ p : Fin k → ℂ, ∃ (N : ℕ) (F : Fin N → (Fin k → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (F i) p) ∧
    ∀ᶠ ζ in nhds p, ζ ∈ Z → (∀ i, F i ζ = 0) ∧ ∀ᶠ ζ' in nhds ζ, (∀ i, F i ζ' = 0) → ζ' ∈ Z

def ManyPointsGiveArc : Prop :=
  ∀ (k c e : ℕ) (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ ε : ℝ), IsLocallyAnalytic Z → 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ,
    1 ≤ T → ∀ (a : Fin c → Fin k → ℂ) (CellAssignment : Finset (Fin k → ℂ)),
      (∀ ζ ∈ CellAssignment, ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ ∃ d : Fin c × Fin e → ℤ, (∀ u, |(d u : ℝ)| ≤ T) ∧
        ∀ l, ∑ j, a l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)) →
      c0 * T ^ ε < (CellAssignment.card : ℝ) → ∃ p ∈ CellAssignment, HasAnalyticArcAt Z β a p

variable (E)

def zeroLocus5 {n : ℕ} (generators6 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) : Set (Fin n → ℂ) :=
  {ζ | (∀ i, ζ i ∉ E.L.lattice) ∧ ∀ G ∈ generators6,
    MvPolynomial.aeval (Sum.elim (fun i => shiftedWeierstrassX3 E (ζ i)) fun i => weierstrassY3 E (ζ i)) G = 0}

def hSqLeCube : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E), (∀ k < n, UnlikelyIntersectionBound E k) → (∀ m i, IsAlgebraicPoint (P m i)) → eventualRelationLattice P = ⊥ →
    (∀ᶠ m in hyp, germTrDeg P < hBoundAux6 (pointRelationSpan (P m))) → errorSubspace P

def ConjugationEstimates {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E), errorSubspace P → (∀ σ : ℕ → hG7 κ, errorSubspace fun m => mapPoints2 (σ m) (P m)) ∧
    ∀ S : ℝ, ∀ᶠ m in hyp, noSmallOrthogonalVector (P m) S) ∧
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P P' : ℕ → ι → baseMultiplicity E) (b : τ → ι → endomorphismRing2 E),
    (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ P' m i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp,
      MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co (P' m))) G = 0) →
      germTrDeg (fun m => combineRows b (P m)) = germTrDeg (fun m => combineRows b (P' m)) ∧ germTrDeg P = germTrDeg P' ∧
        germTrDeg (fun m => combineRows b (P m)) ≤ germTrDeg P

def PointMorphisms : Prop := ∀ (n : ℕ) (generators6 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)), IsLocallyAnalytic (zeroLocus5 E generators6)

def hTwoLeC : Prop :=
  ∀ (n c : ℕ) (generators6 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) (a : Fin c → Fin n → endomorphismRing2 E) (p : Fin n → ℂ),
    HasAnalyticArcAt (zeroLocus5 E generators6) ![E.L.ω₁, E.L.ω₂] (fun l j => (a l j : ℂ)) p →
    (∀ i, IsAlgebraicPoint (Submodule.Quotient.mk (p i) : baseMultiplicity E)) →
    (∀ v ∈ pointRelationSpan fun i => (Submodule.Quotient.mk (p i) : baseMultiplicity E),
      ∃ q : endomorphismRing2 E, q ≠ 0 ∧ q • v ∈ Submodule.span (endomorphismRing2 E) (Set.range a)) →
      ∃ η : Fin n → baseMultiplicity E, (∀ G ∈ generators6, MvPolynomial.aeval (co η) G = 0) ∧
        IsSpecialApproximant (fun i => (Submodule.Quotient.mk (p i) : baseMultiplicity E)) η

def FieldEmbeddingTransfer {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E), errorSubspace P → (∃ j : ℕ, ∀ᶠ m in hyp, totalHeight (P m) ≤ (HasBoundedAlgCoords κ P m : ℝ) ^ j) → HasConjugateSpecialization2 κ P
def DiagonalAbsoluteValueEstimates {s : ℕ} (κ : Fin s → ℂ) : Prop := ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E), errorSubspace P → HasConjugateSpecialization2 κ P → False

variable {E}

def ConjugateSeparated {s n : ℕ} (κ : Fin s → ℂ) (u : Fin n → baseMultiplicity E) (θ : ℝ) : Prop :=
  ∀ σ : hG7 κ, mapPoints2 σ u ≠ u → ∃ b : Fin n → endomorphismRing2 E, linearCombination7 b (mapPoints2 σ u - u) ≠ 0 ∧ norm2 (linearCombination7 b (mapPoints2 σ u - u)) ≤ θ

def Invariant2 {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → baseMultiplicity E) (Y : ℝ) : Set (hG7 κ) :=
  {σ | (∀ τ : hG7 κ, mapPoints2 σ (mapPoints2 τ u) = mapPoints2 τ u) ∧ ∀ τ τ' : hG7 κ,
    (∀ k, norm2 (act2 τ (P k) - act2 τ' (P k)) ≤ Y) → mapPoints2 σ (mapPoints2 τ P - mapPoints2 τ' P) = mapPoints2 τ P - mapPoints2 τ' P}

def IsInvariantFamily {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → baseMultiplicity E) (Y : ℝ) : Set (Fin n → baseMultiplicity E) :=
  (fun σ : hG7 κ => mapPoints2 σ P) '' Invariant2 κ P u Y

def ComplexSubfield {s n : ℕ} (κ : Fin s → ℂ) (P : Fin n → baseMultiplicity E) (B : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* ℂ), (∀ i, Sum.elim κ (co P) i ∈ Set.range φ) ∧
    Module.finrank ℚ K = fieldDegree κ P ∧ normalizedLogDiscriminant K ≤ B

def Proj {n : ℕ} (P : ℕ → Fin n → baseMultiplicity E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → endomorphismRing2 E) : Prop :=
  ∃ hJCastNonneg : ℕ, ∀ᶠ m in hyp, (∀ l, CoeffsBounded (A m l) ((X m : ℝ) ^ hJCastNonneg)) ∧
    ∃ q : endomorphismRing2 E, q ≠ 0 ∧ ∀ a ∈ pointRelationSpan (P m), ∑ l, a l • A m l = q • a

variable (E)

def hMulBound6 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (n Q : ℕ) (u : Fin n → baseMultiplicity E), (∀ i, IsAlgebraicPoint (u i)) → 1 ≤ Q →
    noSmallOrthogonalVector u ((c * (Q : ℝ) ^ (2 * n)) ^ n) → ConjugateSeparated κ u (c * totalHeight u / Q)

def hErrorNonneg2 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ (c : ℝ) (hPos13 : ℕ), 0 < hPos13 ∧ ∀ (SampleDomain : Type) [Field SampleDomain] [NumberField SampleDomain] [IsGalois ℚ SampleDomain] (φ : SampleDomain →+* ℂ)
    (F : IntermediateField ℚ SampleDomain) (n μ : ℕ) (u : Fin n → baseMultiplicity E) (θ : ℝ) (H : Subgroup (SampleDomain ≃ₐ[ℚ] SampleDomain))
    (k : Fin s → F) (z : Fin n ⊕ Fin n → F), (∀ i, φ (k i) = κ i) → (∀ i, φ (z i) = co u i) → ConjugateSeparated κ u θ →
    F.fixingSubgroup ≤ H → (∀ σ ∈ H, ∀ i, σ (k i : SampleDomain) = k i) →
    ((fun (σ : SampleDomain ≃ₐ[ℚ] SampleDomain) i => σ (z i : SampleDomain)) '' (H : Set (SampleDomain ≃ₐ[ℚ] SampleDomain))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, (hPos13 : 𝓞 F) ∉ v.asIdeal ∧ ∃ w : HeightOneSpectrum (𝓞 SampleDomain), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (SampleDomain ≃ₐ[ℚ] SampleDomain) w.asIdeal ∧ ∃ i, σ (z i : SampleDomain) ≠ z i) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (μ : ℝ) ^ 2 * (θ ^ 2 + c)

def hRate2 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ n μ : ℕ, ∃ c : ℕ, ∀ (P : Fin n → baseMultiplicity E) (A : Fin n → Fin n → endomorphismRing2 E) (Y hThetaProp shiftBound3 : ℝ), (∀ i, IsAlgebraicPoint (P i)) →
    0 ≤ Y → ConjugateSeparated κ P hThetaProp → (∀ τ : hG7 κ, ConjugateSeparated κ (mapPoints2 τ (combineRows A P)) shiftBound3) → (IsInvariantFamily κ P (combineRows A P) Y).ncard ≤ μ →
      ComplexSubfield κ P (((fieldDegree κ P : ℝ) + 2) ^ c * (Y ^ 2 + shiftBound3 ^ 2 + 1) + c * hThetaProp ^ 2)

def ExistsProjectionWithoutSmallOrthogonalVectors : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → ∃ A : ℕ → Fin n → Fin n → endomorphismRing2 E,
    Proj P X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, noSmallOrthogonalVector (combineRows (A m) (P m)) ((X m : ℝ) ^ j)

def AlgebraicApproximationSeq : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G G' : MvPolynomial ι ℤ, CyclicIsogenyBounds.G.KernelTestBounds G (X m ^ j) →
      CyclicIsogenyBounds.G.KernelTestBounds G' (X m ^ j) → (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G / MvPolynomial.aeval (η m) G') →
        affineHeight2 (MvPolynomial.aeval (y m) G / MvPolynomial.aeval (y m) G') ≤ (X m : ℝ) ^ j')

def ComplexModelWithHeights {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → baseMultiplicity E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m i, IsAlgebraicPoint (P m i)) →
    ∃ η : ℕ → ι → baseMultiplicity E, (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ η m i = 0) ∧
      (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp, MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔
        MvPolynomial.aeval (Sum.elim κ (co (η m))) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → endomorphismRing2 E, CoeffsBounded a ((X m : ℝ) ^ j) →
        (linearCombination7 a (P m) = 0 → linearCombination7 a (η m) = 0) ∧ (IsAlgebraicPoint (linearCombination7 a (η m)) → norm2 (linearCombination7 a (P m)) ≤ (X m : ℝ) ^ j')

def StabilizerIndexStatement {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → endomorphismRing2 E) (σ : ℕ → ℕ → hG7 κ), errorSubspace P →
    (∀ m, 2 ≤ X m) → Proj P X A → (∀ k m, combineRows (A m) (mapPoints2 (σ k m) (P m)) = combineRows (A m) (P m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ (r j : ℕ) (φ : Fin n → Fin i → Fin n → endomorphismRing2 E), 0 < r ∧ ∀ᶠ m in hyp, ∀ l,
        norm2 (r • act2 (σ i m) (P m l) - ∑ k : Fin i, linearCombination7 (φ l k) (mapPoints2 (σ k m) (P m))) ≤ (X m : ℝ) ^ j

def BoundedRatioClasses {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → endomorphismRing2 E), errorSubspace P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : hG7 κ → Fin (t0 + 1), ∀ σ τ : hG7 κ,
      combineRows (A m) (mapPoints2 σ (P m)) = combineRows (A m) (P m) → combineRows (A m) (mapPoints2 τ (P m)) = combineRows (A m) (P m) →
        cl σ = cl τ → ∀ l, norm2 (act2 σ (P m l) - act2 τ (P m l)) ≤ (X m : ℝ) ^ j

def ThetaTorsionAndClosedSubgroupBounds {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E) (H : ℕ → Subgroup (hG7 κ)), errorSubspace P →
    (∀ m, ∀ σ ∈ H m, ∀ τ ∈ H m, mapPoints2 τ (mapPoints2 σ (P m) - P m) = mapPoints2 σ (P m) - P m) →
      ∃ r : ℕ, 0 < r ∧ ∀ᶠ m in hyp, ∀ σ ∈ H m, r • (mapPoints2 σ (P m) - P m) = 0

def BoundedInvariantCount {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → endomorphismRing2 E), errorSubspace P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (IsInvariantFamily κ (P m) (combineRows (A m) (P m)) ((X m : ℝ) ^ j)).ncard ≤ μ

variable {E}

def SuperpolynomialGrowth {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → baseMultiplicity E) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (HasBoundedAlgCoords κ P m : ℝ) ^ j < totalHeight (P m)

def LinearFormBounded {n : ℕ} (P : ℕ → Fin n → baseMultiplicity E) (radiusSeq : ℕ → ℝ) (a : Fin n → endomorphismRing2 E) : Prop :=
  ∃ C : ℝ, ∀ᶠ m in hyp, norm2 (linearCombination7 a (P m)) ^ 2 ≤ C * radiusSeq m

def HasRatioHeightBound {n : ℕ} (P : ℕ → Fin n → baseMultiplicity E) (radiusSeq : ℕ → ℝ) : Prop :=
  ∀ (σ : Type) [Fintype σ] (b : Option σ → Fin n → endomorphismRing2 E) (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    AlgebraicIndependent ℚ (intStep fun m (i : σ) => xCoord3 (linearCombination7 (b (some i)) (P m))) →
    (∀ᶠ m in hyp, MvPolynomial.aeval (fun i => xCoord3 (linearCombination7 (b i) (P m))) F = 0 ∧ yCoord2 (linearCombination7 (b none) (P m)) *
      MvPolynomial.aeval (fun i => xCoord3 (linearCombination7 (b i) (P m))) (MvPolynomial.pderiv none F) ≠ 0) →
      ∃ C : ℝ, ∀ᶠ m in hyp, ∀ i, affineHeight2 (partialRatio F (fun i => xCoord3 (linearCombination7 (b i) (P m))) (fun i => yCoord2 (linearCombination7 (b i) (P m))) i) ≤
        ε * totalAffineHeight (fun i => xCoord3 (linearCombination7 (b i) (P m))) + C * radiusSeq m

variable (E)

def hKPow {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E), errorSubspace P → SuperpolynomialGrowth κ P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, ComplexSubfield κ (P m) (ε * totalHeight (P m) ^ 2)

def HeightGapPrinciple {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  LegendreRatioHeightBound → ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E), SuperpolynomialGrowth κ P →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, ComplexSubfield κ (P m) (ε * totalHeight (P m) ^ 2)) → ∃ radiusSeq : ℕ → ℝ, (∀ m, 1 ≤ radiusSeq m) ∧
      HasRatioHeightBound P radiusSeq ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, radiusSeq m ≤ ε * totalHeight (P m) ^ 2

def HeightAlgebraicGerms : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ℕ → ι → ℂ) (u : ℕ → ℂ), (∀ m i, IsAlgebraic ℚ (g m i)) →
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (intStep g))) (Germ.ofFun u : ModularFiniteness.Z.Germs ℂ) →
      ∃ C : ℝ, ∀ᶠ m in hyp, affineHeight2 (u m) ≤ C * (1 + totalAffineHeight (g m))

def RatioAlgebraicDependence : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (F : MvPolynomial (Option σ) ℤ) (U : Option σ → baseMultiplicity E)
    (b : τ → Option σ → endomorphismRing2 E), MvPolynomial.aeval (fun i => xCoord3 (U i)) F = 0 →
    yCoord2 (U none) * MvPolynomial.aeval (fun i => xCoord3 (U i)) (MvPolynomial.pderiv none F) ≠ 0 →
    (∀ a : Option σ → endomorphismRing2 E, IsAlgebraic (IntermediateField.adjoin ℚ
        (Set.range (partialRatio F (fun i => xCoord3 (U i)) fun i => yCoord2 (U i)))) (xCoord3 (linearCombination7 a U)) →
      ∃ q : endomorphismRing2 E, q ≠ 0 ∧ q • a ∈ Submodule.span (endomorphismRing2 E) (Set.range b)) →
      ¬ AlgebraicIndependent ℚ fun k => xCoord3 (linearCombination7 (b k) U)

def hPowDiv2 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E) (radiusSeq : ℕ → ℝ), (∀ m i, IsAlgebraicPoint (P m i)) → (∀ m, 1 ≤ radiusSeq m) → HasRatioHeightBound P radiusSeq →
    ∀ (τ : Type) [Fintype τ] (c : τ → Fin n → endomorphismRing2 E), (∀ k, LinearFormBounded P radiusSeq (c k)) →
      AlgebraicIndependent ℚ (intStep fun m k => xCoord3 (linearCombination7 (c k) (P m))) → ∀ (r : ℕ) (z : Fin r → Fin n → endomorphismRing2 E),
        (∀ lam : Fin r → endomorphismRing2 E, LinearFormBounded P radiusSeq (∑ l, lam l • z l) → lam = 0) →
          AlgebraicIndependent ℚ (intStep fun m k => xCoord3 (linearCombination7 (Sum.elim c z k) (P m)))

def EuclideanPlane : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → baseMultiplicity E) (radiusSeq : ℕ → ℝ), errorSubspace P → (∀ m, 1 ≤ radiusSeq m) → HasRatioHeightBound P radiusSeq →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, radiusSeq m ≤ ε * totalHeight (P m) ^ 2) → False

theorem frame_comparison {s : ℕ} {κ : Fin s → ℂ} (m1 : hSqLeCube E) (finiteness_branch_of_auxiliary_results : FieldEmbeddingTransfer E κ) (slotLabels : DiagonalAbsoluteValueEstimates E κ) (e1 : hKPow E κ)
    (hWidthBound : HeightGapPrinciple E κ) (e2 : EuclideanPlane E) (h : LegendreRatioHeightBound) (n : ℕ) : UnlikelyIntersectionBound E n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP h0
    by_contra hc
    have hb : errorSubspace P := m1 n P ih hP h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, totalHeight (P m) ≤ (HasBoundedAlgCoords κ P m : ℝ) ^ j
    · exact slotLabels n P hb (finiteness_branch_of_auxiliary_results n P hb hs)
    · have hl : SuperpolynomialGrowth κ P := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      obtain ⟨radiusSeq, h1, h2, h3⟩ := hWidthBound h n P hl (e1 n P hb hl)
      exact e2 n P radiusSeq hb h1 h2 h3

def RelationRankBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → baseMultiplicity E), (∀ m i, IsAlgebraicPoint (P m i)) →
    ∀ᶠ m in hyp, hBoundAux6 (pointRelationSpan (P m)) ≤ hBoundAux6 (eventualRelationLattice P) + germTrDeg P

def hMulLe17 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → baseMultiplicity E) (U : τ → baseMultiplicity E) (S : ℝ),
    AlgebraicIndependent ℚ (fun k => xCoord3 (U k)) → ∃ (P' : ι ⊕ τ → baseMultiplicity E) (r : ℕ), 0 < r ∧ (∀ i, IsAlgebraicPoint (P' i)) ∧
      (∀ k, r • P' (Sum.inr k) = 0) ∧
      (∀ a : ι ⊕ τ → endomorphismRing2 E, CoeffsBounded a S → (linearCombination7 a (Sum.elim P U) = 0 ↔ linearCombination7 a P' = 0)) ∧
      (∀ i, P' i = 0 ↔ Sum.elim P U i = 0) ∧ ∀ G : MvPolynomial (Fin s ⊕ ((ι ⊕ τ) ⊕ (ι ⊕ τ))) ℤ,
        MvPolynomial.aeval (Sum.elim κ (co (Sum.elim P U))) G = 0 → MvPolynomial.aeval (Sum.elim κ (co P')) G = 0

def hBetaLe5 : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → baseMultiplicity E) (t : τ → ℂ), AlgebraicIndependent ℚ t →
    ∃ k : ℕ, ∀ U : τ → baseMultiplicity E, (∀ i, xCoord3 (U i) = t i + k) → ∀ (a : ι → endomorphismRing2 E) (c : τ → endomorphismRing2 E),
      linearCombination7 a P + linearCombination7 c U = 0 → c = 0

def RelationRankBoundWithParams : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ℕ → ι → baseMultiplicity E) (t : ℕ → τ → ℂ),
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (t m)) → ∀ᶠ m in hyp,
      hBoundAux6 (pointRelationSpan (P m)) + Fintype.card τ ≤ hBoundAux6 (eventualRelationLattice P) + rangeTrDeg ℚ (Sum.elim (intStep fun m => co (P m)) (intStep t))

def hOneLe11 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n q → ∀ P : Fin n → baseMultiplicity E, (∀ i, P i ≠ 0) →
    Fin.append (fun i => xCoord3 (P i)) (fun i => yCoord2 (P i)) ∈ complexZeroLocus q →
    (∀ F : MvPolynomial (Fin (n + n)) AlgNumbers,
      MvPolynomial.aeval (Fin.append (fun i => xCoord3 (P i)) fun i => yCoord2 (P i)) F = 0 →
        MvPolynomial.map (algebraMap AlgNumbers ℂ) F ∈ q) → relationRankOfSet E (complexZeroLocus q) = hBoundAux6 (pointRelationSpan P)

def ModularRelationFromDefectDrop : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    ∃ S : Finset (MvPolynomial (Fin (n + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub E n q → p ≤ q → sectionMassDefect E n q < sectionMassDefect E n p → ∃ F ∈ S, F ∈ q

structure PreliminaryHeightHypotheses : Prop where
  q0 : ∀ E, WeierstrassStructure E
  powBound3 : ∀ E, hPowLe14 E
  aut : domainAutomorphismProperties
  ex : LegendreCurvesExist
  baseExists : ∀ E, WeierstrassStructure E → hPowLe14 E → HasAdmissibleParameters E
  act : ∀ E {s} (κ : Fin s → ℂ), FinSumIndex E κ → WeierstrassStructure E → hPowLe14 E → domainAutomorphismProperties → GaloisCompatibility2 E κ
  con : ∀ E {s} (κ : Fin s → ℂ), FinSumIndex E κ → WeierstrassStructure E → hPowLe14 E → boundedRepresentatives E κ
  hat : ∀ E {s} (κ : Fin s → ℂ), FinSumIndex E κ → WeierstrassStructure E → domainAutomorphismProperties → boundedRepresentatives E κ → HasUltrapowerLift E
  om : ∀ E {s} (κ : Fin s → ℂ), FinSumIndex E κ → WeierstrassStructure E → DerivationProperties E
  ht : ∀ E {s} (κ : Fin s → ℂ), FinSumIndex E κ → WeierstrassStructure E → hPowLe14 E → GaloisCompatibility2 E κ → uniformHeightOrSubspace E κ
  b2 : ∀ E, hPowLe14 E → hMonoParams E
  ofDefinableDeterminants : ∀ E, WeierstrassStructure E → LogDerivativeRigidity E
  red : ∀ E, WeierstrassStructure E → AdaptedPolynomialBasis E
  baseInput3 : ManyPointsGiveArc
  auxiliaryInput3 : AlgebraicApproximationSeq
  w0 : HeightAlgebraicGerms
  c1 : ∀ E, PointMorphisms E
  baseToAux : ∀ E {s} (κ : Fin s → ℂ), Base E κ → SmallTorsion E κ
  res : ∀ E {s} (κ : Fin s → ℂ), Base E κ → LogDerivativeRigidity E → AxLogarithmicRelation E
  horizontalPoints : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AxLogarithmicRelation E → AxTranscendenceBound E
  wz : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AxTranscendenceBound E → GermRankTrDegBound E
  m1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → hSqLeCube E
  rho_inv_mul_rho : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ConjugationEstimates E κ
  c2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AxTranscendenceBound E → hTwoLeC E
  finiteness_branch_of_auxiliary_results : ∀ E {s} (κ : Fin s → ℂ), Base E κ → SmallTorsion E κ → ManyPointsGiveArc → PointMorphisms E → hTwoLeC E → FieldEmbeddingTransfer E κ
  slotLabels : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ConjugationEstimates E κ → GermRankTrDegBound E → DiagonalAbsoluteValueEstimates E κ
  p1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → hMulBound6 E κ
  hStep16 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AdaptedPolynomialBasis E → hErrorNonneg2 E κ
  hScaledG : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ModularZilberPink.DiscriminantFromInertia → hErrorNonneg2 E κ → hRate2 E κ
  ambientInput : ModularZilberPink.DiscriminantFromInertia
  hBaseInput13 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ExistsProjectionWithoutSmallOrthogonalVectors E
  deriveFromBase : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AlgebraicApproximationSeq → ComplexModelWithHeights E κ
  hChartAdmits : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ConjugationEstimates E κ → GermRankTrDegBound E → ComplexModelWithHeights E κ → StabilizerIndexStatement E κ
  hChartSections : ∀ E {s} (κ : Fin s → ℂ), Base E κ → StabilizerIndexStatement E κ → BoundedRatioClasses E κ
  fin : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AxLogarithmicRelation E → ThetaTorsionAndClosedSubgroupBounds E κ
  hTorsionBounds : ∀ E {s} (κ : Fin s → ℂ), Base E κ → BoundedRatioClasses E κ → ThetaTorsionAndClosedSubgroupBounds E κ → BoundedInvariantCount E κ
  e1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ConjugationEstimates E κ → hMulBound6 E κ → hRate2 E κ → ExistsProjectionWithoutSmallOrthogonalVectors E → BoundedInvariantCount E κ → hKPow E κ
  hWidthBound : ∀ E {s} (κ : Fin s → ℂ), Base E κ → HeightGapPrinciple E κ
  reduceFromBase : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AxLogarithmicRelation E → RatioAlgebraicDependence E
  periodVector3 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → HeightAlgebraicGerms → RatioAlgebraicDependence E → hPowDiv2 E
  e2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → hPowDiv2 E → EuclideanPlane E
  hK6 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → (∀ n, UnlikelyIntersectionBound E n) → RelationRankBound E
  t2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → hMulLe17 E κ
  hEstimate13 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → hBetaLe5 E
  hcAux7 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → hMulLe17 E κ → hBetaLe5 E → RelationRankBound E → RelationRankBoundWithParams E
  g1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AdaptedPolynomialBasis E → hMulLe17 E κ → hOneLe11 E
  weight_one : ∀ E {s} (κ : Fin s → ℂ), Base E κ → hOneLe11 E → RelationRankBoundWithParams E → ModularRelationFromDefectDrop E
  assemble4 : (LegendreRatioHeightBound → ∀ E, ModularRelationFromDefectDrop E) → FiniteCoverBelowDefect
  opt : FiniteCoverBelowDefect → OptimalSubgroupDescent

theorem cases_of_input_bound (l : PreliminaryHeightHypotheses) : FiniteCoverBelowDefect ∧ OptimalSubgroupDescent ∧ LegendreCurvesExist := by
  have hO : LegendreRatioHeightBound → ∀ E, ModularRelationFromDefectDrop E := fun h E => by
    obtain ⟨s, κ, hk⟩ := l.baseExists E (l.q0 E) (l.powBound3 E)
    have ha := l.act E κ hk (l.q0 E) (l.powBound3 E) l.aut
    have hc := l.con E κ hk (l.q0 E) (l.powBound3 E)
    have b : Base E κ := ⟨hk, l.q0 E, l.powBound3 E, l.aut, ha, hc, l.hat E κ hk (l.q0 E) l.aut hc,
      l.om E κ hk (l.q0 E), l.ht E κ hk (l.q0 E) (l.powBound3 E) ha, l.b2 E (l.powBound3 E)⟩
    have hres := l.res E κ b (l.ofDefinableDeterminants E (l.q0 E))
    have hax := l.horizontalPoints E κ b hres
    have hwz := l.wz E κ b hax
    have hRhoInvMul := l.rho_inv_mul_rho E κ b
    have hRed := l.red E (l.q0 E)
    have hFin := l.hTorsionBounds E κ b (l.hChartSections E κ b (l.hChartAdmits E κ b hRhoInvMul hwz (l.deriveFromBase E κ b l.auxiliaryInput3))) (l.fin E κ b hres)
    exact l.weight_one E κ b (l.g1 E κ b hRed (l.t2 E κ b)) (l.hcAux7 E κ b (l.t2 E κ b) (l.hEstimate13 E κ b) (l.hK6 E κ b
      (frame_comparison E (l.m1 E κ b) (l.finiteness_branch_of_auxiliary_results E κ b (l.baseToAux E κ b) l.baseInput3 (l.c1 E) (l.c2 E κ b hax))
        (l.slotLabels E κ b hRhoInvMul hwz) (l.e1 E κ b hRhoInvMul (l.p1 E κ b) (l.hScaledG E κ b l.ambientInput (l.hStep16 E κ b hRed))
          (l.hBaseInput13 E κ b) hFin) (l.hWidthBound E κ b) (l.e2 E κ b (l.periodVector3 E κ b l.w0 (l.reduceFromBase E κ b hres))) h)))
  exact ⟨l.assemble4 hO, l.opt (l.assemble4 hO), l.ex⟩

end

end EllipticZilberPink
