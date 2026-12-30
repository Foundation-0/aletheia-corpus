module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open MvPolynomial IntermediateField

abbrev IntMvPolynomial (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev IntMvPolynomialFractionRing (s : ℕ) := FractionRing (IntMvPolynomial s)
abbrev ClosureZ (s : ℕ) := AlgebraicClosure (IntMvPolynomialFractionRing s)
abbrev IntMvPolynomialIntegralClosure (s : ℕ) := integralClosure (IntMvPolynomial s) (ClosureZ s)
abbrev SubfieldZ (s : ℕ) := IntermediateField (IntMvPolynomialFractionRing s) (ClosureZ s)

abbrev toInt {s : ℕ} : IntMvPolynomial s →+* IntMvPolynomialIntegralClosure s := algebraMap (IntMvPolynomial s) (IntMvPolynomialIntegralClosure s)

def coordIn {s : ℕ} (K : SubfieldZ s) (i : Fin s) : K :=
  algebraMap (IntMvPolynomialFractionRing s) K (algebraMap (IntMvPolynomial s) (IntMvPolynomialFractionRing s) (MvPolynomial.X i))

def House (X b : ℕ) {s : ℕ} (y : IntMvPolynomialIntegralClosure s) : Prop :=
  ∀ (χ : IntMvPolynomialIntegralClosure s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (toInt (MvPolynomial.X i))‖ ≤ r) → ‖χ y‖ ≤ (X * r) ^ b

def Frac (X b : ℕ) {s : ℕ} {K : SubfieldZ s} (f : K) : Prop :=
  ∃ y z : IntMvPolynomialIntegralClosure s, (y : ClosureZ s) ∈ K ∧ (z : ClosureZ s) ∈ K ∧ House X b y ∧ House X b z ∧ z ≠ 0 ∧
    (f : ClosureZ s) * z = y

structure Grad {s : ℕ} (K : SubfieldZ s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (coordIn K j) = if i = j then 1 else 0

def Grad.det {s : ℕ} {K : SubfieldZ s} (𝒟 : Grad K) (v : Fin s → K) : K := (Matrix.of fun a i => 𝒟.D i (v a)).det

def SmallCalculus : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (Small X a P → a ≤ b → Small X b P) ∧ (Small X b P → Small X b (-P)) ∧
    (Small X a P → Small X b P' → Small X (max a b + 1) (P + P')) ∧
    (Small X a P → Small X b P' → Small X (a + b) (P * P')) ∧
    (∀ i, Small X b P → Small X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), Small X a P → (∀ i, Small X b (Q i)) → Small X (a + a * b) (aeval Q P)

def HouseCalculus : Prop :=
  ∀ (s X a b : ℕ) (y y' : IntMvPolynomialIntegralClosure s), 2 ≤ X →
    (House X a y → a ≤ b → House X b y) ∧ (House X b y → House X b (-y)) ∧
    (House X a y → House X b y' → House X (max a b + 1) (y + y')) ∧
    (House X a y → House X b y' → House X (a + b) (y * y')) ∧
    (∀ P : IntMvPolynomial s, Small X b P → House X b (toInt P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → IntMvPolynomialIntegralClosure s), Small X a P → (∀ i, House X b (v i)) →
      House X (a + a * b) (aeval v P)) ∧
    ∀ (φ : ClosureZ s ≃ₐ[IntMvPolynomialFractionRing s] ClosureZ s) (hφ : IsIntegral (IntMvPolynomial s) (φ y)), House X b y →
      House X b (⟨φ y, hφ⟩ : IntMvPolynomialIntegralClosure s)

def ComplexPoint : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : IntMvPolynomialIntegralClosure s →+* ℂ, ∀ i, χ (toInt (MvPolynomial.X i)) = t i

def HouseRoot : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (IntMvPolynomialIntegralClosure s)) (y : IntMvPolynomialIntegralClosure s), 2 ≤ X → q.Monic → (∀ k, House X b (q.coeff k)) →
    q.IsRoot y → House X (b + 1) y

def RootsLift : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (IntMvPolynomialIntegralClosure s)) (χ : IntMvPolynomialIntegralClosure s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → IntMvPolynomialIntegralClosure s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def RootLift : Prop :=
  ∀ (s : ℕ) (q : Polynomial (IntMvPolynomialIntegralClosure s)) (χ : IntMvPolynomialIntegralClosure s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def HouseCoeff : Prop :=
  ∀ (X b s : ℕ) (P : IntMvPolynomial s), 2 ≤ X → House X b (toInt P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ Small X (b + s * b) P

def HouseCoeffOf : Prop := ComplexPoint → HouseCoeff

def HouseMinpoly : Prop :=
  ∀ (X b N s : ℕ) (K : SubfieldZ s) [FiniteDimensional (IntMvPolynomialFractionRing s) K] (y : IntMvPolynomialIntegralClosure s) (hy : (y : ClosureZ s) ∈ K),
    2 ≤ X → Module.finrank (IntMvPolynomialFractionRing s) K ≤ N → House X b y →
    SmallPoly X ((s + 1) * (N * b + N)) (minpoly (IntMvPolynomial s) y) ∧ (minpoly (IntMvPolynomial s) y).natDegree ≤ N ∧
    (∃ P : IntMvPolynomial s, algebraMap (IntMvPolynomial s) (IntMvPolynomialFractionRing s) P = Algebra.trace (IntMvPolynomialFractionRing s) K ⟨y, hy⟩ ∧ House X (b + N) (toInt P)) ∧
    ∃ (P : IntMvPolynomial s) (y' : IntMvPolynomialIntegralClosure s), (y' : ClosureZ s) ∈ K ∧ toInt P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      House X (2 * (N * b + N)) (toInt P) ∧ House X (2 * (N * b + N)) y'

def HouseCoords (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : IntMvPolynomialIntegralClosure s), 2 ≤ X → s ≤ b → House X b Θ → (minpoly (IntMvPolynomial s) Θ).natDegree ≤ b →
    ∃ ν : IntMvPolynomial s, ν ≠ 0 ∧ Small X (G b) ν ∧
      (∃ e : Polynomial (IntMvPolynomial s),
        Polynomial.aeval Θ (minpoly (IntMvPolynomial s) Θ).derivative * Polynomial.aeval Θ e = toInt (ν ^ 2)) ∧
      ∀ y : IntMvPolynomialIntegralClosure s, (y : ClosureZ s) ∈ (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯ → House X b y →
        ∃ e : Polynomial (IntMvPolynomial s), SmallPoly X (G b) e ∧ toInt ν * y = Polynomial.aeval Θ e

def GradExists : Prop :=
  ∀ (s : ℕ) (K : SubfieldZ s) [FiniteDimensional (IntMvPolynomialFractionRing s) K], Nonempty (Grad K)

def ChainRule : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R) (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def FracCalculus (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : SubfieldZ s) [FiniteDimensional (IntMvPolynomialFractionRing s) K] (𝒟 : Grad K), 2 ≤ X → s ≤ b →
    Module.finrank (IntMvPolynomialFractionRing s) K ≤ b →
    (∀ f : K, Frac X b f → Frac X b f⁻¹ ∧ ∀ i, Frac X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, Frac X b (v a)) → Frac X (G b) (𝒟.det v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b → (∀ i, Frac X b (v i)) →
      Small X b P → Frac X (G b) (aeval v P)

def ExchangeRelation (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : IntMvPolynomialIntegralClosure s) (𝒟 : Grad (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯) (v : Option (Fin s) → (IntMvPolynomialFractionRing s)⟮(Θ : ClosureZ s)⟯)
    (j : Fin s), 2 ≤ X → s ≤ b → House X b Θ → (minpoly (IntMvPolynomial s) Θ).natDegree ≤ b → (∀ o, Frac X b (v o)) →
    𝒟.det (fun i => v (some i)) ≠ 0 → 𝒟.det (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, Small X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧ aeval v (pderiv (some j) P) ≠ 0

def HouseMinpolyOf : Prop := HouseCalculus → HouseCoeff → HouseMinpoly

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
