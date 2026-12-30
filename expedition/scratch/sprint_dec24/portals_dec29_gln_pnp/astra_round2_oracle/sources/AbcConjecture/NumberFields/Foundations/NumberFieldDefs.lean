module
public import AbcConjecture.NumberFields.Foundations.LiouvilleRule
public import AbcConjecture.NumberFields.Foundations.Statement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.BoundedDegreeBinaryForm
public import AbcConjecture.Foundations.WittJets.PrimeClasses.Families

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.UniformInequality
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcFoundations.WittJets.PrimeClasses (ex)

abbrev FieldLetter (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace FieldLetter
variable {r : ℕ}
abbrev al : FieldLetter r := .inl 0
abbrev be : FieldLetter r := .inl 1
abbrev a0 : FieldLetter r := .inl 2
abbrev b0 : FieldLetter r := .inl 3
abbrev a : FieldLetter r := .inl 4
abbrev b : FieldLetter r := .inl 5
abbrev c : FieldLetter r := .inl 6
abbrev m : FieldLetter r := .inl 7
abbrev s : FieldLetter r := .inl 8
abbrev t : FieldLetter r := .inl 9
abbrev psi : FieldLetter r := .inl 10
abbrev q (i : Fin 3) : FieldLetter r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : FieldLetter r := .inr (.inr (v, j))
end FieldLetter

def pw (r : ℕ) (v : Fin 3) : MvPolynomial (FieldLetter r) ℤ := ∏ j, X (FieldLetter.u v j) ^ ex r j
def gain (r : ℕ) : MvPolynomial (FieldLetter r) ℤ := ∏ v, ∏ j, X (FieldLetter.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (FieldLetter r) ℤ :=
  ![X FieldLetter.a0 - pw r 0 * (pw r 2 * X (FieldLetter.q 1) + X FieldLetter.be ^ r * pw r 1 * X (FieldLetter.q 2)),
    X FieldLetter.b0 - pw r 1 * (pw r 2 * X (FieldLetter.q 0) - X FieldLetter.al ^ r * pw r 0 * X (FieldLetter.q 2)),
    X FieldLetter.a - X FieldLetter.al ^ r * X FieldLetter.a0,
    X FieldLetter.b - X FieldLetter.be ^ r * X FieldLetter.b0,
    X FieldLetter.c - (X FieldLetter.a + X FieldLetter.b),
    X FieldLetter.m - (X FieldLetter.s * X FieldLetter.b + X FieldLetter.t * X FieldLetter.a),
    X FieldLetter.psi - gain r]
def placeLetter (r : ℕ) : ℕ → FieldLetter r
  | 0 => FieldLetter.psi
  | _ + 1 => FieldLetter.c

def TT (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def GG (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def gg (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => TT m * (l - (2 * s + 1))
  | j + 1 => GG d κ (j + 1)
def gam (d r s l m κ : ℕ) (τ : FieldLetter r → ℝ) : ℕ → ℝ
  | 0 => d * TT m * ((τ FieldLetter.a0 + τ FieldLetter.b0) * (l + s) + (τ FieldLetter.al + τ FieldLetter.be) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ FieldLetter.a) (max (τ FieldLetter.b) (τ FieldLetter.c)) +
      ((d - 1) * τ FieldLetter.c + τ FieldLetter.m) * ∑ i ∈ Finset.range (j + 1), (GG d κ (i + 1) : ℝ)
def kA (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (TT m * (l + s + 1) + GG d κ (d + 1))

def HasCertificateAt (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      bar p _ K h ∈ PolyClassMulDegLe p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def conjugateCoordStage (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : FieldLetter r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (O K fun _ : FieldLetter r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => uni p (fun _ : FieldLetter r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, bar p _ K (X (placeLetter r j, i))) ^ g j

def AlgStage : Prop :=
  ∀ s l m κ d r k : ℕ, HasCertificateAt s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → kA d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : FieldLetter r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      bar p _ (JetTheory.Kb p) (∏ i, X (FieldLetter.c, i) ^ e i * X (FieldLetter.m, i) ^ e' i) ∈
        conjugateCoordStage p (JetTheory.Kb p) d r m k τ (gam d r s l m κ τ) (gg d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def lh (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def lD (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure PointIntegerData (d r : ℕ) (δ h o : ℝ) (z : FieldLetter r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z FieldLetter.c ≠ 0 ∧ z FieldLetter.m ≠ 0
  all : ∀ x, lh (z x) ≤ 10 * d * h
  big : ∀ x ∈ ({FieldLetter.a0, FieldLetter.b0, FieldLetter.a, FieldLetter.b, FieldLetter.c} : Set (FieldLetter r)), lh (z x) ≤ h + o
  unit : lh (z FieldLetter.al) ≤ h / r + o ∧ lh (z FieldLetter.be) ≤ h / r + o
  small : lh (z FieldLetter.m) ≤ o
  nc : d * (h - o) ≤ lp (Algebra.norm ℤ (z FieldLetter.c))
  lo : d * (lh (z FieldLetter.a0) + lh (z FieldLetter.b0) + h * (δ - 6 / r) - o) ≤ lp (Algebra.norm ℤ (z FieldLetter.psi))
  hi : lp (Algebra.norm ℤ (z FieldLetter.psi)) ≤ 10 * d * h
end Field

def FieldStage (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcVojtaHyperbolicity.normalizedLogRadical x ≤ (1 - δ) * AbcVojtaHyperbolicity.ht x →
      cF d r * lD F ≤ AbcVojtaHyperbolicity.ht x →
      ∃ (h : ℝ) (z : FieldLetter r → 𝓞 F), AbcVojtaHyperbolicity.ht x ≤ h ∧ PointIntegerData d r (δ / 2 ^ (d + 2)) h (cF d r * lD F) z

def rN (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def lN (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def aN (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := rN d t * cF d (rN d t) + J₀ + Q + 1

def Glue : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), FieldStage cF → AlgStage → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → HasCertificateAt s (lN s d t) m κ →
    NumberFieldCalculus d (FieldLetter (rN d t)) (Fin 7) (m + 1) (d + 1) (kA d (rN d t) s (lN s d t) m κ) J₀ Q →
    AbcVojtaHyperbolicity.HeightBoundAtDegree d (1 / (t + 1)) (aN cF d t J₀ Q)

end AbcNumberFields.UniformInequality
