import AbcConjecture.NumberFields.Plan.Part01

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

abbrev Tw' (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev Rl' (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def tT : Tw' ι φ s := Sum.inr (Sum.inl ())
def qT (j : Fin s) (f : φ) (a : Fin 4) : Tw' ι φ s := Sum.inr (Sum.inr ((j, f), a))

def homogenizationDegree (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def homogenisationEta (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def kH (k : ℕ) : ℕ := 1000 * k ^ 8
def scH (k : ℕ) : ℕ := 4 * k
def kap (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(homogenizationDegree n k : ℝ) * τ l⌉₊
def MaxSupportWeight (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (Tw' ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (tT : Tw' ι φ s) (E - Finsupp.weight w a))
    (U.coeff a)
def homogenisingTowerWeight (n k : ℕ) : ℝ := (1 / (homogenizationDegree n k : ℝ) + homogenisationEta k) / scH k
def tau' (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : Tw' ι φ s → ℝ
  | Sum.inl l => kap n k τ l * homogenisingTowerWeight n k
  | Sum.inr (Sum.inl _) => homogenisingTowerWeight n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (scH k : ℝ)), MaxSupportWeight (kap n k τ) (u j f) * homogenisingTowerWeight n k,
      (1 / 4 + homogenisationEta k) / scH k, (1 / (homogenizationDegree n k : ℝ) + 2 * homogenisationEta k) / scH k] : Fin 4 → ℝ) a
def gam' (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / scH k
def pl' (s : ℕ) (j : ℕ) (f : φ) : Tw' ι φ s := if h : j < s then qT ⟨j, h⟩ f 0 else tT
def M' [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ := M * ∏ j : Fin s, ∏ f, eval z (u j f)

def iQ (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((homogenizationDegree n k : ℝ) * Real.log q)⌉₊
def ij (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ := Nat.log q (eval z (u j f)).toNat
def y' (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : Tw' ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ ij q z u j f,
      ((q : ℤ) ^ iQ n k q J * (q : ℤ) ^ (ij q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ iQ n k q J * (q : ℤ) ^ (ij q z u j f + 1) -
        ((q : ℤ) ^ iQ n k q J * (q : ℤ) ^ (ij q z u j f + 1)) % eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a
def e' (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : Tw' ι φ s → ℕ
  | Sum.inl l => iQ n k q J * kap n k τ l
  | Sum.inr (Sum.inl _) => iQ n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![ij q z u j f, iQ n k q J * MaxSupportWeight (kap n k τ) (u j f), ij q z u j f + 1,
      iQ n k q J + 1] : Fin 4 → ℕ) a
def rho' (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    Rl' κ φ s → MvPolynomial (Tw' ι φ s) ℤ
  | Sum.inl i => hom (kap n k τ) (MaxSupportWeight (kap n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (kap n k τ) (MaxSupportWeight (kap n k τ) (u j f)) (u j f) - X (qT j f 0) * X (qT j f 1),
      X (qT j f 2) * X tT + X (qT j f 3) * X (qT j f 0) - 1] : Fin 2 → MvPolynomial (Tw' ι φ s) ℤ) a
end

end AbcNumberFields.E.Homog
