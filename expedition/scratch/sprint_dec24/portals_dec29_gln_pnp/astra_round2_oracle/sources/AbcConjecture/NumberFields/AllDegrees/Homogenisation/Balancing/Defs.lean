import AbcConjecture.NumberFields.AllDegrees.Calculus

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField UniformInequality

abbrev BalancedLetter (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev BalancedRelationIndex (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def balancedLetterPoint (z : ι → R) (U V : Fin s → R) : BalancedLetter ι s → R := Sum.elim z (Sum.elim U V)

def balancedRelation (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : BalancedRelationIndex κ s → MvPolynomial (BalancedLetter ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def balancedPlace (u : ℕ → ι) (s : ℕ) : ℕ → BalancedLetter ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def balancedWeight (τ : ι → ℝ) : BalancedLetter ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def balancedDegreeBound (k : ℕ) : ℕ := 8 * k ^ 2

def placeRadius (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDisc F)

def IsBalancedAt {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, placeRadius F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * placeRadius F * c

def renameLetters (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    O K (fun _ : ι => n) →ₐ[K] O K (fun _ : ι' => n) :=
  rename fun v : Var (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : Var (fun _ : ι' => n))

end AbcNumberFields.DegreeFree.Homog.Balance
