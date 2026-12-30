import AbcConjecture.NumberFields.AllDegrees.Calculus
import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree kap kH scH homogenisingTowerWeight tau' gam' pl' iQ)

section
variable {ι κ : Type} {s : ℕ}

def placePoly (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def homogenisedWeights (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : Tw' ι Unit s → ℝ := tau' n k τ (placePoly u)

def placeTower (s : ℕ) (j : ℕ) : Tw' ι Unit s := pl' s j ()

def homR {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) : MvPolynomial (Tw' ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (tT : Tw' ι Unit s) (E - Finsupp.weight w a))
    (U.coeff a)

def relH {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) :
    Rl' κ Unit s → MvPolynomial (Tw' ι Unit s) R
  | Sum.inl i => homR (kap n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (qT j f 0) * X (qT j f 1),
      X (qT j f 2) * X tT + X (qT j f 3) * X (qT j f 0) - 1] : Fin 2 → MvPolynomial (Tw' ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def expo (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def mulProdPlaceValues (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def homogenisedNumerators (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : Tw' ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ expo q (z (u j)),
      (q : 𝓞 F) ^ (iQ n k q J + expo q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def homogenisedDenominatorExp (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : Tw' ι Unit s → ℕ
  | Sum.inl l => iQ n k q J * kap n k τ l
  | Sum.inr (Sum.inl _) => iQ n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![expo q (z (u j)), iQ n k q J * kap n k τ (u j), expo q (z (u j)) + 1,
      iQ n k q J + 1] : Fin 4 → ℕ) a

def relWeight (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (kap n k τ) a
end Field

end AbcNumberFields.DegreeFree.Homog
