module
public import AbcConjecture.NumberFields.BinaryForm.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

abbrev depOne (r m : ℕ) : Letter r → ℕ := fun _ => m + 1

def twist (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def relPointOne (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) : Pt p (Fin 5) (O K (depOne r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* O K (depOne r m))) (uni p (depOne r m) K) (ρ j)

def relIdealOne (k : ℕ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) : Submodule K (O K (depOne r m)) :=
  null₀ p K (m + 1) k (relPointOne p K r m ρ)

def relIdealConj (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (Letter r) (WittVector p K)) :
    Submodule K (O K (depConj d r m)) :=
  null₀ p K (m + 1) k (relPoint p K d r m ρ)

def copyMap (i : Fin d) : O K (depOne r m) →ₐ[K] O K (depConj d r m) :=
  ev (p := p) K (depOne r m) (fun y => uni p (depConj d r m) K (y, i))

def barVar (y : Letter r) : O K (depOne r m) := bar p (depOne r m) K (X y)

def pointAB : Pt p (Fin 2) (O K (depOne r m)) :=
  ![uni p (depOne r m) K Letter.numer, uni p (depOne r m) K Letter.denom]

end

section Forms
variable (K : Type) [Field K] (d r : ℕ)

def binFormAt (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Letter r × Fin d) K :=
  aeval ![X (Letter.numer, i), X (Letter.denom, i)] (h i)

def firstFactor (aPow : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Letter r × Fin d) K :=
  X (Letter.numer, i) ^ aPow * binFormAt K d r h i

def stepFactor (aPow E : ℕ) (δ : Fin d → ℕ) (i : Fin d) : MvPolynomial (Letter r × Fin d) K :=
  X (Letter.numer, i) ^ (aPow + δ i) * (∏ i' ∈ Finset.univ.erase i, X (Letter.numer, i')) ^ E

def stageForm (aPow : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    MvPolynomial (Letter r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), firstFactor K d r aPow h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), stepFactor K d r aPow (E ((i : ℕ) + 1)) δ i

def monoExp (aPow : ℕ) (E : ℕ → ℕ) (δ : Fin d → ℕ) (i : Fin d) : ℕ :=
  aPow + δ i + ∑ i' ∈ Finset.univ.erase i, E ((i' : ℕ) + 1)

def bezoutAt (c : K) (i : Fin d) : MvPolynomial (Letter r × Fin d) K :=
  X (Letter.bezoutA, i) * X (Letter.numer, i) + X (Letter.bezoutB, i) * X (Letter.denom, i) - C c

end Forms

end AbcNumberFields.BinaryForm.AlgebraAtPrime
