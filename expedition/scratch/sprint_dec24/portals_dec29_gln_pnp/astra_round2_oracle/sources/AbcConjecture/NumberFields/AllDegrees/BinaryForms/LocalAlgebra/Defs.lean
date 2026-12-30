import AbcConjecture.NumberFields.AllDegrees.BinaryForms
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree

abbrev Letter (r : ℕ) : Type := FormLetter r

namespace Letter
variable {r : ℕ}
abbrev numer : Letter r := .inl 0
abbrev denom : Letter r := .inl 1
abbrev beta : Letter r := .inl 2
abbrev core : Letter r := .inl 3
abbrev zeta : Letter r := .inl 4
abbrev remainder : Letter r := .inl 5
abbrev rest : Letter r := .inl 6
abbrev lead : Letter r := .inl 7
abbrev bezoutA : Letter r := .inl 8
abbrev bezoutB : Letter r := .inl 9
abbrev part (j : Fin (r ^ 2 + 1)) : Letter r := .inr j
end Letter

abbrev depOne (r m : ℕ) : Letter r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def relPointOne (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) : Pt p (Fin 5) (O K (depOne r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* O K (depOne r m))) (uni p (depOne r m) K) (ρ j)

def relIdealOne (k : ℕ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) : Submodule K (O K (depOne r m)) :=
  null₀ p K (m + 1) k (relPointOne p K r m ρ)

def barVar (y : Letter r) : O K (depOne r m) := bar p (depOne r m) K (X y)

def pointAB : Pt p (Fin 2) (O K (depOne r m)) :=
  ![uni p (depOne r m) K Letter.numer, uni p (depOne r m) K Letter.denom]

def oneRelations (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (Letter r) (WittVector p K) :=
  formRelation r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def formWitt (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (O K (depOne r m)) :=
  eval₂ (WittVector.map (C : K →+* O K (depOne r m))) (pointAB p K r m) G

def coLinearWitt {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (O K (depOne r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (uni p (depOne r m) K Letter.denom - WittVector.map C (θ w) * uni p (depOne r m) K Letter.numer)

end

def pointWeight (q r : ℕ) (τ : Letter r → ℝ) : ℝ :=
  max (τ Letter.numer) (max (τ Letter.denom) ((r * τ Letter.beta + τ Letter.core) / q))

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
