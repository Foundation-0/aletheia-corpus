/- Reading edition
Defines smooth triangular differential chains, their complexity bounds, nonsingular zeros,
and counting statements for systems and zeros isolated by pairwise polynomial constraints.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PfaffianCounting

open Filter Topology

noncomputable section

def slotDegree : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ slotDegree k x

abbrev hasGraphSizeBound (ι : Type) : Type := (ι → ℝ) → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def W (L : List (hasGraphSizeBound ι)) : Submodule ℝ (hasGraphSizeBound ι) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L})

def partialDeriv (j : ι) (f : hasGraphSizeBound ι) : hasGraphSizeBound ι := fun x => fderiv ℝ f x (Pi.single j 1)

def IsPfaffianChain (α : ℕ) : List (hasGraphSizeBound ι) → Prop
  | [] => True
  | φ :: L => IsPfaffianChain α L ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ ∀ j, partialDeriv j φ ∈ W (φ :: L) ^ α

def IsBoundedPfaffianChain (S : ℕ) (L : List (hasGraphSizeBound ι)) : Prop := 16 ≤ S ∧ Fintype.card ι + L.length ≤ S ∧ IsPfaffianChain S L

def weightedSimplex (H : ι → hasGraphSizeBound ι) (p : ι → ℝ) : Prop := ∀ ξ : ι → ℝ, (∀ i, fderiv ℝ (H i) p ξ = 0) → ξ = 0

def EquivariantBasisChanges (g : hasGraphSizeBound ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → ι → MvPolynomial (Fin 2) ℝ, (∀ l l', H l l' ≠ 0) → ∀ᶠ x in 𝓝 p, g x = 0 →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, MvPolynomial.eval ![x l, x l'] (H l l') = 0) → x = p

def HasZeroCountBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (hasGraphSizeBound ι)) (H : ι → hasGraphSizeBound ι) (P : Finset (ι → ℝ)), IsBoundedPfaffianChain S L →
    (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ weightedSimplex H p) → P.card ≤ slotDegree 3 S

def SmallPointGapAndCounting : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (hasGraphSizeBound ι)) (g : hasGraphSizeBound ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), IsBoundedPfaffianChain S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ EquivariantBasisChanges g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ slotDegree (Λ.card + 12) S * T ^ (1 / (S : ℝ))

end

end PfaffianCounting
