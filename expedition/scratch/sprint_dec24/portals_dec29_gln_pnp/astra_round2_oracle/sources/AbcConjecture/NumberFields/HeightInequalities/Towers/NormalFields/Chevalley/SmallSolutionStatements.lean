module
public import AbcConjecture.NumberFields.Chevalley.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Chevalley
open MvPolynomial AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities
open Fintype (card)

def moveFirst {γ ι : Type} : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι
  | .inl j => .inl (.inl j)
  | .inr none => .inl (.inr ())
  | .inr (some i) => .inr i

def EliminationStep : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F]
  (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ Option ι) ℤ) (c : γ → F), card (Option ι) ≤ M → (∀ i, Bounded g (Y i)) →
  (∃ t : ℕ, t ≤ AbcNumberFields.Chevalley.eliminantSize M g ∧ AbcNumberFields.Chevalley.Soluble (fun i => rename moveFirst (Y i))
      (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ => (t : F))) ∨
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ AbcNumberFields.Chevalley.eliminantSize M g ∧
      (∀ k, Bounded (AbcNumberFields.Chevalley.eliminantSize M g) (P.coeff k)) ∧ P.map (aeval c).toRingHom ≠ 0 ∧
      ∀ y : Option ι → AlgebraicClosure F, (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) →
        Polynomial.aeval (y none) (P.map (aeval c).toRingHom) = 0

def EliminationStepOf : Prop := AbcNumberFields.Chevalley.RankConditions → EliminationStep

def SmallCore : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, Bounded g (Y i)) →
  AbcNumberFields.Chevalley.Soluble Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧ ∀ l, n l ≤ AbcNumberFields.Chevalley.eliminantSize M g ∧
      (y l = n l ∨ ((P l).natDegree ≤ AbcNumberFields.Chevalley.eliminantSize M g ∧
        (∀ k, Bounded (AbcNumberFields.Chevalley.eliminantSize M g) ((P l).coeff k)) ∧
        (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
        Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0))

def SmallCoreOfStep : Prop := EliminationStep → SmallCore

def RootOfValuesHeight : Prop := ∀ (γ F : Type) [Fintype γ] [Field F] [NumberField F] (B : ℕ)
  (P : Polynomial (MvPolynomial γ ℤ)) (c : γ → F) (α : F), (∀ k, Bounded B (P.coeff k)) → P.map (aeval c).toRingHom ≠ 0 →
  (P.map (aeval c).toRingHom).eval α = 0 → ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))

def SmallOfCore : Prop := SmallCore → RootOfValuesHeight → AbcNumberFields.Chevalley.SmallSolution

end AbcNumberFields.Extra.Towers.Normal.Chevalley
