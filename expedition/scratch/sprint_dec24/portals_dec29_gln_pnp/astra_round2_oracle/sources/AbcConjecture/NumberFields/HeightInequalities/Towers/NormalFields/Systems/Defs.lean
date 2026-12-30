module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Systems
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)

def CutOut {γ ι : Type} (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ) : Prop :=
  ∃ (α κ : Type) (_ : Fintype α) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι ⊕ α) ℤ), card α ≤ b ∧
    (∀ i, Bounded b (Y i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S),
      P S c u ↔ ∃ w : α → S, ∀ i, aeval (Sum.elim c (Sum.elim u w)) (Y i) = 0

abbrev WitnessIdx (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type :=
  (Fin (card σ) × γ) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r) × Fin n × ((Fin s → σ ⊕ Fin r) → Fin (n + 1)))
    ⊕ Fin s ⊕ Unit

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ} (u : WitnessIdx γ σ s r n → S)

def dirOf : Fin (card σ) → γ → S := fun b k => u (.inl (b, k))

def eqnOf : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S :=
  fun b I l k => ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m))))

def pointOf : Fin s → S := fun j => u (.inr (.inr (.inl j)))

def rootOf : S := u (.inr (.inr (.inr ())))
end Decode

section Clause
variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] [Algebra S S'] {s r r' : ℕ}
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)

def ClauseAtPoint (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t : Fin s → S')
    (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  ∀ b, 𝒮.Tangential ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.minor c' t ϑ I ≠ 0 →
    let v := 𝒮.logSlope c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
    (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.minor c' t ϑ I' / 𝒮.minor c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end Clause

def Clause {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) : Prop :=
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), 𝒮.Regular (algebraMap S S' ∘ c) t ϑ →
    ClauseAtPoint 𝒮 ρ c n z q t ϑ

end AbcNumberFields.Extra.Towers.Normal.Systems
