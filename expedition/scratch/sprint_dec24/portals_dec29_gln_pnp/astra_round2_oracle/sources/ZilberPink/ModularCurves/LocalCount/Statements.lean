import Mathlib
import ZilberPink.ModularCurves.Statement
import ZilberPink.ModularCurves.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H

open Metric Finset

noncomputable section

def intMonomial (x : Fin 8 → ℤ) (β : Fin 8 → ℕ) : ℂ := ∏ j, ((x j : ℂ)) ^ (β j)

def ω (δ : ℕ) (β : Fin 8 → ℕ) : ℕ := ∑ j, β j * (δ + 1) ^ (j : ℕ)

def Red (y δ D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter
    (fun β => (Finset.univ.filter (fun j => δ ≤ β j)).card ≤ y)

def MonomialExponentsOn (J : Finset (Fin 8)) (D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ J → β j = 0)

def State (z δ : ℕ) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : Prop :=
  ∀ J : Finset (Fin 8), J.card = z + 1 →
    ∃ G : MvPolynomial (Fin 8) ℂ, G ≠ 0 ∧ G.IsHomogeneous δ ∧
      G ∈ MvPolynomial.supported ℂ (J : Set (Fin 8)) ∧
        ∀ u ∈ U, MvPolynomial.eval (fun j => (x u j : ℂ)) G = 0

def mono {n : ℕ} (τ : ℂ → Fin n → ℂ) (x : ℂ → Fin 8 → ℤ) (β : Fin 8 → ℕ) (a : Fin n → ℕ)
    (u : ℂ) : ℂ :=
  intMonomial (x u) β * ∏ k, τ u k ^ a k

def FSp {n : ℕ} (τ : ℂ → Fin n → ℂ) (Sg : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (D E : ℕ)
    (S' : Finset (Fin n)) : Submodule ℂ (Sg → ℂ) :=
  Submodule.span ℂ {f | ∃ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ a : Fin n → ℕ,
    (∀ k, k ∉ S' → a k = 0) ∧ (∀ k, a k ≤ E) ∧ f = fun u : Sg => mono τ x β a (u : ℂ)}

def matrixAtSlot (s : Fin 2) (x : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => x ⟨4 * s.val + 2 * a.val + b.val, by
    have := s.isLt; have := a.isLt; have := b.isLt; omega⟩

def NotScalar (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ m : ℤ, g = Matrix.scalar (Fin 2) m

def QuadOn {n : ℕ} (τ : ℂ → Fin n → ℂ) (Sg : Finset ℂ) (x : ℂ → Fin 8 → ℤ)
    (S' : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ p p' p'' : Sg → ℂ, p ∈ FSp τ Sg x 1 1 S' ∧ p' ∈ FSp τ Sg x 1 1 S' ∧
    p'' ∈ FSp τ Sg x 1 1 S' ∧ (∀ u, p u ≠ 0) ∧
      ∀ u : Sg, p u * τ u v ^ 2 = p' u * τ u v + p'' u

def S0 {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) : Finset (Fin n) := S ∩ {i, k, i', k'}

abbrev IndexSubsets (m : ℕ) : Type := {J : Finset (Fin 8) // J.card = m}

abbrev MonomialType (J : Finset (Fin 8)) (d : ℕ) : Type := ↥(MonomialExponentsOn J d)

def RelOn (z δ' : ℕ) (c : (J' : IndexSubsets (z - 1)) → ℂ → MonomialType J'.1 δ' → ℂ) (x : ℂ → Fin 8 → ℤ)
    (U : Set ℂ) : Prop :=
  ∀ J' : IndexSubsets (z - 1), ∀ u ∈ U, ∑ α : MonomialType J'.1 δ', c J' u α * intMonomial (x u) α.1 = 0

def ClassWith {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (t : ℂ → ℂ)
    (ch : (a : ι) → ℂ → κ a → ℂ) : Prop :=
  (∀ u ∈ U, ‖t u‖ ≤ r) ∧
    (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
      (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
        (∀ a, ‖ch a 0‖ = 1) ∧
          ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def scaledMonomial (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (β : Fin 8 → ℕ) : ℂ :=
  ∏ j, ((x u j : ℂ) / (lam j : ℂ)) ^ (β j)

def hH6 (ε : ℝ) : ℕ := ⌈16 / ε⌉₊
def AuxiliaryExponent (δ' : ℕ) (ε : ℝ) : ℕ := 2 ^ 26 * δ' ^ 8 * hH6 ε - 1
def EightfoldAuxiliaryExponent (δ' : ℕ) (ε : ℝ) : ℕ := 8 * AuxiliaryExponent δ' ε

def PieceRelationSet {n : ℕ} (P : Piece n) (i k i' k' : Fin n) (X : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
    MobiusRel g (P.β u i) (P.β u k) ∧ MobiusRel g' (P.β u i') (P.β u k') ∧
      (i = k → NotScalar g) ∧ (i' = k' → NotScalar g')}

def OmegaInj : Prop :=
  ∀ (δ : ℕ) (β β' : Fin 8 → ℕ), (∀ j, β j ≤ δ) → (∀ j, β' j ≤ δ) → ω δ β = ω δ β' → β = β'

def H1a : Prop :=
  ∀ y δ D : ℕ, 1 ≤ y → y ≤ 8 → 1 ≤ δ → (Red y δ D).card ≤ 2 ^ 8 * δ ^ 8 * (D + 1) ^ (y - 1)

def H1b : Prop :=
  ∀ (J : Finset (Fin 8)) (E : ℕ), J.Nonempty → (E + 1) ^ (J.card - 1) ≤ (MonomialExponentsOn J (8 * E)).card

def H2 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (Sg : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ), 1 ≤ δ →
    State z δ (Sg : Set ℂ) x → Module.finrank ℂ (FSp τ Sg x D 0 ∅) ≤ (Red z δ D).card

def QuadraticEliminationRank : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (Sg : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (S' : Finset (Fin n))
    (v : Fin n) (D E : ℕ), QuadOn τ Sg x S' v →
      Module.finrank ℂ (FSp τ Sg x D E (insert v S')) ≤
        2 * Module.finrank ℂ (FSp τ Sg x (D + E) (2 * E) S')

def MobiusQuadraticRelation : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (Sg : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (s : Fin 2)
    (i k v : Fin n) (S' : Finset (Fin n)),
    (v = i ∨ v = k) →
    (∀ u ∈ Sg, 0 < (τ u i).im ∧ 0 < (τ u k).im) →
    (∀ u ∈ Sg, MobiusRel (matrixAtSlot s (x u)) (τ u i) (τ u k)) →
    (i = k → ∀ u ∈ Sg, NotScalar (matrixAtSlot s (x u))) →
    (i ≠ k → v = k → i ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ Sg, τ u i = w) →
    (i ≠ k → v = i → k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ Sg, τ u k = w) →
      QuadOn τ Sg x S' v

def H4 : Prop :=
  ∀ (n : ℕ) (P : Piece n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (Sg : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ UpperHalfPlaneSet₅, P.β u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (Sg : Set ℂ) ⊆ UpperHalfPlaneSet₅ →
    (∀ u ∈ Sg, MobiusRel (matrixAtSlot 0 (x u)) (P.β u i) (P.β u k)) →
    (∀ u ∈ Sg, MobiusRel (matrixAtSlot 1 (x u)) (P.β u i') (P.β u k')) →
    (i = k → ∀ u ∈ Sg, NotScalar (matrixAtSlot 0 (x u))) →
    (i' = k' → ∀ u ∈ Sg, NotScalar (matrixAtSlot 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → State z δ (Sg : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (S0 S i k i' k') ℂ,
        (∃ α ∈ MonomialExponentsOn J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ Sg, ∑ α ∈ MonomialExponentsOn J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : S0 S i k i' k' => P.β u s) (Q α) * intMonomial (x u) α = 0

def H5 : Prop :=
  ∀ δ' m : ℕ, 1 ≤ δ' → ∃ Λ ρ1 : ℝ, 1 ≤ Λ ∧ 0 < ρ1 ∧
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℝ) (U : Set ℂ)
      (c : (J' : IndexSubsets (z - 1)) → ℂ → MonomialType J'.1 δ' → ℂ) (r η : ℝ) (t : ℂ → ℂ)
      (ch : (J' : IndexSubsets (z - 1)) → ℂ → MonomialType J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : IndexSubsets (z - 1), Fintype.card (MonomialType J'.1 δ') ≤ m) →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ T) → RelOn z δ' c x U → ClassWith c r η U t ch →
      r ≤ ρ1 / 2 →
        ∃ lam : Fin 8 → ℝ, (∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) ∧
          ∀ (D n' : ℕ), ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D,
            ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
              (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 ρ1)) ∧
              (∀ w ∈ ball (0 : ℂ) ρ1, ∑ γ ∈ Red (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
              ∀ u ∈ U, ‖scaledMonomial x lam u β - ∑ γ ∈ Red (z - 2) δ' D, φ γ (t u) * scaledMonomial x lam u γ‖ ≤
                ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D

def H6 : Prop :=
  ∀ δ' m : ℕ, ∀ ε : ℝ, 1 ≤ δ' → 0 < ε → ∃ ρ1 : ℝ, 0 < ρ1 ∧ ∃ T0 : ℕ,
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℕ) (U : Set ℂ)
      (c : (J' : IndexSubsets (z - 1)) → ℂ → MonomialType J'.1 δ' → ℂ) (t : ℂ → ℂ)
      (ch : (J' : IndexSubsets (z - 1)) → ℂ → MonomialType J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : IndexSubsets (z - 1), Fintype.card (MonomialType J'.1 δ') ≤ m) → T0 ≤ T →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T : ℝ)) → RelOn z δ' c x U →
      ClassWith c (ρ1 * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent δ' ε : ℝ) + 2))) U t ch →
        State (z - 1) (EightfoldAuxiliaryExponent δ' ε) U x

def H7a : Prop :=
  ∀ (n : ℕ) (P : Piece n), ∃ C : ℝ, ∀ (X : ℝ) (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (i k : Fin n),
    1 ≤ X → u ∈ R → MobiusRel g (P.β u i) (P.β u k) → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ C * X ^ 2

def H7b : Prop :=
  ∀ (n : ℕ) (P : Piece n) (S₀ : Finset (Fin n)) (i k : Fin n), Indep P S₀ →
    (i ∈ S₀ ∨ P.e i = 0) → (k ∈ S₀ ∨ P.e k = 0) → (0 < P.e i ∨ 0 < P.e k) →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            MobiusRel g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → NotScalar g)}.Finite ∧
        ({u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            MobiusRel g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → NotScalar g)}.ncard : ℝ) ≤ C

def H8 : Prop :=
  ∀ (n : ℕ) (P : Piece n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ UpperHalfPlaneSet₅, P.β u k₀ = w) → Indep P (S0 S i k i' k') →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (PieceRelationSet P i k i' k' X).Finite ∧ ((PieceRelationSet P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

theorem class_iff {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) :
    Class c r η U ↔ ∃ t ch, ClassWith c r η U t ch := Iff.rfl

theorem state_empty (z δ : ℕ) (x : ℂ → Fin 8 → ℤ) : State z δ ∅ x := by
  intro J hJ
  have hne : J.Nonempty := by
    rw [← Finset.card_pos, hJ]; omega
  obtain ⟨j, hj⟩ := hne
  refine ⟨MvPolynomial.X j ^ δ, ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  · simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow δ
  · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.2 (by simpa using hj)) _
  · intro u hu; exact absurd hu (Set.notMem_empty u)

theorem state_top (z δ : ℕ) (hz : 8 ≤ z) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : State z δ U x := by
  intro J hJ
  have := J.card_le_univ
  simp at this
  omega

theorem monomialExponentsOn_nonempty (J : Finset (Fin 8)) (hJ : J.Nonempty) (E : ℕ) :
    (MonomialExponentsOn J (8 * E)).Nonempty := by
  obtain ⟨j, hj⟩ := hJ
  refine ⟨Pi.single j (8 * E), ?_⟩
  simp only [MonomialExponentsOn, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

example (x : Fin 8 → ℤ) : matrixAtSlot 1 x 1 0 = x 6 := rfl

end

end ZilberPinkModularCurves.H
