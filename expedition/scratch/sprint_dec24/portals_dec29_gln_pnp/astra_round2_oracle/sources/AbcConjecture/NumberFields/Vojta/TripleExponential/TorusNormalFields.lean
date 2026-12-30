module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Fibre
public import AbcConjecture.NumberFields.TorusDescent.TorusLattice

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.V.Sharp (absAt)
open Fintype (card)

structure Locus (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] Locus.fintype

namespace Locus
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : Locus σ r)

def Size (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, Bounded g (𝓛.R i)) ∧ ∀ i, Bounded g (𝓛.ρ i)

def height : ℝ := 1 + ∑ k, ht (𝓛.c k)

def TangentTo (x v : σ ⊕ Fin r → ℚ) : Prop := ∀ i, ∑ l, evalAt 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure At (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, evalAt 𝓛.c x (𝓛.ρ i) = 0
  jacobian_ne : aeval x (jacobian fun i => subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : EtaleAt (Finset.univ.map 𝓛.e) (fun i => subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.TangentTo x (V i)
  dual' : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  tangent' : ∀ k, 𝓛.TangentTo x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalAt 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def Normal {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.TangentTo x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r,
      (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
        ∀ l, absAt w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def HasNormalFields (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) ∧ 𝓛.Normal x A ν Λ
end Locus

variable (a : ℕ) (G : ℕ → ℕ)

def TorusInequality : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : Locus σ r) (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.Size g → 𝓛.At x V A → 𝓛.HasNormalFields x A g Λ →
  (Q + 2) ^ G g * (𝓛.height + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J → LatticeGain x V (J / k) →
    HasRelation (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def NormalFields (Y : ℕ → ℕ) : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : Locus σ r) (g : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a → (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.Size g →
  𝓛.At x V A → Exceptional (Y g) (x ∘ .inl) ∨ (HasRelation (G g) (Y g * 𝓛.height) fun i => x (.inl (𝓛.e i))) ∨
    𝓛.HasNormalFields x A (G g) (Y g * 𝓛.height)

end AbcNumberFields.V.Four
