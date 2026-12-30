module

public import AbcConjecture.Foundations.Spectral

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def IsLowest (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  IsDegen (fun v a b => (A v a b).map (Int.castRingHom ℚ)) e S T

structure IntegralFunctional (V : Type) [Fintype V] [DecidableEq V] where
  val : ∀ {X : V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ
  G : ℝ
  g : Finset V → ℝ
  g_nonneg : ∀ S, 0 ≤ g S
  g_le : ∀ S, g S ≤ G
  mono : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ},
    IsIntegerRestriction S T → S ≠ 0 → val S ≤ val T
  kroneckerLe : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ},
    S ≠ 0 → T ≠ 0 → val (kr S T) ≤ val S + val T
  pow : ∀ {X : V → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (n : ℕ), T ≠ 0 → val (pw n T) = n * val T
  sum_le : ∀ {X : V → Type} {ι : Type} [∀ v, Fintype (X v)] [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ},
    (∀ i, T i ≠ 0 → val (T i) ≤ s) → ∑ i, T i ≠ 0 → val (∑ i, T i) ≤ s + G * Real.log (Fintype.card ι)
  degen : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}, IsLowest A e S T → S ≠ 0 → val S ≤ val T
  unit : ∀ {X : V → Type} {M : Type} [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V),
    T ≠ 0 → val (kr T (unitOn (A := M) S)) = val T + g S * Real.log (Fintype.card M)

def part {Λ : V → Type} (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v l, #{i | c v (z v i) = l} = τ v l then pw n T z else 0

def typeWt {Λ : V → Type} [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) (τ : ∀ v, Λ v → ℕ) : ℝ := ∑ v, ∑ l, β v l * τ v l

namespace IntegralFunctional
variable (φ : IntegralFunctional V)

def letterWeightedValue (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : ℝ :=
  sSup {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ part (fun _ a => a) T n τ ≠ 0 ∧
    r = (φ.val (part (fun _ a => a) T n τ) + typeWt wt τ) / n}

end IntegralFunctional
end AbcFoundations.Tiling
