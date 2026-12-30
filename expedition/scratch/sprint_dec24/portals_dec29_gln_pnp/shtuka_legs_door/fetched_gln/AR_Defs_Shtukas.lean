import GaussianModel.AllRanks.RestrictionOfScalars.Defs
import GaussianModel.AllRanks.Toric.Defs
import GaussianModel.AllRanks.Chain.Defs
import GaussianModel.AllRanks.Chain.Fixed

namespace Grand

open Filter Topology Chow

variable {n : ℕ}

def Chain.HasMajorant (c : Chain n) (φ : ℕ → Exponent n) (m : ℝ) : Prop := HasSum (fun i => |c.val (φ i)|) m

variable [HasField n]

def Numbers.SeesChains (Y : Numbers (Exponent n) (2 * frank n)) (φ : ℕ → Exponent n) : Prop :=
  ∃ C : ℝ, ∀ (ε : ℝ) (D : Val (Exponent n) → ℝ) (Δ : Fin (2 * frank n - 1) → Val (Exponent n) → ℝ), 0 < ε → IsToric D → (∀ j, IsPolytope (Δ j)) →
    (∀ (c : Chain n) m, c.IsFixed → c.HasMajorant φ m → -(ε * m) ≤ D c.val ∧ ∀ j, |Δ j c.val| ≤ m) → -(C * ε) ≤ Y.num (of D * ∏ j, of (Δ j))

def Numbers.SeesChain (Y : Numbers (Exponent n) (2 * frank n)) (φ : ℕ → Exponent n) (c₀ : Chain n) : Prop :=
  ∀ (E : Chain n → ℝ) (D : ℕ → Val (Exponent n) → ℝ), 0 ≤ E → (∀ j, IsToric (D j)) →
    (∀ ε > 0, ∀ᶠ j in atTop, ∀ (c : Chain n) m, c.IsFixed → c.HasMajorant φ m → |E c - D j c.val| ≤ ε * m) →
    (∀ (Z : Val (Exponent n) → ℝ) (a : ℝ) (Δ : Fin (2 * frank n - 2) → Val (Exponent n) → ℝ), IsPolytope Z → (∀ c : Chain n, Z c.val = a * c.z) →
      (∀ i, IsPolytope (Δ i)) → Tendsto (fun j => Y.num (of Z * of (D j) * ∏ i, of (Δ i))) atTop (𝓝 0)) → E c₀ = 0

variable (n) in
structure Shtukas where
  numbers : Numbers (Exponent n) (2 * frank n)
  signed : numbers.Signed
  places : ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) → numbers.SeesChains φ
  act (h : linearGL n) (Δ : Fin (2 * frank n) → Val (Exponent n) → ℝ) : (∀ i, IsPolytope (Δ i)) →
    numbers.num (∏ i, of fun G => Δ i (G.comp (DistribSMul.toAddMonoidHom (Exponent n) h.1))) = 𝔸.absDet h.1 ^ frank n * numbers.num (∏ i, of (Δ i))
  exceptional : ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) →
    ∃ (c : Chain n) (m : ℝ), c.IsFixed ∧ c.HasMajorant φ m ∧ c.InTube ∧ numbers.SeesChain φ c

end Grand
