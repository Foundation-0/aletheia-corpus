import GaussianModel.Foundations.Graphs.Defs
import GaussianModel.Foundations.Orbits.ClosedOrbits
import GaussianModel.Foundations.Zeros.AnalyticHypotheses

noncomputable section
namespace GaussianFoundations
open Filter Sheaf Subgroup
open scoped ContDiff
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

structure Flow.HasLength (H : Subgroup Z) (ℓ : ℝ) : Prop where
  pos : 0 < ℓ
  mem : ∃ u ∈ H, Z.pos u = ℓ
  dvd : ∀ u ∈ H, ∃ n : ℤ, Z.pos u = n * ℓ

theorem Flow.hasLength_zpowers {u : Z} (p : 0 < Z.pos u) : Z.HasLength (zpowers u) (Z.pos u) :=
  ⟨p, ⟨u, mem_zpowers u, rfl⟩, forall_mem_zpowers.2 fun n => ⟨n, Z.pos_zpow u n⟩⟩

variable (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

structure Curve.Arithmetic : Prop where
  box : ∃ C : ℝ, ∀ a b, 0 ≤ a → 0 ≤ b → a < 1 → C * b < (1 - a) ^ 2 → GraphBoxes.ℓ c 1 a b = 0
  primes : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (v : L.Place) (ℓ : ℝ) (k : ℕ), Z.HasLength (c.stab v) ℓ ∧ Real.log p = k * ℓ

structure Curve.Zeros : Prop where
  binomial {a b : ℝ} : 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ c (a + b) a b = 0
  prime {F : Lin} [Tensor F] (x : c.Valued F) {ℓ} : Z.HasLength (c.periods x) ℓ → ∃ p : ℕ, p.Prime ∧ ℓ = Real.log p
  orbit (v v' : c.Periodic) : Z.pos v.period = Z.pos v'.period → v ≈ v'
  meet {F : Lin} [Tensor F] (x x' : c.Valued F) {ℓ} : (∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x X = x' X) →
    Z.HasLength (c.periods x) ℓ → Z.HasLength (c.periods x') ℓ → ∃ s s', c.Meet x s x' s'
  euler {N : ℕ} {θ : ℕ → Z} : (∀ p : ℕ, p.Prime → N ≤ p → Z.pos (θ p) = Real.log p ∧ ∃ v, c.stab v = zpowers (θ p)) →
    GaussianFoundations.Zeros.EulerProducts N θ
  crossing {ψ ψ' : ℝ → ℝ} {k : ℕ} : ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ ψ' → HasCompactSupport ψ → HasCompactSupport ψ' → 0 ≤ ψ → 0 ≤ ψ' →
    (∀ x ∈ tsupport ψ, ∀ y ∈ tsupport ψ', x < y) → (∫ σ, ψ σ) + ∫ σ, ψ' σ < k → Bdl (c.K k (ψ ∘ Z.pos)) ∧ Bdl (c.K k (ψ' ∘ Z.pos)) ∧
    len ⊤ (sheaf (c.K k (ψ ∘ Z.pos)) ⊔ sheaf (c.K k (ψ' ∘ Z.pos))) = ∫ ξ, (∫ σ, Real.exp σ * ψ σ * ψ' (σ + ξ)) ∂GaussianFoundations.Zeros.primeMeasure

class HasZeros : Prop where
  out : c.Arithmetic → c.Zeros

variable {c} in
theorem Curve.Arithmetic.zeros [HasZeros c] (h : c.Arithmetic) : c.Zeros := HasZeros.out h

end GaussianFoundations
