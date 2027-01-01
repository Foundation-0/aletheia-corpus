import Erdos1183.TreeLive
import Erdos1183.FiniteLaw
import Erdos1183.GrowthBasics

/-!
One AP tail works for both the light rows at small steps and the
long rows at all steps. The exponent uses gaps and all starts
lie in the given absolute interval.
-/
namespace Erdos1183.Tree.Dyadic
open Finset Law Growth Terminal
open scoped Classical

def DisjointTail {Ω : Type} [Fintype Ω] (μ : Law Ω) (w : Ω → ℕ → Bool) (A N L : ℕ) : Prop :=
  ∀ n ≥ L, ∀ x, x+n ≤ N+1 → ∀ b : Bool, ∀ k : ℕ, 0 < k →
    ∀ g : ℕ, lg n / A ≤ g → ∀ a d : Fin k → ℕ,
    (∀ j, 0 < d j ∧ 32*(lg (d j)+1) ≤ g ∧ row (a j) (d j) g ⊆ interval x n) →
    (∀ j l, j ≠ l → Disjoint (row (a j) (d j) g) (row (a l) (d l) g)) →
    μ.P {ω | ∀ j, row (a j) (d j) g ⊆ colour (w ω) b x n} *
      2^(k*g*(lg (lg n)+1)^12) ≤ 1

end Erdos1183.Tree.Dyadic
