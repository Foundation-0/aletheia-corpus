import Erdos1183.TreeSparsePrice
import Erdos1183.TreeClockSeed
import Erdos1183.TreeClockSetup

/-! The common seed quote applies to arbitrary unions of sites.
The queried length selects the labels, without limiting the size
of the union. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Growth Growth.Design Erdos1183.Terminal.Run.Recipe.Tuning
open scoped Classical

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {w : Ω → ℕ → Bool}
    {H m τ N L k : ℕ} {v : Kit H} {r : Address}

def Seeded (v : Kit H) (m τ N L : ℕ) (μ : Law Ω) (w : Ω → ℕ → Bool) : Prop :=
  ∀ n ≥ L, n ≤ N+1 → ∀ b : Bool, ∀ Y ⊆ range (N+1),
    Set.InjOn (fun y : ℕ => v.book.W m (seedExact τ (idx n)) y) ↑Y →
      ∀ d : ℕ, parameter (idx n)*d ≤ 2*Y.card →
        μ.P {a | ∀ x ∈ Y, w a x = b} * 2^d ≤ 1

theorem Seeded.supports (h : Seeded v m τ N L μ w)
    (hl : L ≤ r.n) (hn : r.n ≤ N+1) (hs : r.region ⊆ range (N+1))
    (hg : 3 ≤ lg r.n) (b : Bool) :
    Address.Supports μ r v.book m (seedExact τ (idx r.n)) (uAt r.n*lg r.n) k
      (fun ω => r.sites (w ω) b) := by
  intro Y hy hc hi
  have hu : parameter (idx r.n)*((lg r.n+3)*k) ≤ 2*Y.card := by
    rw [hc]
    calc
      _ ≤ uAt r.n*((2*lg r.n)*k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2*(uAt r.n*lg r.n*k) := by ring
  refine le_trans ?_ (h _ hl hn b Y (hy.trans hs) hi _ hu)
  refine mul_le_mul_of_nonneg_right (μ.P_mono ?_) (by positivity)
  exact fun ω hω y hy => (mem_filter.mp (hω hy)).2

end Erdos1183.Tree.Compare.Clock
