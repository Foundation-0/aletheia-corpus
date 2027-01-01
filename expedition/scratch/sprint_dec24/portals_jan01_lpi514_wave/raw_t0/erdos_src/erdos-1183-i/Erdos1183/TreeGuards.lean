import Erdos1183.TreeFinalTransfer
import Erdos1183.TerminalFlavor

/-! Per-copy charge for a failed absolute guard. This is accounted
in addition to the already summed quotient collars. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Growth Growth.Design Word Address Defect Terminal.Run
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {β γ κ Ω ι : Type} [Fintype Ω] {H B L N C m τ : ℕ}
  {v : Kit H} {F : Profile B} {A : Setup F} {e₀ : ℕ → ℕ}
  {μ : Law Ω} {w : Ω → ℕ → Bool} {cat : Catalogue β κ Ω ι}
  {q : β → γ} {p : γ → ℝ} {cheap : Address → Finset γ} {R : ℝ}
  {P : World} {S : Finset ℕ} {g : Ω → ℕ → ℕ → ℝ}

structure Guards (_A : Setup F) (P : World) (S : Finset ℕ) (C N L : ℕ)
    (μ : Law Ω) (w : Ω → ℕ → Bool) (g : Ω → ℕ → ℕ → ℝ) : Prop where
  nn : ∀ ω x n, 0 ≤ g ω x n
  cost : Fixed μ g N 4
  guarded : ∀ ω, 0 < μ.mass ω → ∀ r, Legal F N L r →
    (∀ t ∈ r.shifts, g ω (r.x+t) r.n < (r.n:ℝ)^(exponent B+2)) →
    ∀ b, Anchor.Guarded P S (r.sites (w ω) b) (idx r.n-C) (upper N r.n)

def Passed (A : Setup F) (P : World) (S : Finset ℕ) (C N L : ℕ)
    (μ : Law Ω) (w : Ω → ℕ → Bool) (cat : Catalogue β κ Ω ι) :=
  ∀ ω, 0 < μ.mass ω → ∀ r, Legal F N L r → Past F r → Collar.Safe P.book C N r →
    cat.Passes ω r → Remote.Truncated P.book P.top (padAt r.n) r.region →
    ∀ b, Anchor.Guarded P S (r.sites (w ω) b) (idx r.n-C) (upper N r.n) →
      Thin P.kit P.top P.B r (w ω) b ∧
      ∀ f i, ValidFlavor P C f i r.n → ¬ Bad A P S N C b f i r.n (r.sites (w ω) b)

end
end Erdos1183.Tree.Compare.Clock.Setup

