import Erdos1183.TerminalUnitPrice

/-! Data of a single probabilistic test, shared by all five row families.
The upper bound on the number of tests only uses the local length n. -/
namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal.Run
open scoped Classical
noncomputable section

variable {H B τ C D L N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
variable {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}

def allowance (F : Profile B) (n : ℕ) := n^(200*(F.c+3)+200)

structure Trial (A : Setup F) (P : World) (S U : Finset ℕ) (N C n : ℕ)
    (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) : Prop where
  t : A.Moment P.H n (epoch P.B (idx n-C))
  high : HighTop P N
  box : Envelope P S U N C (F.c+3) n
  subset : ∀ ω ∈ E, X ω ⊆ U
  truncated : ∀ ω ∈ E, Remote.Truncated P.book P.top (padAt n) (X ω)
  guarded : ∀ ω ∈ E, Anchor.Guarded P S (X ω) (idx n-C) (upper N n)
  tiny : ∀ ω ∈ E, TinyFree A n (X ω)
  plots : ∀ ω ∈ E, Plots A P (idx n-C) n (X ω)
  crowds : ∀ ω ∈ E, ∀ j, idx n-C ≤ j → j ≤ idx n+3 → Crowds P (idx n-C) j n (X ω)
  samples : Samples μ E X U (Anchor.fair P (idx n-C)) (fullRead P (idx n-C))
    (epoch P.B (idx n-C)) (rowLimit n)

theorem moments (A : Setup F) (H τ C : ℕ) :
    ∀ᶠ n in atTop, A.Moment H n (epoch τ (idx n-C)) := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [A.scales H,hi.eventually (eventually_ge_atTop (4*(τ+C+10)))] with n h hn
  have hu := epoch_end τ (idx n-C)
  unfold nextEpoch at hu
  exact ⟨h,by omega,(epoch_le (show τ < idx n-C by omega)).trans (Nat.sub_le ..)⟩

end
end Erdos1183.World
