import Erdos1183.WorldGridLocal
import Erdos1183.WorldGridFinal

/-! The ordinary tests at a band have a common support at all
heights. No additional list of grid events is required. -/
namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal.Run
open scoped Classical
noncomputable section

variable {H B τ C D L N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
variable {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}

open Terminal
variable {i a d e g l r j s V K : ℕ} {Y : Finset ℕ}

variable {T : Recipe.Tuning}
variable (h : Trial A P S U N C n μ E X) (z : RowRoom A D C P.H P.B n)

variable {a₁ a₂ : ℕ}

theorem join_bands {q : Query P.H B F.c n}
    (hn : 2 ≤ n)
    (h₁ : a₁ ≤ 200*(F.c+3)+199) (h₂ : a₂ ≤ 200*(F.c+3)+199)
    (hg : ∀ ω ∈ E, ∀ i ∈ q.recipe.bands, q.recipe.GridTests i (uAt n) q.A.V
      (P.kit.book.W P.top q.plan.e) (X ω))
    (hf : Costs μ E (Terminal.Run.bill D (F.c+3) n) (n^a₁)
      (fun ω => ∀ i, ∀ hi : i ∈ q.recipe.bands,
        (q.recipe.plan i).FullTests (q.plan.valid.scope hi) (X ω)
          (P.kit.book.W P.top q.plan.e)))
    (hs : Costs μ E (Terminal.Run.bill D (F.c+3) n) (n^a₂)
      (fun ω => ∀ i, ∀ hi : i ∈ q.recipe.bands,
        ShortTests P.kit.book (X ω) P.top q.plan.a q.plan.l q.plan.k q.plan.C
          (q.recipe.plan i) (q.plan.valid.scope hi))) :
    Costs μ E (Terminal.Run.bill D (F.c+3) n) (allowance F n)
      (fun ω => q.plan.LocalChecks P.kit P.top (X ω) (uAt n) q.A.V) := by
  have hp : 0 < n := by omega
  have hw := Nat.add_le_add (Nat.pow_le_pow_right hp h₁) (Nat.pow_le_pow_right hp h₂)
  rw [← _root_.two_mul] at hw
  have hc : n^a₁+n^a₂ ≤ allowance F n :=
    hw.trans ((Nat.mul_le_mul_right _ hn).trans_eq (pow_succ' _ _).symm)
  exact ((hf.both hs).raise hc).imply fun ω hω hh => ⟨hh.1,hh.2,hg ω hω⟩

end
end Erdos1183.World
