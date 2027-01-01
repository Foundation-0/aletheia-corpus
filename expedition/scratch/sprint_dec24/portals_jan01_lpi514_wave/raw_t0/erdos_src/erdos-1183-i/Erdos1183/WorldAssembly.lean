import Erdos1183.WorldBandGroup
import Erdos1183.WorldRowReady
import Erdos1183.CleanShortChecks
import Erdos1183.TreeTariffFar

/-! Assemble the estimates at a single physical location. -/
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

namespace Trial
include h z

theorem tests
    (hf : ∀ {R : Recipe} {k v : ℕ} (a : LocalQuery A n R), 0 < k →
      (∀ ω ∈ E, ∀ i ∈ R.bands,
        R.GridTests i k v (fullRead P (idx n-C)) (X ω)) →
      Costs μ E (Terminal.Run.bill D (F.c+3) n) (n^(6*(F.c+3)+32))
        (fun ω => ∀ i, ∀ hi : i ∈ R.bands,
          (R.plan i).FullTests (a.valid.scope hi) (X ω) (fullRead P (idx n-C))))
    (hx : Costs μ E (Terminal.Run.bill D (F.c+3) n) (allowance F n)
      (fun ω => h.t.stop.plan.Extra P.kit P.top (X ω))) : h.Passing D := by
  have hn : 2 ≤ n := le_trans (by decide) z.large
  refine ⟨?_,?_,hx,h.grid z,h.far z⟩
  · exact join_bands (P := P) (F := F) (q := h.t.active)
      (a₁ := 6*(F.c+3)+32) (a₂ := 2*(F.c+3)+14) hn (by omega) (by omega)
      (h.local_active_grid z)
      (hf (z.light_query h) h.t.light.pos (h.local_active_grid z))
      (h.short_checks z (z.light_query h))
  · exact join_bands (P := P) (F := F) (q := h.t.stop)
      (a₁ := 6*(F.c+3)+32) (a₂ := 2*(F.c+3)+14) hn (by omega) (by omega)
      (h.local_stop_grid z)
      (hf (z.heavy_query h) h.t.heavy.pos (h.local_stop_grid z))
      (h.short_checks z (z.heavy_query h))

end Trial
end
end Erdos1183.World
