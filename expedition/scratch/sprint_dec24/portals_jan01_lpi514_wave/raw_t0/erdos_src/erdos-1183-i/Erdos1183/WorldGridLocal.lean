import Erdos1183.WorldGridInterval

/-! The two bounded sets of grids use only the deterministic
geometric test and the single-label multiplicity tests. -/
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

theorem local_grid (ht : T.Large n (uAt n) (wAt n) (A.lower n))
    (hv : (T.atSize n (uAt n) (wAt n) (A.lower n)).Valid)
    (hb : 4 ≤ T.B) {ω : Ω} (hω : ω ∈ E)
    (hp : ∀ d > 0, Conic.GridThin (fullRead P (idx n-C)) (X ω) d
      (lg n/T.A/128) (uAt n)) :
    ∀ i ∈ (T.atSize n (uAt n) (wAt n) (A.lower n)).bands,
      (T.atSize n (uAt n) (wAt n) (A.lower n)).GridTests i (uAt n) T.V
        (fullRead P (idx n-C)) (X ω) := by
  intro i hi
  refine ⟨fun d hd => hp d hd.1,?_⟩
  intro d hd g e hg he
  obtain ⟨hl,hu⟩ := grid_interval z ht hv hi hd hg he
  exact crowd_bound ((show 4 ≤ 32 by decide).trans z.large) hb
    (h.crowds ω hω) (Nat.sub_le ..) hl hu

theorem local_active_grid (ω : Ω) (hω : ω ∈ E) :
    ∀ i ∈ h.t.active.recipe.bands,
      h.t.active.recipe.GridTests i (uAt n) A.light.V
        (fullRead P (idx n-C)) (X ω) := by
  have hb : 4 ≤ A.light.B := by rw [A.ratio];exact le_trans (by decide) z.cal.legal.1
  exact h.local_grid z h.t.light h.t.active.plan.valid hb hω
    (fun d hd => (h.plots ω hω d hd).1)

theorem local_stop_grid (ω : Ω) (hω : ω ∈ E) :
    ∀ i ∈ h.t.stop.recipe.bands,
      h.t.stop.recipe.GridTests i (uAt n) A.heavy.V
        (fullRead P (idx n-C)) (X ω) := by
  have hb : 4 ≤ A.heavy.B := le_trans (by unfold demand;omega) z.cal.heavy
  exact h.local_grid z h.t.heavy h.t.stop.plan.valid hb hω
    (fun d hd => (h.plots ω hω d hd).2)

end Trial
end
end Erdos1183.World
