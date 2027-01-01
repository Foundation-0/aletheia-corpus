import Erdos1183.WorldTrial

/-! A single union bound for the five simultaneous requirements on
the active, closing, grid and remote tests. -/
namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal.Run
open scoped Classical
noncomputable section

variable {H B τ C D L N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
variable {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}

namespace Trial
variable (h : Trial A P S U N C n μ E X)

structure Passing (h : Trial A P S U N C n μ E X) (D : ℕ) : Prop where
  active : Costs μ E (Terminal.Run.bill D (F.c+3) n) (allowance F n)
    (fun ω => h.t.active.plan.LocalChecks P.kit P.top (X ω) (uAt n) A.light.V)
  stop : Costs μ E (Terminal.Run.bill D (F.c+3) n) (allowance F n)
    (fun ω => h.t.stop.plan.LocalChecks P.kit P.top (X ω) (uAt n) A.heavy.V)
  extra : Costs μ E (Terminal.Run.bill D (F.c+3) n) (allowance F n)
    (fun ω => h.t.stop.plan.Extra P.kit P.top (X ω))
  grid : Costs μ E (Terminal.Run.bill D (F.c+3) n) (allowance F n)
    (fun ω => ∀ i ≥ A.lower n, h.t.stop.recipe.GridTests i (uAt n) A.heavy.V
      (P.kit.book.W P.top (exacted (epoch P.B (idx n-C)))) (X ω))
  far : Costs μ E (Terminal.Run.bill D (F.c+3) n) (allowance F n)
    (fun ω => ∀ j, lg n/F.stop ≤ j → j*F.c ≤ lg n →
      Remote.ShortClaims P.kit (X ω) (n-1) B P.top (exacted (epoch P.B (idx n-C)))
        (back (idx n-2)) (idx n-2) A.k h.t.stop.recipe.F j h.t.stop.plan.loss A.C)

theorem Passing.charge {h : Trial A P S U N C n μ E X}
    (g : Passing h D) (hn : 5 ≤ n)
    (he : ∀ ω ∈ E, ¬ Lines A P (idx n-C) n (X ω)) :
    μ.P E ≤ 1/(n:ℝ)^D := by
  have hg := (((g.active.both g.stop).both g.extra).both g.grid).both g.far
  refine hg.conclude (k := 200*(F.c+3)+200+1) ?_ (by omega) ?_ (by omega)
  · rintro ω hw ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hf⟩
    exact he ω hw ⟨h.t,⟨ha,hb,hc,hd,hf⟩⟩
  · rw [pow_succ]
    change _ ≤ allowance F n * n
    have := Nat.mul_le_mul_left (allowance F n) hn
    omega

end Trial

def AllTrials (A : Setup F) (P : World) (C D n : ℕ) : Prop :=
  ∀ {S U N} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    (h : Trial A P S U N C n μ E X), h.Passing D

theorem price_of_trials (g : AllTrials A P C D n)
    (t : A.Moment P.H n (epoch P.B (idx n-C))) (hn : 5 ≤ n) (ht : HighTop P N) :
    MixedPrice A P S N C D n := by
  intro Ω _ μ E X U b hd hx hu hb hp
  have h : Trial A P S U N C n μ E X :=
    ⟨t,ht,hd,hx,hu,fun ω h => (hb ω h).1,fun ω h => (hb ω h).2.1,
      fun ω h => (hb ω h).2.2.1,fun ω h => (hb ω h).2.2.2.1,hp⟩
  exact (g h).charge hn (fun ω h => (hb ω h).2.2.2.2)

end
end Erdos1183.World
