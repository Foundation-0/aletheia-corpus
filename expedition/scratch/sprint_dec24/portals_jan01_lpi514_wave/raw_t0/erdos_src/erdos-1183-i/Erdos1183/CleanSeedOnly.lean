import Erdos1183.CleanSeedScale

/-! Turn fixed physical seed requests into the grid lemma's
unshifted support estimate at the very same epoch. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Compare.Clock Recipe.Tuning
open scoped Classical
noncomputable section

variable {D R n i j C a b c K s J t τ : ℕ}

open Erdos1183.Tree.Dyadic
variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {B : ℕ} {F : Profile B} {A : Erdos1183.Tree.Compare.Clock.Setup F} {P : World} {S U : Finset ℕ}

def PanelFailure (P : World) (l n R : ℕ) (X : Finset ℕ) :=
  ∃ d > 0, ¬Conic.GridThin (fullRead P l) X d (lg n/R/128) (uAt n)

variable (hz : P.shift = 0) (hs : U ⊆ S)
    (hp : ∀ a : FixedSeed P S (seedEpoch P.B (idx n)),
      μ.P {ω | ω ∈ E ∧ a.Y ⊆ X ω} ≤ a.price)
include hz hs hp

theorem seed_only (R : ℕ) :
    Only μ E X (seedRead P n) U (gridQuota (lg n/R/128) (uAt n)) (seedFactor P.B R n) := by
  intro Y hy hc hi
  have hw : Set.InjOn (P.phase.slow (seedEpoch P.B (idx n))) ↑Y := by
    intro x hx y hy hxy
    apply hi hx hy
    change P.book.W P.top (exacted (epoch P.B (seedEpoch P.B (idx n)))) (P.shift+x) =
      P.book.W P.top (exacted (epoch P.B (seedEpoch P.B (idx n)))) (P.shift+y) at hxy
    rw [seedEpoch,epoch_idem,hz,zero_add,zero_add] at hxy
    exact hxy
  have hu := hp ⟨Y,hy.trans hs,hw⟩
  simp only [FixedSeed.price,hc] at hu
  exact hu

theorem seed_one (h : SeedRoom A P.B D n) (hr : SeedSide P.B (seedAllowance F D) R n)
    (hu : U.card ≤ n^(F.c+3)) (hx : ∀ ω ∈ E, X ω ⊆ U) (l : ℕ) :
    μ.P {ω | ω ∈ E ∧ PanelFailure P l n R (X ω)} * n^(D+1) ≤ 1 := by
  have hg : 2 ≤ gridReach (idx n) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ 256*(idx n+10))
  have hv := P.kit.ready P.top (show 0 < gridReach (idx n) by omega) hg h.reach h.reach
  have hm : lg n/R/128 ≤ lg n := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have ho := (seed_only hz hs hp R).grids (Real.exp_pos _).le (broad hm)
    hv.frame (show 0 < uAt n from Nat.pow_pos (by decide)) hr.size hx (fullRead P l)
  exact (mul_le_mul_of_nonneg_right ho (by positivity)).trans (hr.paid hu)

end
end Erdos1183.Terminal.Run
