import Erdos1183.CleanSitePanel
import Erdos1183.CleanSiteScale
import Erdos1183.CleanSiteBase

/-! A finite observation cutoff for the three types of physical
queries. The local lower threshold is uniform over ambient lengths. -/

namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open scoped Classical
noncomputable section

variable {P : World} {S Y : Finset ℕ} {t C H J N B L x n i k d : ℕ}
    {v : Kit H} {w : ℕ → Bool} {b : Bool}

open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Erdos1183.Terminal.Run.Recipe.Tuning
variable {τ : ℕ}

def endSites (N : ℕ) := (range (N+2)).sup fun n =>
  squareTime (idx n+1) + squareTime (padAt n) + powerIndex (idx n)/2

theorem before_end (hn : n ≤ N+1) (ht : endSites N < t) :
    squareTime (idx n+1) < t ∧ squareTime (padAt n) < t ∧ powerIndex (idx n)/2 < t := by
  have h : squareTime (idx n+1) + squareTime (padAt n) + powerIndex (idx n)/2 < t :=
    lt_of_le_of_lt (Finset.le_sup (f := fun n =>
      squareTime (idx n+1) + squareTime (padAt n) + powerIndex (idx n)/2)
      (mem_range.mpr (show n < N+2 by omega))) ht
  omega

structure SiteRoom (τ B n : ℕ) : Prop where
  localStep : SquareStep τ (idx n+1)
  padStep : SquareStep τ (padAt n)
  reach : idx n+1 ≤ padAt n
  early : τ < powerIndex (idx n)/2
  panel : PanelRoom B n
  three : 3 ≤ lg n

theorem site_room (τ B : ℕ) : ∀ᶠ n in atTop, SiteRoom τ B n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  have h₁ : Tendsto (fun n => idx n+1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hi.eventually (eventually_ge_atTop k)] with n hn
    exact le_trans hn (Nat.le_succ _)
  have hp : Tendsto padAt atTop atTop := top_large.comp hi
  filter_upwards [h₁.eventually (square_step τ),hp.eventually (square_step τ),
    hi.eventually (rank_top 1 1),hp.eventually (rank_weak 1 1),
    hi.eventually (power_order (2*(τ+1)) 0 2 (by decide)),
    panel_room B,lg_large.eventually (eventually_ge_atTop 3)] with n hl ha hd hv he hh hg
  simp only [pow_one,one_mul] at hd hv
  rw [pow_zero,mul_one] at he
  refine ⟨hl,ha,hd.trans ((Nat.le_succ _).trans hv),?_,hh,hg⟩
  unfold powerIndex
  omega

theorem seeded (z : P.State S C (t+1)) (hf : Solvent P.B) (hz : P.shift = 0)
    (hs : range (N+1) ⊆ S) (ht : endSites N < P.day (t+1))
    (hr : ∀ n ≥ L, SiteRoom P.B B n) (hv : P.book = v.book) :
    Seeded v P.top P.B N L z.law (fun a => (z.read a).output P (P.day t)) := by
  intro n hn ha b Y hy hw d hd
  rw [← hv] at hw
  apply site_quote z hf hz (hr n hn).early (before_end ha ht).2.2 (hy.trans hs) hw
  exact le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2))) hd

end
end Erdos1183.World.Scan
