import Erdos1183.TerminalRecipeWord
import Erdos1183.TreeTop

/-! The tree no-far decision suffices for angular truncation at every
pending vertex, via just the aliases on actually reached ranks. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Giant Growth Growth.Design Word _root_.Erdos1183.Tree Tree.Dyadic
open scoped Classical
noncomputable section

variable {P : Recipe} {i h m c e B : ℕ} {v : Kit h}
variable {X S : Finset ℕ}
variable {α β κ Ω ι : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {L Q : ℕ}

theorem alias_bound (ht : Remote.Truncated v.book m c S) (hx : X ⊆ S) :
    AliasBound (v.book.W m e) X (v.book.D c) :=
  fun _ ha _ hb he => (ht.gap (hx ha) (hx hb) he).le

theorem place_bound (v : Kit h) (hn : 0 < P.N) (hc : h ≤ c)
    (hr : Remote.limit B P.N ≤ rank c) : P.N^2 ≤ v.book.D c := by
  have hp := (v.place (by have := (v.large c hc).index; omega : 0 < c)).1
  have he : 2 ≤ exponent B := by unfold exponent; omega
  refine (Nat.pow_le_pow_right hn he).trans ((Remote.powerful hr).trans ?_)
  exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    ((Nat.div_le_self (stretch c) 64).trans ((stretch_cost c).trans
      ((v.small c hc).trans (Nat.div_le_self _ 4))))).trans hp

theorem Valid.pending (H : P.Valid) (hi : i ∈ P.bands)
    (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : Remote.fees (Remote.global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hn : P.N = s.P.length R.wt) (hf : R.F.c ≤ c)
    (hr : Remote.limit R.B P.N ≤ rank c) (hc : h ≤ c) (he : e ≤ c)
    (hm : Reach e (P.F^200))
    (ht : (P.plan i).FullTests (H.scope hi) S (v.book.W m e))
    (hx : s.P.places R.wt ⊆ S) :
    (P.plan i).Tests (H.scope hi) (s.P.places R.wt) (v.book.W (min m c) e) := by
  have hu := Remote.truncate hg hp hz hf (hn ▸ hr)
  have ha := hp.reached.feasible.homogeneous.trans (filter_subset _ _)
  exact H.truncated hi hc he hm (place_bound v H.node hc hr) (alias_bound hu ha) ht hx

end
end Erdos1183.Terminal.Run.Recipe
