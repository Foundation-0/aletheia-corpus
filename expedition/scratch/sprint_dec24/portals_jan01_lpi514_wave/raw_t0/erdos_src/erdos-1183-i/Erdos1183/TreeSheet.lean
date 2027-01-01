import Erdos1183.TreeNative
import Erdos1183.TreeCrossTests
import Erdos1183.TreeConcentrate
import Erdos1183.TerminalRecipeNode
import Erdos1183.TerminalRecipeTiny

/-! Common band and cap requirements at a pending node. Active
and incoming tests can use the same scales and word locations. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run Remote Incoming Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H B c Q i : ℕ} {v : Kit H} {S : Finset ℕ}

structure BandPlan (H B c : ℕ) (P : Recipe) where
  e : ℕ
  top : ℕ
  K : ℕ
  labels : ℕ
  g : ℕ
  a : ℕ
  l : ℕ
  k : ℕ
  C : ℕ
  valid : P.Valid
  gap : P.gap ≤ P.w
  hidden : c ≤ e
  level : H ≤ top
  exact_le : e ≤ top
  enough : limit B P.N ≤ rank top
  slots : rank top+1 ≤ P.F
  reach : Reach e (P.F^200)
  small : K^12 < P.N
  positive : 0 < labels*K
  names : labels*K ≤ 2^g
  room : 2*(activeBound B P.N*K)+1+2^g ≤ P.q
  tiny : 2*P.b*2^P.lower ≤ P.N

namespace BandPlan

def cap (u : BandPlan H B c P) := activeBound B P.N*u.K

structure Checks (u : BandPlan H B c P) (v : Kit H) (m : ℕ) (S : Finset ℕ) : Prop where
  tests : ∀ i, ∀ hi : i ∈ P.bands,
    (P.plan i).FullTests (u.valid.scope hi) S (v.book.W m u.e)
  single : ∀ i, ∀ hi : i ∈ P.bands,
    SingleTests v.book S m u.e u.a u.l (activeBound B P.N+Nat.log 2 P.N)
      u.k u.C (P.plan i) (u.valid.scope hi)

structure AtNode (R : Board α β κ Ω ι) (u : BandPlan H R.B R.F.c P) (v : Kit H)
    (m : ℕ) (S : Finset ℕ) (s : Tree.Stage α) : Prop where
  length : P.N = s.P.length R.wt
  actual : s.P.places R.wt ⊆ S
  padded : Padded s.P R.wt (v.book.D u.top) u.K
  few : Few v.book m u.e s.P R.wt u.labels
  tiny : ∀ t ∈ s.P.shifts R.wt, Many.SmallFree
    (Dyadic.colour R.word R.color (s.P.base+t) (s.P.length R.wt)) P.b (2^P.lower)
  anti : ∀ i ∈ P.bands, ∀ d, (P.plan i).Allowed d →
    AntichainBound (combined (s.P.subwt R.wt) (s.P.carrywt R.wt)) d P.Q P.h P.f P.p

namespace AtNode
variable {u : BandPlan H R.B R.F.c P} (t : AtNode R u v m S s)
include t

theorem cap_active (hp : R.Pending e₀ L s) : Cap ↥s.P.active u.cap := by
  rw [cap,t.length]
  exact active_cap hp t.padded

theorem size (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s) :
    (s.P.shifts R.wt).card ≤ 2^u.g :=
  (shift_bound hg hp hz (u.hidden.trans u.exact_le) (t.length ▸ u.enough)
    (t.length ▸ u.small) u.positive t.padded t.few).trans u.names

theorem lower (hp : R.Pending e₀ L s) :
    Many.SmallFree (s.P.places R.wt) (2*P.b) (2^P.lower) :=
  small_free hp.reached.feasible (u.tiny.trans_eq t.length) t.tiny

theorem band (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s) (ht : u.Checks v m S)
    (hi : i ∈ P.bands) :
    BandInputs (P.plan i) (u.valid.scope hi) u.valid.cuts i (2*P.b)
      (s.P.subwt R.wt) (s.P.carrywt R.wt) (u.valid.ready v m u.top u.reach).frame
      (s.P.places R.wt) s.P.base u.cap := by
  refine u.valid.node_inputs hi hg hp hz t.length (u.hidden.trans u.exact_le)
    u.enough u.level u.exact_le u.slots u.reach (t.cap_active hp) ?_ ?_
    t.actual (ht.tests i hi) (ht.single i hi) (t.anti i hi)
  · exact (Nat.add_le_add_left (items_le R.pos (t.size hg hp hz)) _).trans u.room
  · rw [t.length]
    exact active_width hp

end AtNode
end BandPlan
end
end Erdos1183.Tree.Compare

