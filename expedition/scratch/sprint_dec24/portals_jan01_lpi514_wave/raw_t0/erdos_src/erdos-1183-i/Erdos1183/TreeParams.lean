import Erdos1183.TreeLocal

/-! Local numerical and one-window requirements. All local colours
are represented by subsets of integer ranks. -/

namespace Erdos1183.Tree.Dyadic
open Finset Nest Terminal
open scoped Classical BigOperators

variable {n x : ℕ} {S : Finset ℕ}
    {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] {wt : α → ℕ}

structure Params (n : ℕ) where
  a : ℕ
  u : ℕ
  p : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  w : ℕ
  W : ℕ
  c₁ : ℕ
  c₂ : ℕ
  c₃ : ℕ
  scales : Scales n a u p b c
  trace : 2^17*w ≤ a
  trace' : 2^17*W ≤ u
  carry : c*w ≤ 4*a
  reserve : 4*r ≤ p
  positive : 3 ≤ r
  small : r ≤ w
  scale : Rate.scale n ≤ 2^r

namespace Params
variable (q : Params n)

def fine := q.scales.fine_fit.band
def coarse := q.scales.coarse.band

theorem thin : q.w ≤ q.a := by have := q.trace;omega

theorem short : q.r ≤ q.a := q.small.trans q.thin

structure Window (S : Finset ℕ) where
  g : Local S (Nat.log 2 n)
  cap : g.cap ≤ 2^q.a
  fine : g.Ready q.c₁ q.w
  coarse : g.Ready q.c₂ q.W
  low : g.Ready q.c₃ q.r
  test : Active.Starts S (threshold g.B q.c₁ (Nat.log 2 n)) (block q.a) (ratio q.p)
  test' : Active.Starts S (threshold g.B q.c₂ (Nat.log 2 n)) (block q.u) (ratio q.b)

namespace Window
variable {q} (h : q.Window S)

def hcut := threshold h.g.B q.c₃ (Nat.log 2 n)

theorem optional (hw : ∀ y, 0 < wt y)
    (hs : ∀ I, IsIdeal I → x+weight wt I ∈ S) :
    Cap α h.g.cap := h.g.optional h.low hw hs

theorem reg (hw : ∀ y, 0 < wt y)
    (hs : ∀ I, IsIdeal I → x+weight wt I ∈ S) (hn : weight wt univ+1 = n) :
    Regular α n h.g.cap q.a q.p (2^q.w) :=
  h.g.regular h.fine hw hs hn h.cap q.scales.fine_fit.pos q.trace h.test

theorem reg' (hw : ∀ y, 0 < wt y)
    (hs : ∀ I, IsIdeal I → x+weight wt I ∈ S) (hn : weight wt univ+1 = n) :
    Regular α n h.g.cap q.u q.b (2^q.W) :=
  h.g.regular h.coarse hw hs hn
    (h.cap.trans (two_mono (q.scales.powers.2.1.trans q.scales.powers.2.2.1)))
    q.scales.coarse.pos q.trace' h.test'

theorem cheap (hw : ∀ y, 0 < wt y)
    (hs : ∀ I, IsIdeal I → x+weight wt I ∈ S) (t : ℕ) :
    (lowTime (HighFamily wt h.hcut) t).card ≤ 2^q.r :=
  h.g.same_time h.low hw hs t

end Window
end Params
end Erdos1183.Tree.Dyadic

