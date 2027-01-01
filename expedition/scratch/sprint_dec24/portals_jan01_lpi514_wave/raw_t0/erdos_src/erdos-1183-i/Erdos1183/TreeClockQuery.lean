import Erdos1183.TreeClockTests
import Erdos1183.TreeClockEligible

/-! One finite menu at an eligible address. The available clocks
and word tests can depend on the colour and the local length. The
heavy copy exponent ranges only over a prescribed logarithmic list. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Terminal Terminal.Neighbourhood Terminal.Run Growth Growth.Design Word Remote Incoming
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {H B c n m L N Q j : ℕ} {v : Kit H} {A : Recipe.Tuning} {F : Dyadic.Profile B}
    {r : Address} {word : ℕ → Bool} {color : Bool} {rate : ℝ}

structure Query (H B c n : ℕ) where
  A : Recipe.Tuning
  u : ℕ
  w : ℕ
  l : ℕ
  e : ℕ
  d : ℕ
  a : ℕ
  b : ℕ
  k : ℕ
  C : ℕ
  K : ℕ
  p : ℕ
  z : Good H B c n u w e d
  h : A.Large n u w l
  pos : 0 < K
  grid : K ≤ u
  cube : p ≤ u

namespace Query

def recipe (q : Query H B c n) := q.A.atSize n q.u q.w q.l

def plan (q : Query H B c n) : BandPlan H B c q.recipe :=
  q.z.plan q.h q.a q.b q.k q.C

def checked (q : Query H B c n) (v : Kit H) (m : ℕ) (r : Address)
    (word : ℕ → Bool) (color : Bool) :=
  Tests r word color v q.z q.h m q.a q.b q.k q.C q.K q.p

structure Active (F : Dyadic.Profile B) (q : Query H B F.c n) (v : Kit H) (m : ℕ)
    (r : Address) (word : ℕ → Bool) (color : Bool) (rate : ℝ) : Prop where
  check : q.checked v m r word color
  cut : q.A.A = sliceBase B F.R
  price : (q.recipe.coefficient:ℝ)+1 ≤ rate

structure Heavy (F : Dyadic.Profile B) (q : Query H B F.c n) (v : Kit H) (m Q j : ℕ)
    (r : Address) (word : ℕ → Bool) (color : Bool) (rate : ℝ) : Prop where
  check : q.checked v m r word color
  order : q.A.Q = Q
  pay : Pay q.A q.u F.stop q.d q.k q.C
  horizon : Horizon v m q.e q.a q.b n
  extra : q.plan.Extra v m (r.sites word color)
  grid : ∀ i ≥ q.l, q.recipe.GridTests i q.K q.A.V (v.book.W m q.e) (r.sites word color)
  fit : ∀ x ∈ r.sites word color, x < v.book.D (m-1)
  claims : ShortClaims v (r.sites word color) (n-1) B m q.e q.a q.b q.k q.recipe.F j
    q.plan.loss q.C
  quote : (quoteCost q.C (fibreCost q.k 1):ℝ) ≤ rate+1
  price : ((8*q.recipe.coefficient:ℕ):ℝ) ≤ rate+1

variable {q : Query H R.B R.F.c (s.P.length R.wt)}

theorem ready (h : q.checked v m (s.label R.wt) R.word R.color) (hp : R.Pending e₀ L s) :
    BandPlan.Ready R q.plan v m ((s.label R.wt).sites R.word R.color) s
      q.K q.A.V q.A.C (q.u^3) q.p := Tests.ready h rfl hp q.pos q.grid q.cube

theorem Active.high (h : Active R.F q v m (s.label R.wt) R.word R.color R.rate)
    (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hm : Sweep.fees v m R.F.c R.wt s ≤ R.cross s) (l : R.Live s) :
    l.site.High (R.bad s) (R.F.cover s.P R.wt) R.rate (R.cross s) := by
  have t := ready h.check hp
  refine t.active hg hp hz hm (q.z.early q.h) h.price l ((t.full hg hp hz).cutoff l ?_)
  change lg (s.P.length R.wt)/q.A.A = lg (s.P.length R.wt)/sliceBase R.B R.F.R
  rw [h.cut]

theorem Heavy.stop (h : Heavy R.F q v m Q (logCopies s.P) (s.label R.wt) R.word R.color R.rate)
    (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s) (hl : ¬ R.F.Light s.P R.wt)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s) : R.Closed s := by
  let r := q.z.stop q.h h.pay h.horizon
  have hv : BandPlan.HeavyChecks r ((s.label R.wt).sites R.word R.color) q.K q.A.V
      (logCopies s.P) := ⟨h.extra,h.grid,h.fit,h.claims⟩
  rw [← h.order] at hz
  exact (ready h.check hp).stop hg hp hl hz hv
    (Tests.grid h.check rfl hp q.pos q.grid q.cube h.grid) h.quote h.price

end Query
end
end Erdos1183.Tree.Compare.Clock
